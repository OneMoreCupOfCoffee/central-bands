"""Check a release with Python 3.11 or later.

    python -I -B verify.py audit
    python -I -B verify.py nanoda PATH_TO_NANODA

The audit compares files with the enclosed checksums and recorded results.
It cannot establish who supplied the files or prove the theorem. The second
command also checks the exported proof using a Nanoda executable you trust.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import stat
import subprocess
import sys


BASE = Path(__file__).resolve().parent
RUNNER = BASE / "bands/review" / "portable.py"
THEOREM = "Review.certified"
LEAN_COUNT = int("29")
EXPORT = BASE / "evidence" / "export"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
SHA256 = r"[0-9a-f]{64}"


def inventory(folder: Path):
    """List ordinary files without following links or Windows junctions."""
    for path in folder.iterdir():
        if path.name == ".git":
            continue
        info = path.lstat()
        attributes = getattr(info, "st_file_attributes", 0)
        if stat.S_ISLNK(info.st_mode) or attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT:
            raise ValueError(f"Unexpected link or reparse point at {path}")
        if stat.S_ISDIR(info.st_mode):
            yield from inventory(path)
        elif stat.S_ISREG(info.st_mode):
            yield path.relative_to(BASE).as_posix(), path
        else:
            raise ValueError(f"Expected an ordinary file at {path}")


def check_files() -> dict[str, str]:
    # Use only paths found on disk. No path taken from a manifest is opened.
    files = dict(inventory(BASE))
    manifest = files.pop("SHA256SUMS", None)
    if manifest is None:
        raise ValueError("The release is missing SHA256SUMS.")
    digests = {}
    for number, line in enumerate(manifest.read_text("utf-8").splitlines(), 1):
        match = re.fullmatch(rf"({SHA256})  ([^\\:]+)", line)
        if not match:
            raise ValueError(f"Invalid SHA256SUMS entry on line {number}.")
        expected, name = match.groups()
        if name in digests:
            raise ValueError(f"Duplicate SHA256SUMS entry for {name}")
        if name not in files:
            raise ValueError(f"Missing file or invalid path in SHA256SUMS: {name}")
        with files.pop(name).open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != expected:
            raise ValueError(f"SHA-256 mismatch for {name}")
        digests[name] = actual
    if files:
        raise ValueError(f"File missing from SHA256SUMS: {min(files)}")
    count = sum(name.endswith(".lean") for name in digests)
    if count != LEAN_COUNT:
        raise ValueError(f"Expected {LEAN_COUNT} Lean files, found {count}.")
    return digests


def read_record(name: str) -> dict:
    value = json.loads((EXPORT / name).read_text("utf-8"))
    if not isinstance(value, dict):
        raise ValueError(f"Expected a JSON object in {name}")
    return value


def check_export(digests: dict[str, str]) -> bool:
    """The source repository omits the large proof supplied in the supplement."""
    hashes = read_record("hashes.json")
    reference = hashes.get("proof.ndjson")
    if not isinstance(reference, str) or not re.fullmatch(SHA256, reference):
        raise ValueError("Missing or invalid proof.ndjson digest in hashes.json.")
    present = "evidence/export/proof.ndjson" in digests
    required = ["tools.json", "readback.txt", "lean4lean.log", "nanoda.log", "nanoda.json"]
    if present:
        required.append("proof.ndjson")
    for name in required:
        key = f"evidence/export/{name}"
        if key not in digests or digests[key] != hashes.get(name):
            raise ValueError(f"Missing file or export checksum mismatch for {key}")

    revisions = read_record("tools.json").get("revisions")
    for tool in ("exporter", "nanoda", "lean4lean"):
        if not isinstance(revisions, dict) or not re.fullmatch(r"[0-9a-f]{40}", str(revisions.get(tool))):
            raise ValueError(f"Missing or invalid revision for {tool} in tools.json.")

    config = read_record("nanoda.json")
    if (config.get("unpermitted_axiom_hard_error") is not True
            or sorted(config.get("permitted_axioms", [])) != AXIOMS):
        raise ValueError("The Nanoda axiom policy differs from the expected policy.")
    if (config.get("export_file_path") != "proof.ndjson"
            or config.get("pp_output_path") != "readback.txt"
            or config.get("use_stdin") is not False
            or THEOREM not in config.get("pp_declars", [])):
        raise ValueError("Unexpected proof input or declaration settings in nanoda.json.")

    text = (EXPORT / "readback.txt").read_text("utf-8")
    declarations = re.findall(r"^theorem (\S+) : .+ := _$", text, re.MULTILINE)
    if declarations.count(THEOREM) != 1:
        raise ValueError(f"Expected one theorem named {THEOREM} in readback.txt.")
    axioms = re.findall(r"^axiom (\S+)", text, re.MULTILINE)
    if sorted(name.split(".{")[0] for name in axioms) != AXIOMS:
        raise ValueError("Unexpected axiom list in readback.txt.")

    replay = (EXPORT / "lean4lean.log").read_text("utf-8").strip()
    if not re.fullmatch(re.escape(THEOREM) + r", fresh replay, [1-9][0-9]* additions", replay):
        raise ValueError(f"Expected a successful replay of {THEOREM} in lean4lean.log.")
    result = (EXPORT / "nanoda.log").read_text("utf-8").strip()
    if not re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", result):
        raise ValueError("Expected a successful check in nanoda.log.")
    return present


def main() -> int:
    parser = argparse.ArgumentParser(description="Check the release files and proof records.")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("audit", help="Check the files and recorded results.")
    nanoda = commands.add_parser("nanoda", help="Audit and replay the exported proof.")
    nanoda.add_argument("executable", type=Path, metavar="PATH_TO_NANODA")
    args = parser.parse_args()

    digests = check_files()
    present = check_export(digests)
    print(f"Audit passed for {len(digests)} files, including {LEAN_COUNT} Lean files.")
    print(f"The recorded checks and axiom list agree for {THEOREM}.")
    if not present:
        print("The source release includes the proof digest only.")
        if args.command == "nanoda":
            raise ValueError("Run this command from the extracted proof supplement.")
    else:
        print("The proof export matches its recorded SHA-256 digest.")
    if args.command == "audit":
        print("This audit did not rerun Lean or Nanoda.")
        return 0

    executable = args.executable.resolve()
    if not executable.is_file():
        raise ValueError(f"Cannot find the Nanoda executable at {executable}")
    print("Running Nanoda on the original export and an altered temporary copy.", flush=True)
    command = [sys.executable, "-I", "-B", "-X", "utf8", RUNNER, executable, EXPORT]
    return subprocess.run(command).returncode


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, TypeError) as error:
        sys.exit(f"Verification failed. {error}")
