# Reproducing the checks

**A uniform central band estimate for products of finite probability orders** · Nicholas Beauchamp · v1

[Question.lean](bands/review/Question.lean) states the uniform estimate independently of the proof. [Seal.lean](bands/review/Seal.lean) derives it from the solution. The five-point example establishing sharpness for this particular band is a written argument in Section 6. The exported theorem concerns the upper bound and admissibility of the band.

The solution build covers 26 modules and 140 requested axiom reports. The additional source files state the question, connect it to the proof and run the replay. The portable proof covers the simultaneous bound for all positive heights. The mathematical target of the portable check is `Review.certified`. Compare the [printed declarations](evidence/export/readback.txt) with the stated result, including the order of quantifiers. The [tool record](evidence/export/tools.json) fixes the exporter and checker revisions.

## Verify the files and the exported proof

Use a clean directory with Python 3.11 or later. The [release](https://github.com/OneMoreCupOfCoffee/central-bands/releases/tag/v1) lists the SHA-256 of each asset in SHA256SUMS.txt. Extract the archive ending in `-lean-supplement.zip` for the proof replay. The repository contains the sources and check records. Only the release supplement includes the large file `evidence/export/proof.ndjson`.

From the extracted root run the following commands, replacing PATH_TO_NANODA with the absolute path to a trusted checker. The first command also works from a clean clone. Run it before creating any new files in the tree.

~~~text
python -I -B verify.py audit
python -I -B verify.py nanoda PATH_TO_NANODA
~~~

To build [Nanoda](https://github.com/ammkrn/nanoda_lib) separately, use Git, Rust and Cargo outside the source directory.

~~~text
git clone https://github.com/ammkrn/nanoda_lib.git nanoda
git -C nanoda checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release --locked --manifest-path nanoda/Cargo.toml
~~~

The binary is `nanoda/target/release/nanoda_bin`, with an additional .exe extension on Windows. Allow disk space for a temporary copy of the proof. Lean and Mathlib are unnecessary for this step.

The [replay script](bands/review/portable.py) compares checksums and printed declarations. The recorded [Nanoda result](evidence/export/nanoda.log) reads “Checked 25660 declarations with no errors”. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The script changes the final theorem’s proof to its type in a temporary copy. The checker should accept the original and reject the copy with a type comparison error. Investigate any other cause of rejection.

The [Lean4Lean record](evidence/export/lean4lean.log) comes from a separate replay. The two tools count different objects and the sets of dependencies overlap. The totals cannot be added.

## Rebuild the solution from Lean sources

Use Lean 4.34.0 (commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b), Python 3.11 and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) with Lake dependencies and compiled libraries. Set CUBE_LEAN and CUBE_CHECKER to the matching lean and leanchecker executables, and CUBE_MATHLIB to the Mathlib checkout. From the archive root run this on a copy. It updates the verification receipt.

```text
python -B bands/check.py
```

The [runner](bands/check.py) builds the 26 solution modules in an empty temporary directory with warnings as errors. It audits 140 requested axiom reports, verifies the kernel replay list, matches source hashes and regenerates the two sets of numerical checks in isolation. See [checked.json](bands/checked.json). It reuses built Mathlib. A separate consumer can check the first-principles Question independently even if no solution modules are available.

## Re-export and cross-check from source

The [cross-check driver](bands/review/cross.py) also requires clean tracked checkouts at the commits in [tools.json](evidence/export/tools.json), with Git metadata and these build outputs under one TOOLS directory.

- mathlib with its built libraries, or set CUBE_MATHLIB.
- [exporter](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with .lake/build/bin/lean4export.
- [nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) with target/release/nanoda_bin.
- [lean4lean](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) with .lake/build/bin/sealcheck. Copy [Driver.lean](bands/review/Driver.lean) and [driver.toml](bands/review/driver.toml) into that checkout and build the sealcheck target with `lake -f driver.toml build sealcheck`. Driver.lean is a host executable that invokes Lean4Lean's replay engine. Its unsafe entry point is outside the mathematical proof and is never imported by it.

From the extracted root with CUBE_LEAN set, use a new output directory.

```text
python -B bands/review/cross.py TOOLS NEW_OUTPUT_DIRECTORY
```

The command rebuilds the solution, compiles the question with no solution modules on the search path, then compiles the certificate with both inputs. Use the command shown above when rebuilding from scratch.

## Interpreting the checks

The local checks depend on the stated compiler, libraries and checker implementations. A proof replay cannot establish mathematical priority or confirm that every explanatory step in the article accurately describes the formal proof. For a reproduction report, include the platform, source digest, tool versions, commands and first discrepancy or final result.

Nicholas Beauchamp directed the investigation and requested formal verification. OpenAI Codex developed the mathematical argument, wrote the Lean proofs and verification code, and drafted and revised the paper. Anthropic Claude reviewed earlier material and reported numerical checks on special cases.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

The portable export includes declarations from Lean, Mathlib and their dependencies. The [notices directory](notices/) gives the corresponding third-party terms and source revisions.
