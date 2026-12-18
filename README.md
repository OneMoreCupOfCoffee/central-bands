# A uniform central band estimate for products of finite probability orders

Nicholas Beauchamp · [ORCID](https://orcid.org/0009-0003-4940-3863) · Preprint v1 · 18 December 2026

[Read the paper](paper/central-bands.pdf) · [LaTeX source](paper/main.tex) · [Download the release](https://github.com/OneMoreCupOfCoffee/central-bands/releases/tag/v1) · [Reproduce the checks](REPRODUCTION.md)

How much probability can a family carry if it may meet each chain in at most a given number of points? In every factor, assign centered scores of minimum variance that rise by at least one at every strict comparison. Add the scores and keep the points in a central half-open interval whose width is the allowed number.

For a product of n finite probability orders, the ratio of the optimum mass to this band’s mass is at most 1 + C/n for large n. Each factor must contain a strict comparison and all atom probabilities must share a positive lower bound. The same scores work simultaneously for every positive integer width. Only the lower bound on the probabilities determines the constant.

The paper discusses earlier work on central families in products of orders. The example in Section 6 concerns the specified half-open band. Other choices of the family may do better.

## What Lean checks

[Question.lean](bands/review/Question.lean) states the uniform estimate independently of the proof. [Seal.lean](bands/review/Seal.lean) derives it from the solution. The five-point example establishing sharpness for this particular band is a written argument in Section 6. The exported theorem concerns the upper bound and admissibility of the band.

The portable proof starts at `Review.certified`. Compare the [printed declarations](evidence/export/readback.txt) with the theorem in the paper. Each target must be read with its definitions and quantifiers.

## Checking the release

Use Python 3.11 or later in a clean copy of this repository.

~~~text
python -I -B verify.py audit
~~~

The audit checks file digests. For proof replay, download the [Lean supplement](https://github.com/OneMoreCupOfCoffee/central-bands/releases/download/v1/central-bands-lean-supplement.zip), extract it and follow the [reproduction guide](REPRODUCTION.md). The release includes a separate PDF, TeX source and SHA-256 checksums. To compile the paper locally, run `pdflatex -no-shell-escape -halt-on-error main.tex` three times in the paper directory.

## Research contributions

Nicholas Beauchamp directed the investigation and requested formal verification. OpenAI Codex developed the mathematical argument, wrote the Lean proofs and verification code, and drafted and revised the paper. Anthropic Claude reviewed earlier material and reported numerical checks on special cases.

The text is primarily AI-generated. At release, the contributor reported that no part of the mathematical contribution had been both checked and understood by a human. All reported proof checks are local. Independent reproduction, specialist review and assessment of priority remain open.

See the [citation metadata](CITATION.cff) and [third-party notices](notices/).
