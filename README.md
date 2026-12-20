# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v3, December 20, 2026):**
  - PDF: [paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v3.pdf](paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v3.pdf) (`28 pages`)
  - LaTeX source: [tex/short/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v3.tex](tex/short/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v3.tex)
  - Hexagon: https://hexagonmath.org/2611.01489
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633644
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25457785
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/main/timestamps)
  - Palomar Registry (`PALOMAR-2026-12-03-000062` v1): https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000062&version=1 (anchored at tag [`v2.02`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.02/lean))
- **Expanded companion (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01490
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633638

Version v3 standardizes the front-page Lean verification wording and public chronology of the focused paper; the mathematics and Lean 4 formalization are unchanged. The full Lean 4 formalization is preserved at immutable tag [`v2.00`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.00/lean), and the Palomar registration is anchored at immutable tag [`v2.02`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.02/lean).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v3.pdf`, v3, 28 pages) and expanded companion (`goel_bresinsky_e6_constant_step_expanded_v2.00.pdf`, v2.00).
- `tex/short/` — public LaTeX source for the focused paper (v3).
- `tex/expanded/` — public LaTeX source for the expanded companion (v2.00).
- [lean/](lean/) — Lean 4 statements and unconditional proofs (pinned at tag [`v2.00`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.00/lean); from Lean's three standard axioms alone) of Theorem 1.1 and every supporting lemma, proposition, corollary, theorem, and explicit semigroup witness in Sections 2–7 of the focused paper, together with `lean/README.md`, claim map, and verification script.
- [comparator/](comparator/) — the theorem statements with their proofs left open and configuration for comparing them against the proof library with `lake comparator`.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (62 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:38:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
