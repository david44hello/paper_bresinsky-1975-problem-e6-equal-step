# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Papers & Registry

- **Focused paper (v4):**
  - PDF: [paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.pdf](paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.pdf) (`28 pages`)
  - LaTeX source: [tex/short/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.tex](tex/short/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.tex)
  - Permanent record: https://mathpreprints.org/ZPETN.DPRRZ
  - Hexagon: https://hexagonmath.org/2611.01489
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633644
  - Zenodo (v4): https://doi.org/10.5281/zenodo.25551603
  - Cryptographic timestamp proofs: [timestamps](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/main/timestamps)
- **Expanded companion (v3):**
  - PDF: [paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3.pdf](paper/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3.pdf) (`102 pages`)
  - LaTeX source: [tex/expanded/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3.tex](tex/expanded/Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3.tex)
  - Permanent record: https://mathpreprints.org/DTJMF.RSSJK
  - Hexagon: https://hexagonmath.org/2611.01490
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633638
  - Zenodo (v3): https://doi.org/10.5281/zenodo.25585147

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000062` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000062&version=1 registers 5 selected statements, covering presentation-size existence and Theorem 1.1, on tag https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.02/lean ). All 55 checked statements (covering 56 mapped claims: Theorem 1.1, all supporting lemmas, propositions, corollaries, theorems, and explicit semigroup witnesses of Sections 2–7, and the foundational Rosales and Herzog theorems) are proved unconditionally using only Lean's three standard axioms (open Conjecture 8.1 and the additional sections of the companion expanded paper lie outside this formalization).

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_v4.pdf`, v4, 28 pages) and expanded companion (`Goel_Bresinsky_problem_1975_e6_three_equal_step_pairs_expanded_v3.pdf`, v3).
- `tex/short/` — public LaTeX source for the focused paper (v4).
- `tex/expanded/` — public LaTeX source for the expanded companion (v3).
- [lean/](lean/) — Lean 4 statements and unconditional proofs (pinned at tag [`v2.00`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.00/lean); from Lean's three standard axioms alone) of Theorem 1.1 and every supporting lemma, proposition, corollary, theorem, and explicit semigroup witness in Sections 2–7 of the focused paper, together with `lean/README.md`, claim map, and verification script.
- [comparator/](comparator/) — the theorem statements with their proofs left open and configuration for comparing them against the proof library with `lake comparator`.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/v3/SHA256SUMS.txt) (62 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:38:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:25:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981275** (`2026-12-23 04:34:38 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:05:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981373** (`2026-12-24 01:36:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
