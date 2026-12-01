# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs

Author: Dave Goel

## Papers (Zenodo)

- Short paper (v1.02): https://doi.org/10.5281/zenodo.24633644
- Expanded version (v1.03): https://doi.org/10.5281/zenodo.24633638

## What is in this repository

- `paper/` — frozen PDFs of the short paper (`goel_bresinsky_e6_constant_step_v1.02.pdf`) and expanded version (`goel_bresinsky_e6_constant_step_expanded_v1.03.pdf`).
- `tex/short/` — public LaTeX source for the short paper.
- `tex/expanded/` — public LaTeX source for the expanded version.
- [lean/](lean/) — Lean 4 statements and unconditional proofs (from Lean's three standard axioms alone) of Theorem 1.1 and every supporting lemma, proposition, corollary, theorem, and explicit semigroup witness in Sections 2–7 of the focused paper, together with the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map, and verification script.
- [comparator/](comparator/) — the theorem statements with their proofs left open and configuration for comparing them against the proof library with `lake comparator`.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
