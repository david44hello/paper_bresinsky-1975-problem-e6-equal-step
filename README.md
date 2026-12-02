# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs

Author: Dave Goel

## Papers (v2.00)

- **Focused paper (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01489
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633644
- **Expanded companion (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01490
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633638

## What is in this repository

- `paper/` — frozen PDFs of the focused paper (`goel_bresinsky_e6_constant_step_v2.00.pdf`) and expanded companion (`goel_bresinsky_e6_constant_step_expanded_v2.00.pdf`).
- `tex/short/` — public LaTeX source for the focused paper.
- `tex/expanded/` — public LaTeX source for the expanded companion.
- [lean/](lean/) — Lean 4 statements and unconditional proofs (pinned at tag [`v2.00`](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step/tree/v2.00/lean); from Lean's three standard axioms alone) of Theorem 1.1 and every supporting lemma, proposition, corollary, theorem, and explicit semigroup witness in Sections 2–7 of the focused paper, together with the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map, and verification script.
- [comparator/](comparator/) — the theorem statements with their proofs left open and configuration for comparing them against the proof library with `lake comparator`.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
