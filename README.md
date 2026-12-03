# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDFs and LaTeX sources lives on `main` and at the Zenodo/Hexagon links below).

## Papers (v2.00)

- **Focused paper (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01489
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633644 (v2.00: https://doi.org/10.5281/zenodo.24734407)
- **Expanded companion (v2.00):**
  - Hexagon: https://hexagonmath.org/2611.01490
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24633638 (v2.00: https://doi.org/10.5281/zenodo.24734406)

## Contents

- [lean/](lean/) — Lean 4 statements and unconditional proofs (from Lean's three standard axioms alone) of Theorem 1.1 and every supporting lemma, proposition, corollary, theorem, and explicit semigroup witness in Sections 2–7 of the focused paper, together with the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map, verification script, and Palomar Registry metadata (`formalization.yaml`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`).
- [comparator/](comparator/) — the theorem statements with their proofs left open and configuration for comparing them against the proof library with `lake comparator`.

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
