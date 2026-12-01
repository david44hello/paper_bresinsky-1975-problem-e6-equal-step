# Audit notes

## Scope

This Lean 4 formalization covers the results of this paper (*Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs*): all numbered theorems, propositions, lemmas, and corollaries in Sections 1–7, Table 1, the six explicit semigroups, the running-text claims listed in `CLAIM_MAP.tsv`, and Remark 1.2's scope clause.

- **Mapped rows in `CLAIM_MAP.tsv`:** 56 mapped rows covering 55 distinct Lean declarations in `BresinskyB.Paper.*` (Remark 1.2 part 1 shares `BresinskyB.Paper.theorem_1_1_main` with the headline Theorem 1.1 row).
- **Unmapped rows in `CLAIM_MAP.tsv`:** 3 rows (`Remark 1.2 / rem:scope (part 2)` and `Sec. 8 / expanded summary`, both referring to the companion expanded paper outside the focused paper, and `Conjecture 8.1 / conj:weighted_uniform`, an open conjecture in Section 8).
- **Assumptions:** None beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero custom axioms, zero `Cited/` axioms, zero external computer-check hypotheses, zero `sorry`, and zero `native_decide`.

## Route and formalization notes

- **Rosales formula (`rosales_presentation_formula`).** Proved from the minimal-presentation definition via the generator/factorization graph component bridge in `Bresinsky/` and `BresinskyB/Proofs/Foundations.lean`, paired with `bettiFinset_iff_isBetti_and_finite`.
- **Herzog's three-generator theorem (`herzog_three_gen`).** Proved directly from scratch in `BresinskyB/Proofs/Herzog.lean` for both complete-intersection and non-CI 3-generated numerical subsemigroups (including the full any-two `ℤ`-basis property).
- **Dual maps.** The paper's $\psi^*(h) = F - h + g_0 + g_2 + g_5$ and $\psi_*(h) = \psi^*(h) + \delta$ are named `Hstar` and `Hsub` in `BresinskyB/Defs/Walks.lean`.
- **Minimal-mode comparator.** `comparator/ReleaseChallenge.lean` imports only `BresinskyB.Defs.Walks` (and transitively `BresinskyB.Defs.Core` and the foundational `Bresinsky/` modules), with no module of `BresinskyB/Proofs` imported.

## Text alignment

Mapped line numbers in `CLAIM_MAP.tsv` refer to version `2.00` of the focused paper (`goel_bresinsky_e6_constant_step.tex`, text-final freeze MD5 `fd8a91b939a178ba4eca24d63920ce2c`, whose Sections 2–7 core is shared verbatim with the companion expanded version `2.00` in `sections/sec2_7_core.tex`, MD5 `1411d8ef76243820b256d896a5922c8f`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
