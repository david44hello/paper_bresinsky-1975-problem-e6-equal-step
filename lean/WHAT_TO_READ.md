# A guide to the Lean proofs

A symmetric 6-generated numerical semigroup $H = \langle g_0, g_1, g_2, g_3, g_4, g_5 \rangle \subseteq \mathbb{N}$ is *constant-step* (three equal-step pairs) when its minimal generators satisfy $g_1 - g_0 = g_3 - g_2 = g_5 - g_4 = \delta > 0$, with Frobenius number $F(H)$ satisfying $z \in H \iff F(H) - z \notin H$ for all $z \in \mathbb{Z}$. The Lean library formalizes these hypotheses as `SixConstantStep` with no ordering assumption on $\{g_0, g_2, g_4\}$ and no complete-intersection assumption on the 3-generated subsemigroups. [Core definitions](BresinskyB/Defs/Core.lean) · [Walks and stop types](BresinskyB/Defs/Walks.lean)

| Paper result | What the proof establishes | Source |
| --- | --- | --- |
| Theorem 1.1(1) | Sharp three-pair multiplicity $M_3(H) \le 3$, with equality attained. | [Statements](BresinskyB/Paper/Statements.lean) and [Sec5_ThreePair](BresinskyB/Proofs/Sec5_ThreePair.lean) |
| Theorem 1.1(2) | Two-pair walk ceilings across all nine ordered stop types ($\mathrm{C}$-stops $\le 1$; sharp bounds $\mathrm{BB} \le 2$, $\mathrm{BA}/\mathrm{AB} \le 3$, $\mathrm{AA} \le 3$, and $K_{\max}(H) \le 3$). | [Statements](BresinskyB/Paper/Statements.lean), [Sec6_NonAA](BresinskyB/Proofs/Sec6_NonAA.lean), and [Sec7_AA](BresinskyB/Proofs/Sec7_AA.lean) |
| Theorem 1.1(3) | Global minimal presentation bound $\rho(H) \le 81 + 54 K_{\max}(H) + 2 M_3(H) \le 249$ and $S_{\mathrm{CS}}(6) \le 249$. | [Statements](BresinskyB/Paper/Statements.lean) and [MainAssembly](BresinskyB/Proofs/MainAssembly.lean) |
| Section 2 (Lemmas 2.1, 2.5; Theorem 2.2; Corollary 2.3; Proposition 2.4) | Four-sum edge collapse, universal no-wrap for isolated matched pairs in $2k$ generators ($k \ge 2$), dual no-wrap and jump-free $X$-shift, three-dimensional box-partition duality, and unconditional axis bounds. | [Sec2_NoWrap](BresinskyB/Proofs/Sec2_NoWrap.lean) and [Sec2_BoxDual](BresinskyB/Proofs/Sec2_BoxDual.lean) |
| Section 3 (Lemma 3.1; Propositions 3.2–3.4) | Singleton budget ($\le 12$), 13-orbit classification, unified six-slot collapse ($\le 6$), remaining three non-matched orbits ($\le 12$ and $\le 24$), and combined non-matched + special four-sum budget ($\le 60$). | [Sec3_Orbits](BresinskyB/Proofs/Sec3_Orbits.lean) and [Sec3_NonMatched](BresinskyB/Proofs/Sec3_NonMatched.lean) |
| Section 4 (Lemmas 4.1–4.4; Propositions 4.5–4.6; Theorem 4.7) | Same-orientation walk lock, at most 3 chains of walks, walk-gap lock ($\le 2$ top-A, $\le 2$ bottom-A, $\le 3$ walks per chain), two-pair budget ($\le 27 K_{\max}$), minimal-multiple exclusion ($\le 6$), and pair-quadruple reduction ($\le 27 K_{\max} + 21$). | [Sec4_Walks](BresinskyB/Proofs/Sec4_Walks.lean) and [Sec4_PairQuad](BresinskyB/Proofs/Sec4_PairQuad.lean) |
| Section 5 (Lemma 5.1; Theorem 5.2) | Unique unwrapped representations on $B_{123}$, single-line involution and center lock, yielding $M_3(H) = K \le 3$ (contribution $\le 6$) with attaining witness $M_3 = 3$ and example $M_3 = 0$. | [Sec5_ThreePair](BresinskyB/Proofs/Sec5_ThreePair.lean) and [Witnesses](BresinskyB/Proofs/Witnesses.lean) |
| Section 6 (Lemmas 6.1, 6.3; Propositions 6.2, 6.4–6.5) | Walk shifts and endpoint exclusions, Type-B boundary characterization, six-axis membership and Herzog barriers, $\mathrm{C}$-stop bound ($K \le 1$), corner comparison at Type-B stops, $\mathrm{BA}/\mathrm{AB}$ sharp bound ($K \le 3$), and $\mathrm{BB}$ sharp bound ($K \le 2$). | [Sec6_NonAA](BresinskyB/Proofs/Sec6_NonAA.lean) and [Witnesses](BresinskyB/Proofs/Witnesses.lean) |
| Section 7 (Lemmas 7.1, 7.3–7.6; Proposition 7.2; Theorem 7.7) | Existence of `AAWalkData` for every maximal $\mathrm{AA}$ walk ($K \ge 2$), weight rigidity and Herzog pinning, interior case ($p, s, p', s' \ge 1$), exceeding-corner elimination, boundary saturation, and sharp $\mathrm{AA}$ walk bound ($K \le 3$) with witness $\rho = 22$. | [Sec7_AA](BresinskyB/Proofs/Sec7_AA.lean) and [Witnesses](BresinskyB/Proofs/Witnesses.lean) |
| Foundational bridges | Rosales minimal-presentation cardinality formula $\rho(H) = \sum_{h \in \operatorname{Betti}(H)} (c(h) - 1)$, exact characterization and finiteness of Betti elements (`bettiFinset_iff_isBetti_and_finite`), and Herzog's 3-generator minimal relation theorem (CI and non-CI $\mathbb{Z}$-basis cases), all proved inside Lean without custom axioms. | [Foundations](BresinskyB/Proofs/Foundations.lean) and [Herzog](BresinskyB/Proofs/Herzog.lean) |

## Scope, assumptions, and notation

Every result of this paper (the numbered statements, Table 1, and the claims listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)) is proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Nothing is assumed as a cited axiom, and no external computer check is used as a hypothesis.

- **Expanded version.** The further families discussed in the companion expanded paper (Sections 8–11 of that edition, noted in Remark 1.2) are outside the focused paper and are recorded as unmapped in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).
- **Finiteness of counted sets.** `BresinskyB.Paper.bettiFinset_iff_isBetti_and_finite` establishes that `bettiFinset g hc` equals `{h | IsBetti g h}` and is finite, and `BresinskyB.Paper.maximal_walks_finite` establishes finiteness of `{p : ℕ × ℕ | IsMaximalWalk (twoPairSlot g i j) δ p.1 p.2}` for every `i ≠ j`, ensuring that every `Set.ncard` bound in `Statements.lean` (over Betti subsets and over `(start, length)` walk sets) counts a genuinely finite set.
- **Notation correspondence.** In the Lean definitions, the dual involution $\psi^*(h) = F - h + g_0 + g_2 + g_5$ and its shift $\psi_*(h) = \psi^*(h) + \delta$ are named `Hstar` and `Hsub`; the three-pair multiplicity $M_3(H)$ is `M3`; the maximum two-pair walk length $K_{\max}(H)$ is `Kmax`; and the uniform supremum $S_{\mathrm{CS}}(6)$ is `S_CS6` (valued in `ENat`).
- **Explicit semigroup verification.** All six explicit semigroups ($M_3 = 0$, $M_3 = 3$, $\mathrm{BB}$ $K=2$, $\mathrm{BA}$ $K=3$, $\mathrm{AB}$ $K=3$ with $\rho = 20$, and $\mathrm{AA}$ $K=3$ with $\rho = 22$) are verified directly inside Lean's kernel via sound certificate checkers (with no `native_decide`).
- **Shared definitions carried unchanged from the companion repository.** The 21 modules under `Bresinsky/` (`Atoms.lean`, `BettiSupport.lean`, `ComponentBudget.lean`, `ComponentBudgetLower.lean`, `ComponentSupports.lean`, `Cube.lean`, `CubeBox.lean`, `CubeWitness.lean`, `DivisorGluing.lean`, `FinitePresentation.lean`, `FiveStatements.lean`, `GeneratorGraph.lean`, `Gluing.lean`, `GluingPresentation.lean`, `MixedSupports.lean`, `Partitions.lean`, `Presentation.lean`, `PresentationUpper.lean`, `PseudoFrobenius.lean`, `PureCharges.lean`, and `Type.lean`) are carried over verbatim from the companion repository `david44hello/paper_bresinsky-1975-problem` (`v1.00`) to supply the numerical-semigroup presentation and Rosales-graph foundation.

## Verification

This release was checked on Linux (`x86_64`) with Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `v4.35.0`; staged cold build from empty peaked at `4.90 GiB` on `Sec7_AA_UXKill`, with all modules under `5.0 GiB`):

- **Build, source scan, and axiom audit:** `bash scripts/check.sh` completed with exit `0`, printing `Audited 55 distinct declarations across 56 mapped rows (3 unmapped).` and `PASS Build, source scan and mapped declaration audit.`, with an independent `#print axioms` check confirming all 55 declarations use only `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero `native_decide`, zero custom axioms).
- **Whole-library kernel replay and external export checkers:** Fresh olean replay accepted all 42 declaration-bearing modules on the base proof tree, and accepted the changed `Statements` module again on the proof candidate. The root module `BresinskyB` declares no constants to replay. The whole-library `leanexport` (`950` safe constants, `missing = 0`, `18,786` declaration records, `400,285,585` bytes, SHA-256 `33afe8cac57612343a695a7b651b5be52d869a634bcfdce47d1d87971fecad45`, standard axioms only) was accepted by all seven export checker runs: `leanchecker --from-export` (`bin/leanchecker` SHA-256 `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`), `leanchecker-paranoid --from-export` (`bin/leanchecker-paranoid` SHA-256 `ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`), `lean4lean --import` (`18,783` declarations), bundled `nanoda` (`19,802` declarations), standalone `nanoda 0.4.32` (SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`, `19,802` declarations), `con-leche --verified` (`18,786` declarations), and `con-ron --verified` (`18,786` declarations).
- **Statement comparison (`lake comparator` using `nanoda 0.4.32`):** Both `lake comparator` (standard) and `lake comparator --paranoid` (all seven kernel runs: standalone `nanoda 0.4.32`, `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`, and Lean's default kernel) accepted all 55 theorem statements in `comparator/ReleaseChallenge.lean` against `BresinskyB` (`Your solution is okay!`). See [comparator/README.md](../comparator/README.md) for the exact `nanoda 0.4.32` configuration setting.

To run the statement comparison on Linux with Lake and Bubblewrap, start at the repository root. Use a temporary project so the statement file stays separate from the proof library.

```sh
project=$(mktemp -d)
cp -R lean/Bresinsky lean/BresinskyB lean/BresinskyB.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/ReleaseChallenge.lean comparator/comparator.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  lake comparator --config=comparator.json
  lake comparator --config=comparator.json --paranoid
)
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
