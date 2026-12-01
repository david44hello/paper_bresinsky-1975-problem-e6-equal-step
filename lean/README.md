# Bresinsky's problem (1975) has an affirmative answer for three equal-step pairs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bresinsky-1975-problem-e6-equal-step).

For every symmetric 6-generated numerical semigroup whose minimal generators form three equal-step pairs $g_1 - g_0 = g_3 - g_2 = g_5 - g_4 = \delta > 0$, the proofs establish from Lean's three standard axioms alone the sharp three-pair bound $M_3(H) \le 3$, the two-pair walk ceilings across all nine endpoint stop types (sharp for $\mathrm{BB} \le 2$, $\mathrm{BA}/\mathrm{AB} \le 3$, $\mathrm{AA} \le 3$, and $K_{\max}(H) \le 3$; $\le 1$ for the five $\mathrm{C}$-stopped types), and the uniform minimal presentation bound $\rho(H) \le 81 + 54 K_{\max}(H) + 2 M_3(H) \le 249$ ($S_{\mathrm{CS}}(6) \le 249$), together with all six explicit semigroups and the foundational Rosales and Herzog theorems.

The Lean statements formalize the complete focused paper with no ordering assumption on $\{g_0, g_2, g_4\}$ and no custom axioms or computer-checked external hypotheses. The [guide](WHAT_TO_READ.md) identifies the precise statements, proofs, and verification checks.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
