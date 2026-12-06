# The projective Lichnerowicz--Obata conjecture holds in every signature

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_projective-lichnerowicz-obata).

These Lean 4 proofs establish, with zero custom Lean axioms and zero proof holes in `lean/ProjectiveLO/` and `lean/RegistrySolution.lean`, 14 mapped declarations organized into three parts:

- **6 complete unconditional Part I theorems (compared in `RegistryChallenge.lean` vs `RegistrySolution.lean`):** proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero external hypotheses — Theorem 1.2 (closed connected Heisenberg nilmanifold products $M^3 \times T^{n-3}$ of every indefinite signature $(p, q)$ with $n = p + q \ge 3$, free/proper/cocompact $\mathrm{Heis}_3(\mathbb{Z})$ deck action, explicit Sylvester signature, unique Koszul Levi-Civita connection, non-Killing affine field $K$, non-flat curvature, and non-constant sectional curvature on the totally geodesic $M^3$ factor and hence on the full product), Proposition 1.5 and Section 7 (noncompact complete projective flow on $(0, 1)_\rho \times N^{n-1}$, signature $(p, q)$, Levi-Civita connection, Sinjukov equation, projective non-affine $\mathcal{L}_v \nabla$ for every constant symmetric base metric $g_0$, warped-product sectional curvature formulas, and finite radial geodesic length $\pi/2$), and Proposition 6.1(1)--(3) (all-orders VSI obstruction for every real Jordan block size $k \ge 4$ via coordinate-degree induction on recursive $\nabla^m R$, vanishing of every complete metric contraction containing $N$ or $\nabla^m R$, strict nilpotency $\operatorname{tr}(\mathcal{R}^r) = 0$ and $\mathcal{R}^{2k} = 0$, concrete smooth-function realization on $\Delta \neq 0$, exact $\nabla\Lambda$ nilpotent blowup with $c_1 = 0$, and full $k = 4$ Riemann, Ricci, scalar curvature $S = 0$, and non-conformally-flat Weyl tensor).
- **6 standalone unconditional Part II core engines (`ProjectiveLO.Paper.Theorems`, outside `RegistryChallenge.lean`):** algebraic, ODE, spectral, maximum-principle, divided-difference, commutator, and Möbius-flow core engines supporting Proposition 1.4 and Sections 2--5, proved unconditionally from Lean's three standard axioms alone.
- **2 explicitly parameterized Part III global declarations (`ProjectiveLO.Paper.theorem_1_1_main` and `corollary_1_3_groups`, outside `RegistryChallenge.lean`):** assemble global Theorem 1.1 and Corollary 1.3(1)--(3) by invoking four Part II engine results (`lemma_3_1.1`, `theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`), isolating cited published theorems (`ExternalLiterature`) and the smooth pseudo-Riemannian manifold calculus bridge (`SmoothD2Bridge`, `Corollary13Context`) as explicit named parameters.

The [guide](WHAT_TO_READ.md) identifies the precise statements, proof structure, Mathlib/decide disclosures, and verification checks.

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
