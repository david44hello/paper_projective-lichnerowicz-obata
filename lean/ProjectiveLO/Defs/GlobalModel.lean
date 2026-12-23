-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import ProjectiveLO.Defs.CoreEngines

/-!
# Global Closed-Manifold Interface (Theorem 1.1 and Corollary 1.3)

Explicit hypothesis structures isolating:
1. the theorems cited by the paper (Matveev 2007, Matveev 2012,
   Kiosak--Matveev 2010, Matveev--Mounoud 2010, Kobayashi 1972) and the case `D(g) = 1`
   (Section 2 of the paper), and
2. the smooth pseudo-Riemannian manifold calculus bridge (Sinjukov tensor,
   Bolsinov--Matveev local product charts, Riesz contour projectors, volume-density
   integration on closed hypersurfaces, and global Gallot--Tanno tensor extension).

No custom foundation declarations are introduced; every global theorem takes these
named structures explicitly as parameters, and `theorem_1_1_main` directly invokes four
unconditional core engine results from `ProjectiveLO.Paper.Theorems` (`lemma_3_1.1`,
`theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`).
-/

@[expose] public section

namespace ProjectiveLO.GlobalModel

open ProjectiveLO.CoreEngines

/-- Abstract representation of a closed connected smooth pseudo-Riemannian manifold `(M^n, g)`
of signature `(p, q)` (`p + q = n`), together with its projective and affine vector fields,
degree of mobility `D(g)`, and existence predicate for a non-constant global Gallot--Tanno
solution with parameter `B₀`. -/
structure ClosedConnectedManifold where
  Point : Type
  topSpace : TopologicalSpace Point
  compact : @CompactSpace Point topSpace
  connected : @ConnectedSpace Point topSpace
  p : ℕ
  q : ℕ
  Field : Type
  IsProjective : Field → Prop
  IsAffine : Field → Prop
  degMobility : ℕ
  degMobility_pos : 1 ≤ degMobility
  HasGallotTannoSolution : ℝ → Prop
  /-- Intrinsic predicate stating that `(M, g)` is not isometric up to nonzero constant
  rescaling to a quotient of the round sphere. -/
  IsNotRoundSphereQuotient : Prop

/-- Signature indefiniteness predicate: `p ≥ 1` and `q ≥ 1`. -/
def ClosedConnectedManifold.IsIndefinite (M : ClosedConnectedManifold) : Prop :=
  1 ≤ M.p ∧ 1 ≤ M.q

/-- Dimension `n = p + q`. -/
def ClosedConnectedManifold.dim (M : ClosedConnectedManifold) : ℕ :=
  M.p + M.q

/-- Data extracted by the smooth-manifold calculus bridge when a closed connected indefinite
manifold `M` with `n ≥ 3` and `D(g) = 2` admits a non-affine projective vector field `v`.
Each field isolates one smooth-manifold geometric fact, while all spectral, ODE,
maximum-principle, divided-difference, curvature-blowup, and algebraic closure
contradictions are proved unconditionally in `CoreEngines`.

The paper proves these facts in Sections 2–5. They are inputs here and are not proved in Lean.
If `ExternalLiterature M` holds, `M` is indefinite and `n ≥ 3`, no such data exist (`no_bridge`).
So the bridge input is as strong as the conclusion of Theorem 1.1 (`bridge_iff`), and Lean checks
the last deduction of the proof by contradiction. -/
structure SmoothD2Bridge (M : ClosedConnectedManifold) (v : M.Field) where
  /-- Step 1 (Section 2): From `D(g) = 2` and non-affine `v`, we obtain a canonical quadratic
  `Q` with a real non-constant bounded eigenvalue trajectory `ρ : ℝ → ℝ` solving `ρ' = Q(ρ)`. -/
  canonQuad : CanonQuad
  boundedTraj : ℝ → ℝ
  boundedTraj_ode : ∀ t : ℝ, HasDerivAt boundedTraj (canonQuad.evalR (boundedTraj t)) t
  boundedTraj_nonconst : ∃ t₁ t₂ : ℝ, boundedTraj t₁ ≠ boundedTraj t₂
  boundedTraj_bdd : ∃ B : ℝ, ∀ t : ℝ, |boundedTraj t| ≤ B
  /-- Step 2 (Sections 3–4): Once `Q = logistic` is proved, the maximal interior spectral rank
  `r_max ≥ 1` and algebraic multiplicity `k₁ ≥ 1` of a varying eigenvalue on `M_max` are well-defined. -/
  rMax : ℕ
  rMax_pos : 1 ≤ rMax
  k1 : ℕ
  k1_pos : 1 ≤ k1
  /-- Step 3 (Section 4): If `k₁ ≥ 2`, the compact spectral level set `K` carries the continuous
  invariant `J₁ : K → ℝ_{≥ 0}` positive at `p₀` with a local single-block perturbation raising `J₁`
  strictly above any positive value via Bolsinov--Matveev splitting. -/
  jordanLevelData :
    canonQuad = .logistic → 2 ≤ k1 →
      ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (J : K → ℝ) (p0 : K),
        Continuous J ∧ 0 < J p0 ∧
        (∀ q : K, 0 < J q →
          ∃ (Cq Δq ε : ℝ) (γ : ℝ → K),
            0 < Cq ∧ 0 < Δq ∧ 0 < ε ∧ J q = Cq * Δq ^ 2 ∧
            ∀ t ∈ Set.Ico (0 : ℝ) ε, J (γ t) = Cq * (Δq + ((k1 - 1 : ℕ) : ℝ) * t) ^ 2)
  /-- Step 4 (Section 5.1): Once `k₁ = 1` and `r_max ≥ 2`, Levi-Civita normal form and compact leaf
  prolongation across `U_{r_max}` yield constants `a ≠ 0`, `C ∈ ℝ` whose divided-difference sum
  `uniformDivDiff (lcProfile a C rMax)` vanishes at both corners `0` and `1`, and when `rMax = 2`
  the curvature-operator eigenvalue `rmax2CurvEig (lcProfile a C 2)` is uniformly bounded on `U₂`. -/
  diagRGe2Data :
    canonQuad = .logistic → k1 = 1 → 2 ≤ rMax →
      ∃ (a C : ℝ), a ≠ 0 ∧
        (∀ c : Fin rMax → ℝ, (∀ i, 0 < c i) → StrictMono c →
          Filter.Tendsto
            (fun ε : ℝ => uniformDivDiff (lcProfile a C rMax) (fun i => ε * c i))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (∀ c : Fin rMax → ℝ, (∀ i, 0 < c i) → StrictMono c →
          Filter.Tendsto
            (fun ε : ℝ => uniformDivDiff (lcProfile a C rMax) (fun i => 1 - ε * c (Fin.rev i)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
        (rMax = 2 → ∃ B : ℝ, ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 →
          |rmax2CurvEig (lcProfile a C 2) ρ₁ ρ₂| ≤ B)
  /-- Step 5 (Section 5.2): Once `k₁ = 1` and `r_max = 1`, volume-density integration on a closed
  regular level hypersurface `Σ` gives `(1/2)(-C - 1)(n - 1) Vol = 0` with `Vol > 0`, and once
  `C = -1` (and constant-block Jordan blocks are excluded by the Möbius flow bound), global
  clopen constancy of `B` yields a non-constant global Gallot--Tanno solution with `B₀ ≠ 0`. -/
  diagR1Data :
    canonQuad = .logistic → k1 = 1 → rMax = 1 →
      ∃ (C Vol B0 : ℝ),
        0 < Vol ∧
        (1 / 2 : ℝ) * (-C - 1) * ((M.dim - 1 : ℕ) : ℝ) * Vol = 0 ∧
        (C = -1 → B0 ≠ 0 ∧ M.HasGallotTannoSolution B0)

/-- The cited theorems used for Theorem 1.1 and Corollary 1.3, and the case `D(g) = 1`, which the
paper proves in Section 2, each stated for the one manifold `M`. -/
structure ExternalLiterature (M : ClosedConnectedManifold) where
  /-- Matveev (2012, Theorem 6): every projective vector field on a closed connected
  Lorentzian surface (`n = 2`) is affine. -/
  matveev_2012_dim2 :
    M.IsIndefinite → M.dim = 2 →
      ∀ v, M.IsProjective v → M.IsAffine v
  /-- Benenti--Sinjukov degree `D(g) = 1`: every projective vector field is homothetic,
  hence affine. -/
  deg_one_affine :
    M.degMobility = 1 →
      ∀ v, M.IsProjective v → M.IsAffine v
  /-- Kiosak--Matveev (2010) and Matveev--Mounoud (2010, Corollary 5.2): on a closed connected
  indefinite manifold with `n ≥ 3` and `D(g) ≥ 3`, every projective vector field is affine. -/
  kiosak_matveev_mounoud_ge3 :
    M.IsIndefinite → 3 ≤ M.dim → 3 ≤ M.degMobility →
      ∀ v, M.IsProjective v → M.IsAffine v
  /-- Matveev--Mounoud (2010, Theorem 1): on a closed connected indefinite manifold of dimension
  `n ≥ 3`, there is no non-constant smooth solution to the global Gallot--Tanno equation with
  `B₀ ≠ 0` (which forces `-B₀ g` to be positive-definite Riemannian of constant curvature `+1`). -/
  matveev_mounoud_2010_gallot_tanno :
    ∀ (B0 : ℝ),
      M.IsIndefinite → 3 ≤ M.dim → B0 ≠ 0 → M.HasGallotTannoSolution B0 → False
  /-- Matveev (2007): on a closed connected definite manifold (`p = 0` or `q = 0`, `n ≥ 2`)
  not isometric up to nonzero constant rescaling to a quotient of the round sphere, every
  projective vector field is affine. -/
  matveev_2007_definite :
    2 ≤ M.dim → (M.p = 0 ∨ M.q = 0) → M.IsNotRoundSphereQuotient →
      ∀ v, M.IsProjective v → M.IsAffine v

/-- Global Lie-group and covering descent context for Corollary 1.3. -/
structure Corollary13Context (M : ClosedConnectedManifold) where
  /-- Identity component of projective transformations equals identity component of affine
  transformations whenever the Lie algebras coincide (Kobayashi 1972, Chapter IV). -/
  Proj0EqAff0 : Prop
  kobayashi_lie_alg_to_group : (∀ v, M.IsProjective v → M.IsAffine v) → Proj0EqAff0
  /-- Descent of `Γ`-invariant projective fields on a cocompact isometric cover `M̃ → M = Γ \ M̃`. -/
  CoverField : Type
  IsCoverInvProj : CoverField → Prop
  IsCoverAffine : CoverField → Prop
  descend : CoverField → M.Field
  descend_proj : ∀ v, IsCoverInvProj v → M.IsProjective (descend v)
  pullback_affine : ∀ v, M.IsAffine (descend v) → IsCoverAffine v

end ProjectiveLO.GlobalModel
