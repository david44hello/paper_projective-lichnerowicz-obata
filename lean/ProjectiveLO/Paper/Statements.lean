-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import ProjectiveLO.Defs.CoreEngines
public import ProjectiveLO.Defs.GlobalModel
public import ProjectiveLO.Defs.Heisenberg
public import ProjectiveLO.Defs.NoncompactModel
public import ProjectiveLO.Defs.VSIBlock

/-!
# Frozen Paper Statements

Canonical frozen `Prop` statements for every theorem, proposition, lemma, and corollary
in *The projective Lichnerowicz--Obata conjecture holds in every signature*.

- **Part I** (100% unconditional geometric constructions and all-orders VSI obstruction):
  Theorem 1.2 (`theorem_1_2_sharpness_stmt`),
  Proposition 1.5 (`proposition_1_5_noncompact_stmt`),
  Proposition 6.1(1)–(3) (`proposition_6_1_vsi_all_orders_stmt`,
  `proposition_6_1_smooth_base_stmt`, `proposition_6_1_nabla_lambda_stmt`,
  `proposition_6_1_k4_weyl_stmt`).
- **Part II** (100% unconditional algebraic, spectral, ODE, maximum-principle,
  divided-difference, curvature-blowup, Möbius, and 2D Lorentzian core engines):
  Lemma 2.1 (`lemma_2_1_canonical_reduction_stmt`),
  Lemma 3.1 (`lemma_3_1_spectral_riccati_and_bezout_stmt`),
  Theorems 4.2 & 4.3 (`theorem_4_2_and_4_3_single_block_max_principle_stmt`),
  Section 5.1 (`section_5_1_divided_difference_and_rmax2_blowup_stmt`),
  Section 5.2 (`section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno_stmt`),
  Proposition 1.4 (`proposition_1_4_lorentzian_surface_core_stmt`).
- **Part III** (Global closed-manifold closure explicitly parameterized by
  `ExternalLiterature` and `SmoothD2Bridge`):
  Theorem 1.1 (`theorem_1_1_main_stmt`) and Corollary 1.3 (`corollary_1_3_groups_stmt`).
-/

@[expose] public section

namespace ProjectiveLO.Paper

open scoped Matrix ContDiff
open ProjectiveLO.Heisenberg
open ProjectiveLO.NoncompactModel
open ProjectiveLO.VSIBlock
open ProjectiveLO.CoreEngines
open ProjectiveLO.GlobalModel

/-! ## Part I: Unconditional Geometric Sharpness & All-Orders VSI Obstruction -/

/-- **Theorem 1.2** (Sharpness of "affine" versus "Killing" for all `n ≥ 3` and all
indefinite signatures `(p, q)`):
For every `p, q ≥ 1` with `n = p + q ≥ 3`, the Heisenberg nilmanifold product
`M³ × T^{n-3}` equipped with `σ g₃ ⊕ g_flat` is closed (compact) and connected,
has exact signature `(p, q)`, admits a unique Koszul Levi-Civita connection in its
global `Heis_3(ℤ)`-invariant frame, carries the globally smooth `Heis_3(ℤ)`-invariant
vector field `K = ∂_y + z ∂_x` which is non-Killing (`ℒ_K g₃ = 2 dz ⊗ dz ≠ 0`) yet
affine (`∇(ℒ_K g₃) = 0` and `ℒ_K ∇ = 0`), and is non-flat (`R(e₃, e₂) e₂|_{z=0} = 12π² e₁`)
with non-constant sectional curvature. -/
def theorem_1_2_sharpness_stmt : Prop :=
  (gamma3 * gamma2 * gamma3⁻¹ * gamma2⁻¹ = gamma1) ∧
  (∀ g : Heis3Z, ∀ p : ℝ × ℝ × ℝ, heisAction g p = p → g = 1) ∧
  (∀ K : Set (ℝ × ℝ × ℝ), IsCompact K →
    ({g : Heis3Z | ∃ p ∈ K, heisAction g p ∈ K}).Finite) ∧
  (∀ p : ℝ × ℝ × ℝ, ∃ g : Heis3Z,
    (heisAction g p).1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (heisAction g p).2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    (heisAction g p).2.2 ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ g : Heis3Z, ∀ z : ℝ, ∀ a : Fin 3,
    heisDiff g *ᵥ heisFrameVec z a = heisFrameVec (z + (g.c : ℝ)) a) ∧
  (∀ g : Heis3Z, ∀ z : ℝ, g3Frame (z + (g.c : ℝ)) = g3Frame z) ∧
  (∀ z : ℝ, 1 ≤ heisL z) ∧
  IsLeviCivitaOnHeisFrame heisGamma ∧
  (∀ Γ, IsLeviCivitaOnHeisFrame Γ → Γ = heisGamma) ∧
  (∀ z a b, lieDerivK_g3 z a b = if a = 2 ∧ b = 2 then 2 else 0) ∧
  (∀ z, lieDerivK_g3 z 2 2 ≠ 0) ∧
  (∀ z a b c, covDeriv_lieK_g3 z a b c = 0) ∧
  (∀ z a b c, lieDerivK_nabla z a b c = 0) ∧
  (∀ z, heisRiemann z 2 1 1 0 = -(heisL z) * deriv (deriv heisL) z) ∧
  (heisRiemann 0 2 1 1 0 = 12 * Real.pi ^ 2 ∧ heisRiemann 0 2 1 1 0 ≠ 0) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → 3 ≤ p + q →
    CompactSpace (HeisTorus (p + q)) ∧
    ConnectedSpace (HeisTorus (p + q)) ∧
    (∀ z : ℝ, ∃ (P : Matrix (Fin 3 ⊕ Fin (p + q - 3)) (Fin (p + q)) ℝ)
        (Q : Matrix (Fin (p + q)) (Fin 3 ⊕ Fin (p + q - 3)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      Pᵀ * gProductFrame p q z * P = signatureDiag p q) ∧
    (∀ κ : ℝ, ¬ HasConstSectCurvHeis (heisSigma p) κ))

/-- **Proposition 1.5** (Sharpness of compactness) and **Section 7** geodesic incompleteness:
On `(0, 1)_ρ × N^{n-1}` with `g = dρ² / (4ρ(1 - ρ)) + ρ g₀` and `v = ρ(1 - ρ) ∂_ρ`:
1. `Φ_t(ρ) = ρ e^t / (1 - ρ + ρ e^t)` is a complete global flow on `(0, 1)` solving `∂_t Φ = v(Φ)`;
2. `g` has exact signature `(p, q)` for `g₀ = signatureDiag (p - 1) q`;
3. `A = ρ ∂_ρ ⊗ dρ ⊕ 0` solves Sinjukov's compatibility equation `∇_X A = X^♭ ⊗ Λ + Λ^♭ ⊗ X`;
4. `ℒ_v g = -g A - (tr A - 1) g`, and the Koszul connection variation satisfies
   `(ℒ_v ∇)_X Y = -(1/2) dρ(X) Y - (1/2) dρ(Y) X ≠ 0` (projective, non-affine);
5. under `ρ = sin² t` (`t ∈ (0, π/2)`), `K(∂_t, Y) = +1` and `K(Y, Z) = 1 + (K_{g₀} - 1) / sin² t`,
   which is non-constant for flat `g₀` (`K_{g₀} = 0`, `n ≥ 3`) and constant `+1` for `n = 2`;
6. the radial geodesic length from `0` to `1` is finite: `∫_0^1 dρ / (2 √(ρ(1 - ρ))) = π / 2`. -/
def proposition_1_5_noncompact_stmt : Prop :=
  (∀ t ρ : ℝ, 0 < ρ → ρ < 1 →
    0 < noncompactFlow t ρ ∧ noncompactFlow t ρ < 1 ∧
    noncompactFlow 0 ρ = ρ ∧
    (∀ s : ℝ, noncompactFlow (s + t) ρ = noncompactFlow s (noncompactFlow t ρ)) ∧
    HasDerivAt (fun u => noncompactFlow u ρ) (warpV (noncompactFlow t ρ)) t) ∧
  (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ (P : Matrix (Unit ⊕ Fin ((p - 1) + q)) (Fin (p + q)) ℝ)
      (Q : Matrix (Fin (p + q)) (Unit ⊕ Fin ((p - 1) + q)) ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧
      Pᵀ * gWarp (signatureDiag (p - 1) q) ρ * P = signatureDiag p q) ∧
  (∀ (m : ℕ) (g0 : Matrix (Fin m) (Fin m) ℝ), g0ᵀ = g0 →
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      (∀ a b c, warpGamma g0 ρ a b c = warpGamma g0 ρ b a c) ∧
      (∀ a b c,
        warpDirDeriv a (fun r => gWarp g0 r b c) ρ =
          ∑ d, warpGamma g0 ρ a b d * gWarp g0 ρ d c +
            ∑ d, gWarp g0 ρ b d * warpGamma g0 ρ a c d) ∧
      (∀ a b c, covDerivWarpA g0 ρ a b c = sinjukovWarpRHS g0 ρ a b c) ∧
      (∀ a b, lieDerivV_gWarp g0 ρ a b =
        -(∑ d, gWarp g0 ρ a d * sinjukovWarpA m ρ d b) - (ρ - 1) * gWarp g0 ρ a b) ∧
      (∀ a b c,
        2 * (∑ d, warpProjTensor a b d * gWarp g0 ρ d c) =
          covDeriv_lieV_gWarp g0 ρ a b c
            + covDeriv_lieV_gWarp g0 ρ b a c
            - covDeriv_lieV_gWarp g0 ρ c a b) ∧
      (warpProjTensor (m := m) (Sum.inl ()) (Sum.inl ()) (Sum.inl ()) ≠ 0)) ∧
  (∀ t : ℝ, 0 < t → t < Real.pi / 2 →
    warpSectCurvMixed t = 1 ∧
    (∀ K_g0 : ℝ, warpSectCurvHoriz K_g0 t = 1 + (K_g0 - 1) / (Real.sin t) ^ 2)) ∧
  (warpSectCurvHoriz 0 (Real.pi / 4) ≠ warpSectCurvHoriz 0 (Real.pi / 3) ∧
    warpSectCurvHoriz 0 (Real.pi / 4) ≠ 1) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ = Real.arcsin (1 - 2 * ε)) ∧
  Filter.Tendsto
    (fun ε : ℝ => ∫ ρ in ε..(1 - ε), radialArcIntegrand ρ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2))

/-- **Proposition 6.1(1)** (All-orders VSI obstruction for every real Jordan block size `k ≥ 4`):
For every `k ≥ 4` and every differential base `B : DiffBase k R`:
1. the canonical frame satisfies `[e_a, e_b] = ∑_c c^c_{ab} e_c` (`[e_a, e_k] = -a Δ⁻¹ e_{a+1}`);
2. `vsiGamma` is torsion-free and `h₁`-metric-compatible (the unique Levi-Civita connection);
3. by all-orders coordinate-degree induction, every nonzero component of `∇^m R` (`m ≥ 0`)
   satisfies `ν(∇^m R) + (3k - 1) + m(k - 1) ≤ ∑_{r} (idx r + 1)`;
4. every complete metric contraction of `(h₁, h₁⁻¹, N, R, ∇R, ∇²R, ...)` containing at least
   one factor of `N` or `∇^m R` (`m ≥ 0`) vanishes identically;
5. the curvature operator `ℛ : 𝔰𝔬(h₁) → 𝔰𝔬(h₁)` satisfies `tr(ℛ^r) = 0` for all `r ≥ 1`
   and is strictly nilpotent (`ℛ^{2k} = 0`). -/
def proposition_6_1_vsi_all_orders_stmt : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
    ∀ {R : Type} [CommRing R] [Algebra ℝ R] (B : DiffBase k R),
      (∀ (a b : Fin k) (p : VSIRing k R),
        eFrame k B a (eFrame k B b p) - eFrame k B b (eFrame k B a p) =
          ∑ c : Fin k, cStruct k B a b c * eFrame k B c p) ∧
      (∀ a b c : Fin k, vsiGamma k B a b c - vsiGamma k B b a c = cStruct k B a b c) ∧
      (∀ a b c : Fin k, vsiGammaLow k B a b c + vsiGammaLow k B a c b = 0) ∧
      (∀ (m : ℕ) (idx : Fin (m + 4) → Fin k),
        covDerivR k B m idx ≠ 0 →
          weightedDeg k (covDerivR k B m idx) + (((3 * k - 1) + m * (k - 1) : ℕ) : WithBot ℕ)
            ≤ ((∑ r : Fin (m + 4), ((idx r).val + 1) : ℕ) : WithBot ℕ)) ∧
      (∀ (s p : ℕ) (L : Fin s → VSIFactor) (P : CompletePairing L p),
        (∃ j : Fin s, L j ≠ .metric) → completeContraction k B L P = 0) ∧
      (∀ r : ℕ, 1 ≤ r → Matrix.trace ((curvOpMatrix k B) ^ r) = 0) ∧
      ((curvOpMatrix k B) ^ (2 * k) = 0)

/-- Concrete `C^∞` realization of `DiffBase k` on `Ω_F = {(ρ, y) ∈ ℝ² | F(ρ) + (k - 1) y ≠ 0}`
for every `k ≥ 4` and every smooth profile `F : ℝ → ℝ` (`ContDiff ℝ ∞ F`), binding `B.dRho`
and `B.dY` to the actual partial derivatives on `Ω_F`. -/
def proposition_6_1_smooth_base_stmt : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (B : DiffBase k R)
      (eval : R → ℝ × ℝ → ℝ),
      (∀ p ∈ vsiOmega k F, eval B.delta p = F p.1 + ((k - 1 : ℕ) : ℝ) * p.2) ∧
      (∀ p ∈ vsiOmega k F, eval B.invDelta p = (F p.1 + ((k - 1 : ℕ) : ℝ) * p.2)⁻¹) ∧
      (∀ φ ψ, ∀ p ∈ vsiOmega k F, eval (φ + ψ) p = eval φ p + eval ψ p) ∧
      (∀ φ ψ, ∀ p ∈ vsiOmega k F, eval (φ * ψ) p = eval φ p * eval ψ p) ∧
      (∀ (c : ℝ), ∀ p ∈ vsiOmega k F, eval (c • (1 : R)) p = c) ∧
      (∀ φ, ∀ p ∈ vsiOmega k F,
        HasDerivAt (fun t => eval φ (t, p.2)) (eval (B.dRho φ) p) p.1) ∧
      (∀ φ, ∀ p ∈ vsiOmega k F,
        HasDerivAt (fun s => eval φ (p.1, s)) (eval (B.dY φ) p) p.2)

/-- **Proposition 6.1(2)** (Exact `∇Λ` nilpotent blowup and vanishing of the linear
coefficient `c₁` for all `k ≥ 4`):
For every `k ≥ 4` and every `B : DiffBase k R`,
`∇Λ = -(k(k - 2) / (4 Δ²)) N^{k-2} - (k e_k(Δ) / (2 Δ²)) N^{k-1}`,
and in any expansion `∇Λ = ∑_{m=0}^{k-1} c_m N^m`, the linear coefficient `c₁` vanishes. -/
def proposition_6_1_nabla_lambda_stmt : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
    ∀ {R : Type} [CommRing R] [Algebra ℝ R] (B : DiffBase k R),
      nablaLambdaMat k B =
        (MvPolynomial.C (σ := Fin (k - 2)) (-(((k * (k - 2) : ℕ) : ℝ) / 4) • (B.invDelta * B.invDelta))) •
            ((nilpOpMat k (R := R)) ^ (k - 2))
          + (MvPolynomial.C (σ := Fin (k - 2)) (-((k : ℝ) / 2) • (B.invDelta * B.invDelta))
              * eLast k B (MvPolynomial.C B.delta)) •
            ((nilpOpMat k (R := R)) ^ (k - 1)) ∧
      (∀ c : Fin k → VSIRing k R,
        nablaLambdaMat k B = ∑ m : Fin k, c m • ((nilpOpMat k (R := R)) ^ m.val) →
          ∀ i : Fin k, i.val = 1 → c i = 0)

/-- **Proposition 6.1(3)** (Full `k = 4` Riemann, Ricci, scalar curvature `S = 0`, and
non-conformally-flat Weyl tensor):
For every smooth `F : ℝ → ℝ` (`ContDiff ℝ ∞ F`) and every `x : Fin 4 → ℝ` with
`Δ = F(ρ) + 3 x₃ ≠ 0` (setting `Ψ = F'(ρ) - 6 x₂`):
1. `R_{1334} = R_{1424} = R_{2324} = 2 / Δ²` and `R_{1434} = R_{2424} = 2 Ψ / Δ³` (0-based indices);
2. `Ric_{24} = Ric_{42} = Ric_{33} = 4 / Δ²`, `Ric_{34} = Ric_{43} = 2 Ψ / Δ³`, all other Ricci
   entries vanish, and scalar curvature `S = 0`;
3. `W_{2424} = 2 W_{1434} = 2 W_{2334} = 2 Ψ / Δ³`, and every other component outside their
   algebraic Weyl symmetry orbits vanishes identically;
4. every nonempty open coordinate neighborhood `U ⊆ {x | Δ(x) ≠ 0}` contains a point with
   `W_{2424}(x) ≠ 0`, so `h₁` is never locally conformally flat. -/
def proposition_6_1_k4_weyl_stmt : Prop :=
  ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F →
    (∀ x : Fin 4 → ℝ, k4Delta F x ≠ 0 →
      k4Riemann F x 0 2 2 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 0 3 1 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 1 2 1 3 = 2 / (k4Delta F x) ^ 2 ∧
      k4Riemann F x 0 3 2 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Riemann F x 1 3 1 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Ricci F x 1 3 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 3 1 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 2 2 = 4 / (k4Delta F x) ^ 2 ∧
      k4Ricci F x 2 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Ricci F x 3 2 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      (∀ b d : Fin 4,
        (b, d) ≠ (1, 3) → (b, d) ≠ (3, 1) → (b, d) ≠ (2, 2) →
        (b, d) ≠ (2, 3) → (b, d) ≠ (3, 2) → k4Ricci F x b d = 0) ∧
      k4Scalar F x = 0 ∧
      k4Weyl F x 1 3 1 3 = 2 * k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 3 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 1 2 2 3 = k4Psi F x / (k4Delta F x) ^ 3 ∧
      k4Weyl F x 0 2 2 3 = 0 ∧
      k4Weyl F x 0 3 1 3 = 0 ∧
      k4Weyl F x 1 2 1 3 = 0 ∧
      (∀ a b c d : Fin 4,
        (a = b ∨ c = d ∨
          ((({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 3}, {1, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({0, 3}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {0, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({1, 2}, {2, 3}) ∧
           (({a, b} : Finset (Fin 4)), ({c, d} : Finset (Fin 4))) ≠ ({2, 3}, {1, 2}))) →
        k4Weyl F x a b c d = 0)) ∧
    (∀ U : Set (Fin 4 → ℝ), IsOpen U → U.Nonempty → (∀ x ∈ U, k4Delta F x ≠ 0) →
      ∃ x ∈ U, k4Weyl F x 1 3 1 3 ≠ 0)

/-! ## Part II: Unconditional Core Engines (Sections 2–5 & Proposition 1.4) -/

/-- **Lemma 2.1** (Weighted density elimination & canonical quadratic normalization):
1. Weighted density elimination: from `-H + (tr H / (n + 1)) I = α I + β A` on `n × n` matrices,
   `H = (-β tr A - (n + 1) α) I - β A`.
2. Canonical quadratic reduction: for every `β ≠ 0` and `α, δ, γ ∈ ℝ`, there exist
   `c₁ ≠ 0`, `c₂ ∈ ℝ`, `λ ≠ 0`, `C' ∈ ℝ`, and `Q : CanonQuad` such that replacing
   `A` by `c₁ A + c₂ I` and `v` by `λ v` transforms `-β t² + (δ - α) t + γ` into `Q(t)`
   and matches the sign `Q.betaSign` in `ℒ_v g`. -/
def lemma_2_1_canonical_reduction_stmt : Prop :=
  (∀ (n : ℕ) (H A : Matrix (Fin n) (Fin n) ℝ) (α β : ℝ),
    -H + (Matrix.trace H / ((n + 1 : ℕ) : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      α • 1 + β • A →
    H = (-β * Matrix.trace A - ((n + 1 : ℕ) : ℝ) * α) • 1 - β • A) ∧
  (∀ (α β γ δ : ℝ), β ≠ 0 →
    ∃ (Q : CanonQuad) (c1 c2 lam : ℝ),
      c1 ≠ 0 ∧ lam ≠ 0 ∧
      (∀ t : ℝ,
        lam * c1 * (-β * t ^ 2 + (δ - α) * t + γ) = Q.evalR (c1 * t + c2)) ∧
      (lam * β / c1 = Q.betaSign))

/-- **Lemma 3.1** (Spectral Riccati ODE lock, Riesz trace-projector identity, and Bézout
vanishing of real generalized eigenvectors):
1. Global bounded Riccati lock: if `Q : CanonQuad` admits a non-constant real solution
   `ρ : ℝ → ℝ` solving `ρ' = Q(ρ)` that is bounded on all of `ℝ`, then `Q = .logistic`
   (`Q(t) = t(1 - t)`), and every solution of `ρ' = ρ(1 - ρ)` bounded on `ℝ` satisfies
   `ρ(t) ∈ [0, 1]` for all `t ∈ ℝ`.
2. For `Q = .plusOne`, every non-real orbit starting at `ρ₀ ∈ ℂ` with `Im ρ₀ > 0` and
   `ρ₀ ≠ I` reaches a point of strictly larger imaginary part `> 1` along the flow
   `ρ(t) = I (1 + r e^{2i(t - t₀)}) / (1 - r e^{2i(t - t₀)})`.
3. Trace-projector derivation identity: for any `P, A, DP : Matrix (Fin n) (Fin n) ℂ` with
   `P * P = P`, `P * A = A * P`, and `DP = P * DP + DP * P`, `tr(DP * A) = 0`.
4. Bézout real-eigenvector vanishing: for any real matrix `A : Matrix (Fin n) (Fin n) ℝ`,
   non-real `λ₀ : ℂ` (`λ₀.im ≠ 0`), `k ≥ 1`, and real vector `u : Fin n → ℝ`,
   `(A.map Complex.ofReal - λ₀ • 1) ^ k *ᵥ (Complex.ofReal ∘ u) = 0 → u = 0`. -/
def lemma_3_1_spectral_riccati_and_bezout_stmt : Prop :=
  (∀ (Q : CanonQuad) (ρ : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt ρ (Q.evalR (ρ t)) t) →
    (∃ t₁ t₂ : ℝ, ρ t₁ ≠ ρ t₂) →
    (∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) →
    Q = .logistic ∧ ∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
  (∀ (ρ : ℝ → ℝ),
    (∀ t : ℝ, HasDerivAt ρ (CanonQuad.logistic.evalR (ρ t)) t) →
    (∃ B : ℝ, ∀ t : ℝ, |ρ t| ≤ B) →
    ∀ t : ℝ, 0 ≤ ρ t ∧ ρ t ≤ 1) ∧
  (∀ (ρ0 : ℂ), 0 < ρ0.im → ρ0 ≠ Complex.I →
    ∃ (ρ : ℝ → ℂ) (t0 : ℝ),
      ρ 0 = ρ0 ∧
      (∀ t : ℝ, HasDerivAt ρ (CanonQuad.plusOne.evalC (ρ t)) t) ∧
      1 < (ρ t0).im) ∧
  (∀ (n : ℕ) (P A DP : Matrix (Fin n) (Fin n) ℂ),
    P * P = P → P * A = A * P → DP = P * DP + DP * P →
    Matrix.trace (DP * A) = 0) ∧
  (∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (u : Fin n → ℝ),
    lam.im ≠ 0 → 1 ≤ k →
    (A.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k *ᵥ
        (fun i => (u i : ℂ)) = 0 →
    u = 0)

/-- **Theorems 4.2 & 4.3** (Exact single-block evaluation of `J₁` / `Ĵ₁` and compact-level-set
maximum-principle contradiction):
1. In the Bolsinov--Matveev single-block normal form of size `k ≥ 2` with block sign `ε ∈ {±1}`
   and `Δ ≠ 0`, for EVERY real polynomial `χ_rem ∈ ℝ[X]` and EVERY tangent vector `w : Fin k → ℝ`
   with `∂_ρ`-component `α = lastCoord k w`, all other components of `w` and all `m ≥ 1` terms
   of `χ_rem` drop out identically:
   `h₁(χ_rem((ρ₀ + c) I + N₁) w, N₁^{k-1} w) = ε · χ_rem(ρ₀ + c) · α² · Δ²`.
2. Realness and nonvanishing of `c₀ = χ_rem(ρ₁' + c)` (including strictly positive contribution
   `|μ₀ - μ|² > 0` from every complex-conjugate eigenvalue pair `(μ, conj μ)`).
3. On any compact space `K`, no continuous `J : K → ℝ` with `J(p₀) > 0` can have at every
   `q ∈ K` with `J(q) > 0` a local perturbation `γ` with `J(γ(t)) = C_q (Δ_q + (k - 1) t)²`
   (`k ≥ 2`, `C_q > 0`, `Δ_q > 0`, `J(q) = C_q Δ_q²`). -/
def theorem_4_2_and_4_3_single_block_max_principle_stmt : Prop :=
  (∀ (k : ℕ), 2 ≤ k → ∀ (ε Δ ρ0 c : ℝ) (x w : Fin k → ℝ) (χrem : Polynomial ℝ),
    dotProduct
      (evalPolyMat χrem ((ρ0 + c) • (1 : Matrix (Fin k) (Fin k) ℝ) + bmNilpCoord k Δ x) *ᵥ w)
      (bmMetric k ε Δ x *ᵥ ((bmNilpCoord k Δ x) ^ (k - 1) *ᵥ w)) =
    ε * χrem.eval (ρ0 + c) * (lastCoord k w) ^ 2 * Δ ^ 2) ∧
  (∀ (χrem : Polynomial ℝ) (μ0 : ℝ),
    (χrem.map (algebraMap ℝ ℂ)).eval (μ0 : ℂ) ≠ 0 → χrem.eval μ0 ≠ 0) ∧
  (∀ (μ0 : ℝ) (μ : ℂ), μ.im ≠ 0 →
    (((μ0 : ℂ) - μ) * ((μ0 : ℂ) - starRingEnd ℂ μ) = ((Complex.normSq ((μ0 : ℂ) - μ) : ℝ) : ℂ)) ∧
    0 < Complex.normSq ((μ0 : ℂ) - μ)) ∧
  (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] (J : K → ℝ) (p0 : K) (k1 : ℕ),
    2 ≤ k1 → Continuous J → 0 < J p0 →
    (∀ q : K, 0 < J q →
      ∃ (Cq Δq ε : ℝ) (γ : ℝ → K),
        0 < Cq ∧ 0 < Δq ∧ 0 < ε ∧ J q = Cq * Δq ^ 2 ∧
        ∀ t ∈ Set.Ico (0 : ℝ) ε, J (γ t) = Cq * (Δq + ((k1 - 1 : ℕ) : ℝ) * t) ^ 2) →
    False)

/-- **Section 5.1** (Levi-Civita ODE integration, constant equality `a₁ = ... = a_r`,
divided-difference exponent bounds `-2 < C < 1 - r`, and `r_max = 2` trapezoid curvature blowup):
1. ODE integration: any smooth nowhere-zero `F : ℝ → ℝ` on `(0, 1)` solving
   `t(1 - t) F'(t) / F(t) = (1 + r + C)(1 - t) + C t` equals `lcProfile a C r` on `(0, 1)`.
2. Constant equality: if `divDiffSum (fun i => lcProfile (a i) C r)` is bounded on `OpenSimplex r`,
   then `a i = a j` for all `i, j`.
3. Divided-difference exponent bounds (both non-integer and integer cases): for `r ≥ 2`, `a ≠ 0`,
   if `uniformDivDiff (lcProfile a C r)` tends to `0` along scaling rays to `0` and to `1`, then
   `-2 < C` and `C < 1 - r`, forcing `r = 2` and `-2 < C < -1`.
4. Exact `r = 2` Gaussian curvature identity, trapezoid-rule remainder
   `rmax2CurvEig F ρ₁ ρ₂ = F'''(ξ) / 24`, and unboundedness of `rmax2CurvEig (lcProfile a C 2)`
   on `0 < ρ₁ < ρ₂ < 1` for every `a ≠ 0` and `-2 < C < -1`. -/
def section_5_1_divided_difference_and_rmax2_blowup_stmt : Prop :=
  (∀ (r : ℕ) (C : ℝ) (F : ℝ → ℝ),
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, F t ≠ 0 ∧
      HasDerivAt F (F t * (((1 + (r : ℝ) + C) / t) + C / (1 - t))) t) →
    ∃ a : ℝ, a ≠ 0 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = lcProfile a C r t) ∧
  (∀ (r : ℕ) (C : ℝ) (a : Fin r → ℝ),
    (∃ B : ℝ, ∀ ρ ∈ OpenSimplex r, |divDiffSum (fun i => lcProfile (a i) C r) ρ| ≤ B) →
    ∀ i j : Fin r, a i = a j) ∧
  (∀ (r : ℕ) (a C : ℝ), 2 ≤ r → a ≠ 0 →
    (∀ c : Fin r → ℝ, (∀ i, 0 < c i) → StrictMono c →
      Filter.Tendsto
        (fun ε : ℝ => uniformDivDiff (lcProfile a C r) (fun i => ε * c i))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
    (∀ c : Fin r → ℝ, (∀ i, 0 < c i) → StrictMono c →
      Filter.Tendsto
        (fun ε : ℝ => uniformDivDiff (lcProfile a C r) (fun i => 1 - ε * c (Fin.rev i)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
    -2 < C ∧ C < 1 - (r : ℝ) ∧ r = 2) ∧
  (∀ (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ), ρ₁ ≠ ρ₂ → F ρ₁ ≠ 0 → F ρ₂ ≠ 0 →
    let E := (ρ₁ - ρ₂) / F ρ₁
    let G := -(ρ₁ - ρ₂) / F ρ₂
    let E₁ := (F ρ₁ - (ρ₁ - ρ₂) * deriv F ρ₁) / (F ρ₁) ^ 2
    let E₂ := -1 / F ρ₁
    let G₁ := -1 / F ρ₂
    let G₂ := (F ρ₂ + (ρ₁ - ρ₂) * deriv F ρ₂) / (F ρ₂) ^ 2
    diagMetricNegGaussCurv E G E₁ E₂ G₁ G₂ = rmax2CurvEig F ρ₁ ρ₂) ∧
  (∀ (F : ℝ → ℝ) (ρ₁ ρ₂ : ℝ), ρ₁ < ρ₂ → (∀ t ∈ Set.Icc ρ₁ ρ₂, ContDiffAt ℝ 3 F t) →
    ∃ ξ ∈ Set.Ioo ρ₁ ρ₂, rmax2CurvEig F ρ₁ ρ₂ = iteratedDeriv 3 F ξ / 24) ∧
  (∀ (a C : ℝ), a ≠ 0 → -2 < C → C < -1 →
    ∀ B : ℝ, ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < 1 ∧
      B < |rmax2CurvEig (lcProfile a C 2) ρ₁ ρ₂|)

/-- **Section 5.2** (`r_max = 1` volume-density `C = -1` lock, canonical Jordan-block
bivector commutator `[e₁ ∧ e₂, N] = -2 ε N^{k-1}`, Möbius flow divergence, and local
Hessian / Gallot--Tanno algebraic closure):
1. Volume-density scalar eigenvalue lock: for `ρ ∈ (0, 1)` and `t ∈ {0, 1}`,
   `-t - (ρ + C) + ρ(1 - ρ)/(t - ρ) = -C - 1`, and `(1/2)(-C - 1) m Vol = 0` with `m ≥ 1, Vol > 0`
   forces `C = -1`.
2. Canonical Jordan-block commutator: for `k ≥ 2`, `ε ∈ {1, -1}`, and `X = e₁ ∧ e₂ ∈ 𝔰𝔬(ε h₁)`,
   `[X, N] = (-2 ε) • N^{k-1} ≠ 0` and `[X, N^m] = 0` for every `m ≥ 2`.
3. Möbius flow `h_t(x)`: solves `∂_t h_t = h_t(1 - h_t)`, preserves `(0, 1)`, and for any
   `B ≠ 0` and `ρ₀ ∈ (0, 1)`, `|f'(0)(h_t(ρ₀))| → ∞` as `t → -∞` and `|f'(1)(h_t(ρ₀))| → ∞`
   as `t → +∞`.
4. Clopen trace denominators (`c = 0` and `c = 1`) and Gallot--Tanno algebraic identity. -/
def section_5_2_volume_lock_and_hermite_mobius_and_gallot_tanno_stmt : Prop :=
  (∀ (C ρ t : ℝ), 0 < ρ → ρ < 1 → (t = 0 ∨ t = 1) →
    -t - (ρ + C) + ρ * (1 - ρ) / (t - ρ) = -C - 1) ∧
  (∀ (m : ℕ) (C Vol : ℝ), 1 ≤ m → 0 < Vol →
    (1 / 2 : ℝ) * (-C - 1) * (m : ℝ) * Vol = 0 → C = -1) ∧
  (∀ (k : ℕ), 2 ≤ k → ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
    let X := wedgeBivector (ε • Matrix.of (h1Mat k)) (basisVec k 0) (basisVec k 1)
    let N := nilpOpReal k
    matComm X N = (-2 * ε) • (N ^ (k - 1)) ∧
    matComm X N ≠ 0 ∧
    (∀ m : ℕ, 2 ≤ m → matComm X (N ^ m) = 0) ∧
    (∀ (c0 : ℝ) (P : Polynomial ℝ) (RX : Matrix (Fin k) (Fin k) ℝ),
      matComm RX (c0 • 1 + N) = matComm X (evalPolyMat P (c0 • 1 + N)) →
      matComm (RX - (P.derivative.eval c0) • X) (c0 • 1 + N) = 0)) ∧
  (∀ (x : ℝ), 0 < x → x < 1 →
    (∀ t : ℝ, 0 < mobiusFlow t x ∧ mobiusFlow t x < 1 ∧
      HasDerivAt (fun s => mobiusFlow s x) (mobiusFlow t x * (1 - mobiusFlow t x)) t) ∧
    (∀ B : ℝ, B ≠ 0 → ∀ M : ℝ,
      (∃ t : ℝ, M < |fDerivAt0 B (mobiusFlow t x)|) ∧
      (∃ t : ℝ, M < |fDerivAt1 B (mobiusFlow t x)|))) ∧
  (∀ (n : ℕ) (B ρ : ℝ), 1 ≤ n →
    ((n : ℝ) * (B * (ρ - 1)) + B * ρ = B * (((n + 1 : ℕ) : ℝ) * ρ - (n : ℝ))) ∧
    ((n : ℝ) * (B * (ρ - 1)) + B * (((n - 1 : ℕ) : ℝ) + ρ) =
      B * (((n + 1 : ℕ) : ℝ) * ρ - 1))) ∧
  (∀ {V : Type} (g : V → V → ℝ) (dμ lamFlat : V → ℝ) (B0 : ℝ),
    (∀ X Y : V, g X Y = g Y X) →
    (∀ X : V, dμ X = 2 * B0 * lamFlat X) →
    ∀ X Y Z : V,
      dμ X * g Y Z + B0 * (g X Y * lamFlat Z + lamFlat Y * g X Z) =
        B0 * (2 * lamFlat X * g Y Z + lamFlat Y * g X Z + lamFlat Z * g X Y))

/-- **Proposition 1.4** (Self-contained `n = 2` Lorentzian sharpness: algebraic, torus,
flow-growth, and rank-1 exactness core):
1. Null-basis commutator: for `b ≠ 0 ∨ c ≠ 0`, `[J₀, S(b, c)] ≠ 0`, so any `κ J₀` commuting
   with `S(b, c)` satisfies `κ = 0` (`R ≡ 0`).
2. Three-case trichotomy on `det(S) = -b c`:
   - `b c > 0`: real opposite eigenvalues `±√(bc)` and positive-definite flipped metric;
   - `b c < 0`: `h(e_+, e_+) = c` and `h(e_-, e_-) = b` have strictly opposite signs, giving
     a positive-definite metric `g_R` on `L_+ ⊕ L_-`;
   - `b c = 0` (`b ≠ 0 ∨ c ≠ 0`): `S² = 0` (nilpotent).
3. Flat-torus periodicity: if `v(x) = B x + c₀` is periodic under a spanning pair
   `{γ₁, γ₂} ⊂ ℝ²` (`det [γ₁, γ₂] ≠ 0`), then `B = 0`.
4. Linear-growth contradiction: if `f : ℝ → ℝ` is bounded and `f(t) = f(0) + t σ c₀²`
   for all `t ∈ ℝ` with `σ ∈ {1, -1}`, then `c₀ = 0`.
5. Symmetric rank-1 vanishing: if `γ(u) α(v) + α(u) γ(v) = 0` for all `u, v` and `α(w) = 1`,
   then `γ = 0`. -/
def proposition_1_4_lorentzian_surface_core_stmt : Prop :=
  (∀ b c : ℝ, (b ≠ 0 ∨ c ≠ 0) →
    matComm J0_2 (S2 b c) ≠ 0 ∧
    (∀ κ : ℝ, matComm (κ • J0_2) (S2 b c) = 0 → κ = 0)) ∧
  (∀ b c : ℝ, 0 < b * c →
    ∃ lam : ℝ, 0 < lam ∧ lam ^ 2 = b * c ∧
      (S2 b c *ᵥ ![lam, c] = lam • ![lam, c]) ∧
      (S2 b c *ᵥ ![-lam, c] = (-lam) • ![-lam, c]) ∧
      (dotProduct ![lam, c] (gNull2 *ᵥ ![-lam, c]) = 0) ∧
      ((dotProduct ![lam, c] (gNull2 *ᵥ ![lam, c])) *
        (dotProduct ![-lam, c] (gNull2 *ᵥ ![-lam, c])) < 0)) ∧
  (∀ b c : ℝ, b * c < 0 → (0 < c ∧ b < 0) ∨ (c < 0 ∧ 0 < b)) ∧
  (∀ b c : ℝ, b * c = 0 → (S2 b c) ^ 2 = 0) ∧
  (∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (c0 γ1 γ2 : Fin 2 → ℝ),
    γ1 0 * γ2 1 - γ1 1 * γ2 0 ≠ 0 →
    (∀ x : Fin 2 → ℝ, B *ᵥ (x + γ1) + c0 = B *ᵥ x + c0) →
    (∀ x : Fin 2 → ℝ, B *ᵥ (x + γ2) + c0 = B *ᵥ x + c0) →
    B = 0) ∧
  (∀ (f : ℝ → ℝ) (σ c0 : ℝ), (σ = 1 ∨ σ = -1) →
    (∃ M : ℝ, ∀ t : ℝ, |f t| ≤ M) →
    (∀ t : ℝ, f t = f 0 + t * σ * c0 ^ 2) →
    c0 = 0) ∧
  (∀ {V : Type} (α γ : V → ℝ) (w : V),
    α w = 1 → (∀ u v : V, γ u * α v + α u * γ v = 0) → ∀ u : V, γ u = 0) ∧
  (∀ {V : Type} (T : V → V → V → ℝ),
    (∀ X Y Z : V, T X Y Z = T X Z Y) →
    (∀ X Y Z : V, T X Y Z + T Y X Z - T Z X Y = 0) →
    ∀ X Y Z : V, T X Y Z = 0)

/-! ## Part III: Global Closed-Manifold Closure (Theorem 1.1 & Corollary 1.3) -/

/-- **Theorem 1.1** (Affine projective Lichnerowicz--Obata conjecture in every indefinite
signature):
Given the cited theorems and the case `D(g) = 1` (`ExternalLiterature M`) for this `M` and the smooth-manifold
`D(g) = 2` bridge `SmoothD2Bridge` for any non-affine projective field when `n ≥ 3, D(g) = 2`,
every projective vector field on a closed connected indefinite manifold `(M^n, g)` (`n ≥ 2`)
is affine. -/
def theorem_1_1_main_stmt : Prop :=
  ∀ (M : ClosedConnectedManifold), ExternalLiterature M →
    M.IsIndefinite →
    (∀ v, M.IsProjective v → ¬ M.IsAffine v → 3 ≤ M.dim → M.degMobility = 2 →
      SmoothD2Bridge M v) →
    ∀ v, M.IsProjective v → M.IsAffine v

/-- **Corollary 1.3** (Identity components, general closed manifolds, and cocompact covers):
1. `Proj₀(M, g) = Aff₀(M, g)` for every closed connected indefinite manifold `M`;
2. on any closed manifold decomposed into connected components, every projective vector field
   restricts to an affine field on every indefinite component and on every non-round-sphere
   definite component;
3. on any cocompact isometric cover `M̃ → M = Γ \ M̃`, every `Γ`-invariant projective vector
   field is affine. -/
def corollary_1_3_groups_stmt : Prop :=
  (∀ (M : ClosedConnectedManifold), ExternalLiterature M → ∀ (C : Corollary13Context M),
    M.IsIndefinite →
    (∀ v, M.IsProjective v → ¬ M.IsAffine v → 3 ≤ M.dim → M.degMobility = 2 →
      SmoothD2Bridge M v) →
    C.Proj0EqAff0 ∧
    (∀ v, C.IsCoverInvProj v → C.IsCoverAffine v)) ∧
  (∀ (M : ClosedConnectedManifold), ExternalLiterature M →
    2 ≤ M.dim →
    (M.IsIndefinite ∨ ((M.p = 0 ∨ M.q = 0) ∧ M.IsNotRoundSphereQuotient)) →
    (∀ v, M.IsProjective v → ¬ M.IsAffine v → M.IsIndefinite → 3 ≤ M.dim → M.degMobility = 2 →
      SmoothD2Bridge M v) →
    ∀ v, M.IsProjective v → M.IsAffine v)

end ProjectiveLO.Paper
