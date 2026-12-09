import Mathlib

/-!
# Minimum Hessian extension

Source: https://mathoverflow.net/questions/484449

Given a real function `f` on a hypersurface `M` of `ℝ^n`, what is the infimum of `∫_M ‖H(g)‖_F²`
over extensions `g` of `f` to `ℝ^n`, where `H(g)` denotes the `n`-dimensional Hessian of `g` and
the norm is the Frobenius norm?

For any smooth hypersurface `M ⊆ ℝ^n` admitting a signed-distance tubular neighborhood `(U, ρ, δ)`
with unit normal `ν = ∇ρ`, shape operator `S`, second fundamental form `II`, and any smooth
function `f` on `M`:
1. Every `C^2` extension `g` of `f` satisfies the pointwise orthogonal decomposition
   `‖H(g)‖_F² = ‖Hess_M f - (∂_ν g) II‖_F² + 2 ‖∇^M (∂_ν g) + S(∇^M f)‖² + (∂_ν² g)²`.
2. For every Borel measure `μ`, the infimum of `∫_M ‖H(g)‖_F² dμ` over all smooth extensions `g`
   of `f` equals the intrinsic variational infimum over smooth normal derivatives `u : M → ℝ` of
   `∫_M (‖Hess_M f - u II‖_F² + 2 ‖∇^M u + S(∇^M f)‖²) dμ` (and the `C^1` intrinsic infimum bounds
   all `C^2` extensions from below).
3. A smooth `u*` with finite energy attains the infimum if and only if it satisfies the weak
   Euler-Lagrange PDE `-2 Δ_M u* + ‖II‖_F² u* = 2 div_M(S(∇^M f)) + ⟨Hess_M f, II⟩_F`, and the
   minimum value then equals `∫_M (‖Hess_M f‖_F² + 2‖S(∇^M f)‖² - u* ⟨Hess_M f, II⟩_F
   + 2⟨S(∇^M f), ∇^M u*⟩) dμ`.
-/

open scoped ENNReal BigOperators InnerProductSpace
open MeasureTheory

namespace OMA.S_mo_484449

/-- Ambient Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Standard orthonormal basis vector `e_i` of `ℝ^n`. -/
noncomputable def stdBasis (n : ℕ) (i : Fin n) : E n :=
  EuclideanSpace.single i (1 : ℝ)

/-- Squared Frobenius norm of the ambient `n`-dimensional Hessian of `g : ℝ^n → ℝ` at `x`. -/
noncomputable def hessFrobSq {n : ℕ} (g : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (fderiv ℝ (fderiv ℝ g) x (stdBasis n i) (stdBasis n j)) ^ 2

/-- A smooth hypersurface `M ⊆ ℝ^n` equipped with a uniform signed-distance tubular
neighborhood `(U, ρ, δ)`. Every compact smooth embedded orientable hypersurface in `ℝ^n`
(as well as hyperplanes, spheres, and cylinders) admits such a tubular neighborhood. -/
structure TubularHypersurface (n : ℕ) where
  /-- The hypersurface subset `M ⊆ ℝ^n`. -/
  M : Set (E n)
  /-- Positive tubular radius `δ > 0`. -/
  δ : ℝ
  hδ : 0 < δ
  /-- Open tubular neighborhood `U` containing `M`. -/
  U : Set (E n)
  hU_open : IsOpen U
  hM_sub_U : M ⊆ U
  /-- Smooth signed distance function `ρ` on `U`. -/
  ρ : E n → ℝ
  hρ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ U
  /-- `M` is the zero level set of `ρ` in `U`. -/
  hM_eq : M = {x ∈ U | ρ x = 0}
  /-- Eikonal equation `‖∇ρ(x)‖ = 1` on `U`. -/
  hρ_eikonal : ∀ x ∈ U, ‖gradient ρ x‖ = 1
  /-- Nearest-point projection `π(x) = x - ρ(x) • ∇ρ(x)` lands in `M` on `U`. -/
  hπ_mem : ∀ x ∈ U, x - ρ x • gradient ρ x ∈ M
  /-- The closed half-tube `{x ∈ U | |ρ(x)| ≤ δ/2}` stays inside `U`. -/
  hTube_closed : closure {x ∈ U | |ρ x| ≤ δ / 2} ⊆ U

/-- Unit normal vector field `ν = ∇ρ` on the tubular neighborhood. -/
noncomputable def normalVec {n : ℕ} (M : TubularHypersurface n) (x : E n) : E n :=
  gradient M.ρ x

/-- Nearest-point projection `π(x) = x - ρ(x) • ν(x)` onto `M`. -/
noncomputable def proj {n : ℕ} (M : TubularHypersurface n) (x : E n) : E n :=
  x - M.ρ x • normalVec M x

/-- Orthogonal projection `P_T(v) = v - ⟨ν(p), v⟩ ν(p)` onto the tangent space `T_p M`. -/
noncomputable def tanProj {n : ℕ} (M : TubularHypersurface n) (p v : E n) : E n :=
  v - inner ℝ (normalVec M p) v • normalVec M p

/-- Shape operator (Weingarten map) `S_p(v) = -Dν_p(P_T v)`. -/
noncomputable def shapeOp {n : ℕ} (M : TubularHypersurface n) (p v : E n) : E n :=
  -fderiv ℝ (normalVec M) p (tanProj M p v)

/-- Second fundamental form `II_p(v, w) = -D²ρ_p(v, w)` (vanishing on the normal direction). -/
noncomputable def secondFF {n : ℕ} (M : TubularHypersurface n) (p v w : E n) : ℝ :=
  -fderiv ℝ (fderiv ℝ M.ρ) p v w

/-- Intrinsic gradient `∇^M f(p) = ∇(f ∘ π)(p)` of a function on `M`. -/
noncomputable def gradM {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ) (p : E n) : E n :=
  gradient (f ∘ proj M) p

/-- Intrinsic Hessian `Hess_M f(p)(v, w) = D²(f ∘ π)_p(P_T v, P_T w)` of a function on `M`. -/
noncomputable def hessM {n : ℕ} (M : TubularHypersurface n) (f : E n → ℝ)
    (p v w : E n) : ℝ :=
  fderiv ℝ (fderiv ℝ (f ∘ proj M)) p (tanProj M p v) (tanProj M p w)

/-- First normal derivative `∂_ν g(p) = Dg_p(ν(p))` of an extension `g`. -/
noncomputable def normalDeriv {n : ℕ} (M : TubularHypersurface n) (g : E n → ℝ) (p : E n) : ℝ :=
  fderiv ℝ g p (normalVec M p)

/-- Second normal derivative `∂_ν² g(p) = D²g_p(ν(p), ν(p))` of an extension `g`. -/
noncomputable def normalSecondDeriv {n : ℕ} (M : TubularHypersurface n) (g : E n → ℝ)
    (p : E n) : ℝ :=
  fderiv ℝ (fderiv ℝ g) p (normalVec M p) (normalVec M p)

/-- Intrinsic tangential-plus-mixed Hessian energy density as a function of the normal derivative
`u : M → ℝ`: `‖Hess_M f - u • II‖_F² + 2 ‖∇^M u + S(∇^M f)‖²`. -/
noncomputable def tangentialEnergyDensity {n : ℕ} (M : TubularHypersurface n)
    (f u : E n → ℝ) (p : E n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
      (hessM M f p (stdBasis n i) (stdBasis n j) -
        u p * secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) +
    2 * ‖gradM M u p + shapeOp M p (gradM M f p)‖ ^ 2

/-- Homogeneous quadratic energy density `‖II‖_F² v² + 2 ‖∇^M v‖²`. -/
noncomputable def homogeneousEnergyDensity {n : ℕ} (M : TubularHypersurface n)
    (v : E n → ℝ) (p : E n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, (secondFF M p (stdBasis n i) (stdBasis n j)) ^ 2) * (v p) ^ 2 +
    2 * ‖gradM M v p‖ ^ 2

/-- Weak Euler-Lagrange integrand for the normal derivative `u*` tested against `v`. -/
noncomputable def eulerLagrangeIntegrand {n : ℕ} (M : TubularHypersurface n)
    (f uStar v : E n → ℝ) (p : E n) : ℝ :=
  2 * inner ℝ (gradM M uStar p + shapeOp M p (gradM M f p)) (gradM M v p) -
    (∑ i : Fin n, ∑ j : Fin n,
      (hessM M f p (stdBasis n i) (stdBasis n j) -
        uStar p * secondFF M p (stdBasis n i) (stdBasis n j)) *
        secondFF M p (stdBasis n i) (stdBasis n j)) * v p

/-- Closed-form minimum energy density evaluated at a solution `u*` of the Euler-Lagrange PDE
`-2 Δ_M u* + ‖II‖_F² u* = 2 div_M(S(∇^M f)) + ⟨Hess_M f, II⟩_F`. -/
noncomputable def minimumEnergyDensity {n : ℕ} (M : TubularHypersurface n)
    (f uStar : E n → ℝ) (p : E n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, (hessM M f p (stdBasis n i) (stdBasis n j)) ^ 2) +
    2 * ‖shapeOp M p (gradM M f p)‖ ^ 2 -
    uStar p * (∑ i : Fin n, ∑ j : Fin n,
      hessM M f p (stdBasis n i) (stdBasis n j) *
        secondFF M p (stdBasis n i) (stdBasis n j)) +
    2 * inner ℝ (shapeOp M p (gradM M f p)) (gradM M uStar p)

/-- Infimum of `∫_M ‖H(g)‖_F² dμ` over all smooth extensions `g ∈ C^∞(ℝ^n)` of `f`. -/
noncomputable def infHessEnergy {n : ℕ} (M : TubularHypersurface n)
    (f : E n → ℝ) (μ : Measure (E n)) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ p ∈ M.M, g p = f p) ∧
    v = ∫⁻ p in M.M, ENNReal.ofReal (hessFrobSq g p) ∂μ}

/-- Infimum of the intrinsic tangential-plus-mixed energy over all smooth normal derivatives
`u ∈ C^∞(M)`. -/
noncomputable def infIntrinsicEnergy {n : ℕ} (M : TubularHypersurface n)
    (f : E n → ℝ) (μ : Measure (E n)) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ u : E n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ proj M) M.U ∧
    v = ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f u p) ∂μ}

/-- Complete characterization of the minimum Hessian extension infimum on any smooth
hypersurface `M ⊆ ℝ^n` with tubular neighborhood:
(1) Pointwise orthogonal decomposition of `‖H(g)‖_F²` for every `C^2` extension `g` of `f`.
(2) Exact equality of the infimum over `C^∞` extensions `g` with the intrinsic variational
    infimum over normal derivatives `u ∈ C^∞(M)` (plus the sharp `C^1` lower bound for `C^2`
    extensions).
(3) Exact Euler-Lagrange variational characterization of minimizers `u* ∈ C^∞(M)` and the
    resulting closed-form formula for the minimum value. -/
theorem main :
  ∀ (n : ℕ) (M : TubularHypersurface n) (f : E n → ℝ),
    ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ proj M) M.U →
    (∀ (g : E n → ℝ), ContDiff ℝ 2 g → (∀ p ∈ M.M, g p = f p) →
      ∀ p ∈ M.M, hessFrobSq g p =
        tangentialEnergyDensity M f (normalDeriv M g) p + (normalSecondDeriv M g p) ^ 2) ∧
    (∀ (μ : Measure (E n)),
      infHessEnergy M f μ = infIntrinsicEnergy M f μ ∧
      sInf {v : ℝ≥0∞ | ∃ u : E n → ℝ, ContDiffOn ℝ 1 (u ∘ proj M) M.U ∧
          v = ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f u p) ∂μ} ≤
        sInf {v : ℝ≥0∞ | ∃ g : E n → ℝ, ContDiff ℝ 2 g ∧ (∀ p ∈ M.M, g p = f p) ∧
          v = ∫⁻ p in M.M, ENNReal.ofReal (hessFrobSq g p) ∂μ}) ∧
    (∀ (μ : Measure (E n)) (uStar : E n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (uStar ∘ proj M) M.U →
      IntegrableOn (tangentialEnergyDensity M f uStar) M.M μ →
      ((infHessEnergy M f μ =
          ∫⁻ p in M.M, ENNReal.ofReal (tangentialEnergyDensity M f uStar p) ∂μ) ↔
        (∀ v : E n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ proj M) M.U →
          IntegrableOn (homogeneousEnergyDensity M v) M.M μ →
          ∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ = 0)) ∧
      (IntegrableOn (homogeneousEnergyDensity M uStar) M.M μ →
        (∀ v : E n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ proj M) M.U →
          IntegrableOn (homogeneousEnergyDensity M v) M.M μ →
          ∫ p in M.M, eulerLagrangeIntegrand M f uStar v p ∂μ = 0) →
        infHessEnergy M f μ =
          ENNReal.ofReal (∫ p in M.M, minimumEnergyDensity M f uStar p ∂μ))) := by
  sorry

end OMA.S_mo_484449
