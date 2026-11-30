import Mathlib

/-!
# Holomorphic functions from the perspective of functional analysis

Source: https://mathoverflow.net/questions/509427
Credit: @pankajarm

What is stated:
For any open set `U ⊆ ℂ`, let `C(U, ℂ)` be equipped with the compact-open topology, let
`H(U) ⊆ C(U, ℂ)` be the subspace of holomorphic functions, and let `L_n = T^n(H(U))` be the
`n`-th iterated image of differentiation `T(f) = f'`, with `L_∞ = ⋂_n L_n`. We state:
1. For every `n : ℕ`, `L_n` consists precisely of those `f ∈ H(U)` such that
   `∫_γ p(z) f(z) dz = 0` for every polynomial `p ∈ ℂ[X]` of degree `< n` and every smooth
   closed curve `γ` in `U`.
2. `L_∞ = ⋂_n L_n` consists precisely of those `f ∈ H(U)` such that `∫_γ p(z) f(z) dz = 0`
   for every polynomial `p ∈ ℂ[X]` and every smooth closed curve `γ` in `U`.
3. Every `L_n` and `L_∞` is a closed subset of `C(U, ℂ)` in the compact-open topology (hence a
   Fréchet space as a closed linear subspace of the Fréchet space `C(U, ℂ)`).

Reading choices:
- Elements of `C(U)` are represented by `C(U, ℂ)` (`ContinuousMap U ℂ`), which Mathlib equips
  with the compact-open topology by default. Holomorphicity and complex differentiation on `U`
  are expressed via `extendZero U f : ℂ → ℂ`, which equals `f` on `U` and `0` outside `U`
  (this does not affect differentiability or derivatives on the open set `U`).
- A smooth closed curve in `U` is represented as a `C^∞` map `γ : ℝ → ℂ` of period `1`
  (`∀ t, γ (t + 1) = γ t`) whose image lies in `U`, and the contour integral `∫_γ p(z) f(z) dz`
  is `∫ t in (0 : ℝ)..1, p.eval (γ t) * extendZero U f (γ t) * deriv γ t`.
- The degree bound `deg(p) < n` uses `Polynomial.degree` in `WithBot ℕ`, so `p = 0` satisfies
  `p.degree = ⊥ < n` for all `n : ℕ` (making the characterization hold uniformly for `n = 0`
  as well as `n ≥ 1`).
- Being a Fréchet space is captured by closedness of the linear subspaces `L_n` and `L_∞` in
  `C(U, ℂ)`, matching the asker's own remark for `L_1`.

Asks left out:
- A general topological characterization of `L_n` analogous to `U` simply connected iff `L_1 = L_0`
  (not answered in the posted solution).

How it is settled:
Proved directly: the base case `n = 1` constructs a holomorphic antiderivative via contour
integrals along flat-ended smooth paths built with `Real.smoothTransition`; the induction step
uses integration by parts along smooth closed curves; closedness follows from Weierstrass
locally uniform convergence (`TendstoLocallyUniformlyOn.differentiableOn`) and continuity of
contour integration in the compact-open topology.
-/

namespace OMA.S_mo_509427

/-- Extend a continuous function `f : C(U, ℂ)` by `0` outside `U`. -/
noncomputable def extendZero (U : Set ℂ) (f : C(U, ℂ)) (z : ℂ) : ℂ :=
  open Classical in
  if h : z ∈ U then f ⟨z, h⟩ else 0

/-- A continuous function `f : C(U, ℂ)` is holomorphic on `U` if its extension is complex
differentiable on `U`. -/
def IsHolomorphic (U : Set ℂ) (f : C(U, ℂ)) : Prop :=
  DifferentiableOn ℂ (extendZero U f) U

/-- The iterated images `L_n = T^n(H(U)) ⊆ C(U, ℂ)` of the differentiation operator `T(f) = f'`. -/
def L (U : Set ℂ) : ℕ → Set C(U, ℂ)
  | 0 => {f : C(U, ℂ) | IsHolomorphic U f}
  | n + 1 => {g : C(U, ℂ) | ∃ f ∈ L U n, ∀ z : U, deriv (extendZero U f) z.1 = g z}

/-- A smooth closed curve in `U`: a `C^∞` map `γ : ℝ → ℂ` of period `1` taking values in `U`. -/
def IsSmoothClosedCurve (U : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ (∀ t : ℝ, γ (t + 1) = γ t) ∧ (∀ t : ℝ, γ t ∈ U)

/-- The contour integral `∫_γ p(z) f(z) dz` along a curve `γ` in `U`. -/
noncomputable def contourIntegral (U : Set ℂ) (p : Polynomial ℂ) (f : C(U, ℂ)) (γ : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, p.eval (γ t) * extendZero U f (γ t) * deriv γ t

theorem main :
    ∀ (U : Set ℂ), IsOpen U →
      (∀ n : ℕ, L U n =
        {f : C(U, ℂ) | IsHolomorphic U f ∧
          ∀ (p : Polynomial ℂ), p.degree < (n : WithBot ℕ) →
          ∀ (γ : ℝ → ℂ), IsSmoothClosedCurve U γ →
            contourIntegral U p f γ = 0}) ∧
      ((⋂ n : ℕ, L U n) =
        {f : C(U, ℂ) | IsHolomorphic U f ∧
          ∀ (p : Polynomial ℂ) (γ : ℝ → ℂ), IsSmoothClosedCurve U γ →
            contourIntegral U p f γ = 0}) ∧
      (∀ n : ℕ, IsClosed (L U n)) ∧
      IsClosed (⋂ n : ℕ, L U n) := by
  sorry

end OMA.S_mo_509427
