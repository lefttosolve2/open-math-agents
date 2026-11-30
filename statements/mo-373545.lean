import Mathlib

/-!
# Strong maximum principle for a PDE with L^1 coefficient

Source: https://mathoverflow.net/questions/373545
-- Credit: @max-otc

Let `U ⊂ ℝⁿ` be a bounded open set with smooth boundary, `n ≥ 3`, `N = 2n/(n-2)`,
`R ∈ L¹(U)`, `R ≥ -1`. Let
`I(φ) = ∫_U [ (|dφ|² + R φ²)/2 + |φ|^N / N ]` on the class `C` of `φ ∈ W^{1,2}(U)` with
`-2 ≤ φ ≤ 2` a.e. and boundary value `1` (i.e. `φ - 1 ∈ W^{1,2}_0(U)`).
Let `φ₀` be a minimizer of `I` over `C` with `0 ≤ φ₀ ≤ 1`.
The question asks whether `φ₀` is bounded from below by a positive constant
(the answer shows this fails for `R` merely in `L¹`).

Conventions: `W^{1,2}(U)` is encoded by `φ ∈ L²(U)` together with a weak gradient
`g : Fin n → E → ℝ` with each `g i ∈ L²(U)`, tested against `C_c^∞(U)` functions.
`W^{1,2}_0(U)` is the `W^{1,2}`-closure of `C_c^∞(U)`. Smooth boundary: near each boundary
point, `U` is the sublevel set `{ρ < 0}` of a smooth function `ρ` with nonvanishing derivative.
"Bounded below by a positive constant" means `∃ c > 0, φ₀ ≥ c` a.e. on `U`.
-/

open MeasureTheory

namespace OMA.S_mo_373545

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `U` has smooth boundary. -/
def SmoothBoundary (n : ℕ) (U : Set (E n)) : Prop :=
  ∀ x ∈ frontier U, ∃ W : Set (E n), IsOpen W ∧ x ∈ W ∧
    ∃ ρ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ y ∈ W, fderiv ℝ ρ y ≠ 0) ∧
      U ∩ W = {y | y ∈ W ∧ ρ y < 0}

/-- `φ ∈ W^{1,2}(U)` with weak gradient components `g i`. -/
def IsWeakGrad (n : ℕ) (U : Set (E n)) (φ : E n → ℝ) (g : Fin n → E n → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict U) ∧ (∀ i, MemLp (g i) 2 (volume.restrict U)) ∧
  ∀ ψ : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ i, ∫ x in U, φ x * fderiv ℝ ψ x (EuclideanSpace.single i 1)
      = -∫ x in U, g i x * ψ x

/-- `φ - 1 ∈ W^{1,2}_0(U)`, i.e. `φ = 1` on `∂U` in the trace sense. -/
def BoundaryOne (n : ℕ) (U : Set (E n)) (φ : E n → ℝ) (g : Fin n → E n → ℝ) : Prop :=
  ∃ ψ : ℕ → E n → ℝ,
    (∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) ∧ HasCompactSupport (ψ k) ∧ tsupport (ψ k) ⊆ U) ∧
    Filter.Tendsto (fun k => ∫ x in U, (ψ k x - (φ x - 1)) ^ 2) Filter.atTop (nhds 0) ∧
    ∀ i, Filter.Tendsto
      (fun k => ∫ x in U,
        (fderiv ℝ (ψ k) x (EuclideanSpace.single i 1) - g i x) ^ 2)
      Filter.atTop (nhds 0)

/-- The exponent `N = 2n/(n-2)`. -/
noncomputable def expN (n : ℕ) : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 2)

/-- The functional `I(φ)`, with `|dφ|²` computed from the weak gradient `g`. -/
noncomputable def I (n : ℕ) (U : Set (E n)) (R : E n → ℝ) (φ : E n → ℝ)
    (g : Fin n → E n → ℝ) : ℝ :=
  ∫ x in U, ((1 / 2) * ((∑ i, g i x ^ 2) + R x * φ x ^ 2)
    + (1 / expN n) * |φ x| ^ expN n)

/-- Membership in the class `C` (with boundary value `1`). -/
def InClass (n : ℕ) (U : Set (E n)) (φ : E n → ℝ) (g : Fin n → E n → ℝ) : Prop :=
  IsWeakGrad n U φ g ∧ BoundaryOne n U φ g ∧ ∀ᵐ x ∂(volume.restrict U), |φ x| ≤ 2

/-- A minimizer `φ₀` of `I` over `C` with `0 ≤ φ₀ ≤ 1` is bounded below by a positive constant. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (U : Set (E n)), IsOpen U → Bornology.IsBounded U →
      SmoothBoundary n U → ∀ (R : E n → ℝ), Integrable R (volume.restrict U) →
      (∀ x, -1 ≤ R x) →
      ∀ (φ : E n → ℝ) (g : Fin n → E n → ℝ), InClass n U φ g →
        (∀ φ' g', InClass n U φ' g' → I n U R φ g ≤ I n U R φ' g') →
        (∀ᵐ x ∂(volume.restrict U), 0 ≤ φ x ∧ φ x ≤ 1) →
        ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(volume.restrict U), c ≤ φ x := by
  sorry

end OMA.S_mo_373545
