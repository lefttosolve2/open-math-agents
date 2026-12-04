import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Level sets of linear combinations of Gaussians

Source: https://mathoverflow.net/questions/145533
Credit: @gawydion

For integers `d > 1` and `n ≥ 1`, fix `n` points `x₁, ..., xₙ ∈ ℝᵈ` and `σ > 0`, and consider
the space of linear combinations `f(x) = ∑ i, aᵢ * exp(-‖x - xᵢ‖² / σ²)`. Let
`S_f = {x ∈ ℝᵈ | f(x) ≥ 1}`. The question asks whether for `d > 1`, whenever `S_f` has
nonempty interior and `S_f = S_{f'}`, one must have `f = f'`.
-/

namespace OMA.S_mo_145533

/-- Linear combination of isotropic Gaussians with centers `centers`, width `σ`, and weights `a`. -/
noncomputable def gaussianCombo {d n : ℕ}
    (centers : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (a : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, a i * Real.exp (-(‖x - centers i‖ ^ 2 / σ ^ 2))

theorem main :
    ∀ (d n : ℕ), 1 < d → 1 ≤ n →
      ∀ (centers : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ), 0 < σ →
        ∀ (a b : Fin n → ℝ),
          let f := gaussianCombo centers σ a
          let f' := gaussianCombo centers σ b
          (interior {x : EuclideanSpace ℝ (Fin d) | 1 ≤ f x}).Nonempty →
          {x : EuclideanSpace ℝ (Fin d) | 1 ≤ f x} = {x : EuclideanSpace ℝ (Fin d) | 1 ≤ f' x} →
          f = f' := by
  sorry

end OMA.S_mo_145533
