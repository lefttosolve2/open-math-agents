import Mathlib

/-! # Question about the Nemytsky operator on Lᵖ space
https://mathoverflow.net/questions/475033 -/
namespace OMA.S_mo_475033
open MeasureTheory
open scoped ENNReal

theorem main :
    ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))),
    IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (p : ℝ≥0∞), 1 < p → p < ⊤ → ∀ (f : Ω → ℝ → ℝ),
    let μ : Measure Ω := Measure.comap Subtype.val volume
    (∀ᵐ x ∂μ, Continuous (f x)) →
    (∀ t, Measurable (fun x => f x t)) →
    (∀ w : Ω → ℝ, MemLp w p μ → Integrable (fun x => f x (w x)) μ) →
    ∀ u v : Ω → ℝ, MemLp u p μ → MemLp v p μ →
      Integrable (fun x => ⨆ t : Set.Icc (0 : ℝ) 1, |f x (u x + (t : ℝ) * v x)|) μ := by
  sorry

end OMA.S_mo_475033
