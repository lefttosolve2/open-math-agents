import Mathlib

namespace OMA.S_mo_111229

open MeasureTheory

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (E : Set (Fin n → ℝ)), IsOpen E → Bornology.IsBounded E →
      volume (frontier E) = 0 →
    ∀ (f : ℕ → (Fin n → ℝ) → ℝ),
      (∀ k, ContDiff ℝ 1 (f k)) →
      Filter.Tendsto (fun k => ∫ x in E, (f k x) ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k => ∫ x in E, ‖fderiv ℝ (f k) x‖ ^ 2) Filter.atTop (nhds 0) →
      (∀ᵐ x ∂(volume.restrict E), Filter.Tendsto (fun k => f k x) Filter.atTop (nhds 0)) →
    ∃ A : ℝ → Set (Fin n → ℝ),
      (∀ ε > 0, IsClosed (A ε) ∧ A ε ⊆ E ∧ volume (E \ A ε) ≤ ENNReal.ofReal ε) ∧
      (∀ ε > 0, TendstoUniformlyOn f (fun _ => (0 : ℝ)) Filter.atTop (A ε)) ∧
      Filter.Tendsto (fun ε => volume (frontier (E \ A ε)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ENNReal)) := by
  sorry

end OMA.S_mo_111229
