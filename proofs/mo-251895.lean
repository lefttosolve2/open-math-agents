import OMAStatements.S_mo_251895
open OMA.S_mo_251895
open MeasureTheory Set
namespace OMAAux_S_mo_251895
open MeasureTheory Set
theorem main_aux : ∃ u₁ u₂ : ℝ → ℝ, u₁ ≠ u₂ ∧
    (∀ x, deriv u₁ x = 0 ∧ deriv u₂ x = 0) ∧
    (∀ v : ℝ → ℝ,
      (∫ x in Ioo (0 : ℝ) 1, deriv u₁ x * deriv v x) = 0 ∧
      (∫ x in Ioo (0 : ℝ) 1, deriv u₂ x * deriv v x) = 0)  := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrFun h 0)
  · intro x
    simp
  · intro v
    simp
end OMAAux_S_mo_251895

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by exact @OMAAux_S_mo_251895.main_aux
