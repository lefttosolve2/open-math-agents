import OMAStatements.S_mo_334521
open OMA.S_mo_334521
namespace OMAAux_S_mo_334521

theorem main_aux : ∀ (f : ℝ → ℂ) (l : ℝ),
  (∫ x : ℝ, ‖osc f l x‖) = ∫ x : ℝ, ‖osc f 0 x‖  := by
  intro f l
  have h : ∀ x, osc f l x = osc f 0 (x + l) := by
    intro x
    unfold osc
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    have e : y * x + l * y = y * (x + l) + 0 * y := by ring
    simp only [e]
  simp only [h]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖osc f 0 x‖) l
end OMAAux_S_mo_334521

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by exact @OMAAux_S_mo_334521.main_aux
