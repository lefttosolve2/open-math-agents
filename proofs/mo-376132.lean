import OMAStatements.S_mo_376132
open OMA.S_mo_376132
namespace OMAAux_S_mo_376132

theorem main_aux : ∃ u up un : ℝ → ℝ,
    ContDiff ℝ ⊤ u ∧ HasCompactSupport u ∧
    (∀ x, 0 ≤ up x ∧ 0 ≤ un x ∧ u x = up x + un x) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, -deriv (deriv u) x = (up x)^3) ∧
    (∀ x ∈ Set.Ioo (-2 : ℝ) 2 \ Set.Icc (-1 : ℝ) 1,
      -deriv (deriv u) x = (un x)^3) ∧
    Set.Ioo (-1 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 ∧
    Set.Ioo (-1 : ℝ) 1 ≠ {x | u x > 0}  := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x _; simp
  · intro x _; simp
  · exact Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  · intro h
    have : (0:ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [h] at this
    exact lt_irrefl (0:ℝ) this
end OMAAux_S_mo_376132

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by exact @OMAAux_S_mo_376132.main_aux
