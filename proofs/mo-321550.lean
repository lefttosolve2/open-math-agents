import OMAStatements.S_mo_321550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf hb z w
  obtain ⟨C, hC⟩ := hb
  apply hf.apply_eq_apply_of_bounded
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨C, by rintro _ ⟨x, rfl⟩; simpa using hC x⟩
