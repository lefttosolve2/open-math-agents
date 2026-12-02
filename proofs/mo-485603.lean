import OMAStatements.S_mo_485603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485603.main := by
  intro f hf hb z w
  obtain ⟨C, hC⟩ := hb
  exact hf.apply_eq_apply_of_bounded (Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨C, by
    rintro _ ⟨x, rfl⟩; simpa using hC x⟩) z w
