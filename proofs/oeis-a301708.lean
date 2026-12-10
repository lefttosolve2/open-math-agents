import OMAStatements.S_oeis_a301708
open OMA.S_oeis_a301708 PowerSeries
theorem a_zero : a 0 = 1 := by
  unfold a
  simp
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) := by
  intro h
  have h0 := h 0
  rw [a_zero] at h0
  norm_num at h0
