import OMAStatements.S_mse_2272307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2272307.main := by
  rintro a ⟨M, hM⟩
  refine ⟨2 * M, fun n => ?_⟩
  have h := hM (n + 1)
  have h' := hM n
  rw [Finset.sum_range_succ] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  obtain ⟨h3, h4⟩ := abs_le.mp h'
  rw [abs_le]
  constructor <;> linarith
