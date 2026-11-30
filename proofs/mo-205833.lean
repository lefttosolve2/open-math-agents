import OMAStatements.S_mo_205833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_205833.main := by
  intro a b t ha hab ht0 ht1
  have h1 : t * (b - a) ≤ b - a := mul_le_of_le_one_left (sub_nonneg.mpr hab) ht1
  have h2 : 0 ≤ t * (b - a) := mul_nonneg ht0 (sub_nonneg.mpr hab)
  have e : t * a + (1 - t) * b = b - t * (b - a) := by ring
  apply Real.log_le_log
  · rw [e]; linarith
  · rw [e]; linarith
