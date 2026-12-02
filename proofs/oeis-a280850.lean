import OMAStatements.S_oeis_a280850
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280850.main) := by
  intro h
  have h2 : OMA.S_oeis_a280850.prediction 75 = [38, 21, 3, 0, 0, 0, 21, 0, 3, 0, 38] := by decide
  rw [h2] at h
  simp at h
