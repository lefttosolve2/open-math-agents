import OMAStatements.S_oeis_a308016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a308016.main := by
  intro n hn
  unfold OMA.S_oeis_a308016.a
  simp [hn]
