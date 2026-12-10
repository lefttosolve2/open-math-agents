import OMAStatements.S_oeis_a216714
import Mathlib

open OMA.S_oeis_a216714

theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intros; simp [padovan, a216714, a038360]; try omega
