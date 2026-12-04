import OMAStatements.S_oeis_a019319
import Mathlib

open OMA.S_oeis_a019319

theorem OMA.solution : type_of% @OMA.S_oeis_a019319.main := by
  refine ⟨12, fun n hn => ?_⟩
  unfold a
  rw [if_neg (by omega), if_neg (by norm_num)]
