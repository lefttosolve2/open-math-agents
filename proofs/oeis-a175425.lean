import OMAStatements.S_oeis_a175425

open OMA.S_oeis_a175425


theorem OMA.solution : type_of% @OMA.S_oeis_a175425.main := by
  intro n
  unfold a
  split_ifs <;> norm_num
