import OMAStatements.S_oeis_a180336

open OMA.S_oeis_a180336

theorem OMA.solution : type_of% @OMA.S_oeis_a180336.main := by
  norm_num [Zsqrtd.ext_iff, pow_three, A, B, C]
