import OMAStatements.S_mo_221918

open OMA.S_mo_221918

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro a b c
  constructor
  · simp [sign, Fin.sum_univ_two]
    <;> ring
  · nlinarith [sq_nonneg a, sq_nonneg c]