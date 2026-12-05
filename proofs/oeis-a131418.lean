import OMAStatements.S_oeis_a131418

open OMA.S_oeis_a131418 in

open Nat in

theorem OMA.solution : type_of% @OMA.S_oeis_a131418.main := by
  intro n h
  unfold IsTerm digitSum at h
  have h1 := modEq_nine_digits_sum n
  have h2 : n + (digits 10 n).sum ≡
      (digits 10 (n + (digits 10 n).sum)).sum [MOD 9] :=
    modEq_nine_digits_sum _
  rw [] at h2
  unfold ModEq at h1 h2
  omega
