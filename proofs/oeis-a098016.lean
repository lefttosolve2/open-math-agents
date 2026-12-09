import OMAStatements.S_oeis_a098016

open Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a098016.main := by
  rintro n ⟨q, hq, h⟩
  have := @nth_strictMono Nat.Prime infinite_setOfPred_prime n (n + 1) n.lt_succ_self
  have := le_nth_of_lt_nth_succ (by omega : q < nth Nat.Prime (n + 1)) hq
  omega
