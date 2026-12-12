import OMAStatements.S_oeis_a068128
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068128.main) := fun h => h 0 <| (Set.finite_singleton 0).subset fun t ht =>
  not_not.1 fun hn => Nat.getLast_digit_ne_zero 10 hn <| List.sum_eq_zero_iff.1 ht.2 _ (List.getLast_mem _)
