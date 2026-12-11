import OMAStatements.S_oeis_a139474

open OMA.S_oeis_a139474 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a139474.main) := fun h => by
  have := h 1 le_rfl
  norm_num [a, prime, b, Nat.nth_prime_zero_eq_two] at this
