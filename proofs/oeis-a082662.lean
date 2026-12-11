import OMAStatements.S_oeis_a082662

theorem OMA.solution : type_of% @OMA.S_oeis_a082662.main := fun m s _ hs => by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, sq, ← mul_assoc, mul_comm 2, ← pow_succ, Nat.mul_lt_mul_right hs]
  omega
