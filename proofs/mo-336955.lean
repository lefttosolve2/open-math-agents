import OMAStatements.S_mo_336955

open OMA.S_mo_336955


theorem OMA.solution : type_of% @OMA.S_mo_336955.main := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp]
  simp
