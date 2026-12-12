import OMAStatements.S_oeis_a174350

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a174350.lean (via LTS Wiki)
open OMA.S_oeis_a174350 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a174350.main := by
  rintro (_|_|j) h <;> try omega
  simp [prime,row]
  have := add_two_le_nth_prime (j+1)
  have := nth_strictMono (p:=Nat.Prime) infinite_setOfPred_prime (lt_add_one (j+1))
  have o := fun i => (prime_nth_prime i).eq_two_or_odd
  have := o (j+1)
  have := o (j+1+1)
  exact ⟨by omega,by convert prime_nth_prime (j+1+1) using 2; omega,
    fun q _ _ p => by have := le_nth_of_lt_nth_succ (k:=j+1) (by omega) p; omega⟩
