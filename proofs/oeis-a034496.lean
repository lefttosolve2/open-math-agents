import OMAStatements.S_oeis_a034496

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a034496.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a034496.main := by
  intro n
  apply Nat.not_prime_of_mul_eq (a := 1+2^n) (b := 1+4^n) <;>
    simp [OMA.S_oeis_a034496.a, show Nat.divisors 8 = {1,2,4,8} by decide]
  rw [show 8 = 2*4 by rfl, mul_pow]
  ring
