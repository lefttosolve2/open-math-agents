import OMAStatements.S_oeis_a155151

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a155151.lean (via LTS Wiki)
open OMA.S_oeis_a155151
theorem OMA.solution : type_of% @OMA.S_oeis_a155151.main := by
  rintro p _ ⟨n,k,h,l,e⟩
  rw [← e]
  apply Nat.not_prime_of_mul_eq (a := 2*n+1) (b := 2*k+1) _ (by omega) (by omega)
  unfold T
  ring_nf
  omega
