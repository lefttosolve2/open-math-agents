import OMAStatements.S_oeis_a004171

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004171.lean (via LTS Wiki)
open OMA.S_oeis_a004171
theorem OMA.solution : type_of% @OMA.S_oeis_a004171.main := by
  rintro x n (_|t) - ht h
  · omega
  refine ⟨t,by omega,?_⟩
  rw [collatzOrbit, Function.iterate_succ_apply', collatzStep] at h
  unfold collatzOrbit
  split at h
  · exact ⟨2*n+2, by rw [pow_succ]; omega⟩
  have e := congrArg (· % 3) h
  norm_num [pow_add, pow_mul, Nat.mul_mod, Nat.add_mod, Nat.pow_mod] at e
