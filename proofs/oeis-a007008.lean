import OMAStatements.S_oeis_a007008

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a007008.lean (via LTS Wiki)
open OMA.S_oeis_a007008
theorem OMA.solution : type_of% @OMA.S_oeis_a007008.main := by
  rintro (_|k) h
  · omega
  simp [a, a000346, Nat.mul_succ, pow_succ]
  rw [Nat.choose_succ_succ', Nat.choose_symm_half]
  omega
