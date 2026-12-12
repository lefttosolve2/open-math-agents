import OMAStatements.S_oeis_a002735

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a002735.lean (via LTS Wiki)
open OMA.S_oeis_a002735
theorem OMA.solution : type_of% @OMA.S_oeis_a002735.main := by
  rintro (_|n) h
  · omega
  rw [a, a, Nat.mul_succ, B, if_neg (by omega)]
  rfl
