import OMAStatements.S_oeis_a001845

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001845.lean (via LTS Wiki)
open OMA.S_oeis_a001845 PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a001845.main := by
  ext (_|_|_|_|n) <;>
    simp [pow_succ, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc, a, coeff_X] <;> ring
