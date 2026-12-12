import FormalConjectures.OEIS.«181082»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a40a4642d268e491bba818ca4f514572d9015064/proofs/OeisA181082.a_2.lean
-- Also uses the finite split from proofs/OeisA181078.a_2.lean.
-- Only powers zero through two contribute to the quadratic coefficient.
open PowerSeries OeisA181082 Finset

theorem OMA.solution : type_of% @OeisA181082.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0,1,2}) ?_] <;>
    (try rintro (_|_|_|d) h) <;>
    norm_num [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog, sum_Icc_succ_top] at *
