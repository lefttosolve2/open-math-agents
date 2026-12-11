import FormalConjectures.OEIS.«183128»

-- Adapted from the merged proof of OeisA181078.a_3 (the same Hanna series computation).
open PowerSeries OeisA183128 Finset

theorem OMA.solution : type_of% @OeisA183128.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0,1,2,3})] <;>
    (try rintro (_|_|_|_|d) h) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ] at * <;>
    simp [hannaLog] at *
  decide +kernel
