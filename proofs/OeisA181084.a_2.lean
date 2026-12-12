import FormalConjectures.OEIS.«181084»

open PowerSeries OeisA181084 Finset

theorem OMA.solution : type_of% @OeisA181084.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2})] <;>
    (try rintro (_|_|_|_)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  decide +kernel
