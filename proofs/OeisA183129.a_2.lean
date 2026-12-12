import FormalConjectures.OEIS.«183129»

open PowerSeries OeisA183129 Finset

theorem OMA.solution : type_of% @OeisA183129.a_2 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2})] <;>
    (try rintro (_|_|_|_)) <;> simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog]
  decide +kernel
