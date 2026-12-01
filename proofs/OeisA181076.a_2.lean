import FormalConjectures.OEIS.«181076»

/-! Evaluate the remaining finite rational sums directly in the kernel. -/

open PowerSeries OeisA181076 Finset

theorem OMA.solution : type_of% @OeisA181076.a_2 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset _ (s := {0,1,2}) fun d ↦ Not.imp_symm fun h ↦ by
      simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ hannaLog _) d) 2 (by grind)]]
  norm_num [pow_succ, coeff_mul, hannaLog] <;> decide +kernel
