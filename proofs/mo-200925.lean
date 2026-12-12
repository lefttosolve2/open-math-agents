import OMAStatements.S_mo_200925

open OMA.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hentry : ∀ i j, (a i j / Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ)⁻¹ := by
    intro i j
    rw [div_pow, ha i j, hsqrt, one_div]
  simp_rw [hentry]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hn0, mul_one]
