import OMAStatements.S_mo_258694

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, hlow, hupp⟩
  have hpower : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 13)
      (show (40 : ℕ) ≠ 0 by decide)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 126)]
    norm_num
  have hp' : (113 : ℝ) < p := by linarith
  have hmin : 113 < p := by exact_mod_cast hp'
  have hmax : p ≤ 126 := by exact_mod_cast hupp
  interval_cases p <;> norm_num at hp
