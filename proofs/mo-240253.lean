import OMAStatements.S_mo_240253

private lemma inv_one_sub_X_pow (m : ℕ) (hm : 0 < m) :
    (1 - PowerSeries.X ^ m : PowerSeries ℚ)⁻¹ =
      PowerSeries.mk fun t : ℕ => if m ∣ t then (1 : ℚ) else 0 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · ext t
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
    by_cases ht0 : t = 0
    · subst ht0
      simp [hm.ne']
    · have hc1 : PowerSeries.coeff t (1 : PowerSeries ℚ) = 0 := by
        rw [PowerSeries.coeff_one, if_neg ht0]
      rw [hc1]
      by_cases hmt : t < m
      · have hnd : ¬ m ∣ t := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ht0) hmt
        simp [hnd, hmt.not_ge]
      · have hle : m ≤ t := Nat.le_of_not_lt hmt
        have hdvd : (m ∣ t - m) ↔ (m ∣ t) := by
          constructor
          · intro h
            rw [← Nat.sub_add_cancel hle]
            exact dvd_add h dvd_rfl
          · intro h
            exact Nat.dvd_sub h dvd_rfl
        simp [hle, hdvd]
  · simp [hm.ne']

theorem OMA.solution : type_of% @OMA.S_mo_240253.main := by
  rw [inv_one_sub_X_pow 2 (by omega), inv_one_sub_X_pow 3 (by omega),
      inv_one_sub_X_pow 6 (by omega)]
  ext t
  simp only [map_add, map_sub, PowerSeries.coeff_mk]
  have h6 : 6 ∣ t ↔ 2 ∣ t ∧ 3 ∣ t := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  by_cases h2 : 2 ∣ t <;> by_cases h3 : 3 ∣ t <;> simp [h2, h3, h6]
