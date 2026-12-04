import OMAStatements.S_mo_155728
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_155728.main := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hcub : (Real.sqrt 3)^3 = 3 * Real.sqrt 3 := by
    calc
      (Real.sqrt 3)^3 = Real.sqrt 3 * (Real.sqrt 3)^2 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]; ring
  constructor
  · simpa using (integral_pow (a := -Real.sqrt 3) (b := Real.sqrt 3) 1)
  constructor
  · simp only [integral_pow]
    field_simp
    norm_num
    nlinarith [hcub]
  · intro d
    have hle (n : ℕ) : (fun _ : Fin n => -Real.sqrt 3) ≤ (fun _ : Fin n => Real.sqrt 3) := by
      intro i
      linarith
    rw [Real.volume_Icc_pi_toReal (hle d), Real.volume_Icc_pi_toReal (hle (d+1))]
    simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_succ]
    have hz : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
    field_simp