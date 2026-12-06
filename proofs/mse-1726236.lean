import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    dsimp [product]
    refine Finset.prod_pos fun p _ => ?_
    split_ifs with hp
    · have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℚ) < p := by linarith
      rw [inv_pos, sub_pos, div_lt_one hp0]
      exact hp1
    · norm_num
  · intro p hp
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hsucc : product p = product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
      dsimp [product]
      rw [show p + 1 = (p - 1 + 1) + 1 by have := hp.one_lt; omega,
        Finset.prod_range_succ, show p - 1 + 1 = p by have := hp.one_lt; omega,
        if_pos hp]
    rw [hsucc]
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp10 : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  · intro n hn hnp
    dsimp [product]
    rw [show n + 1 = (n - 1 + 1) + 1 by omega, Finset.prod_range_succ,
      show n - 1 + 1 = n by omega, if_neg hnp, mul_one]
