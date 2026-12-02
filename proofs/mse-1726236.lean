import OMAStatements.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold OMA.S_mse_1726236.product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      have hpos : (0 : ℚ) < 1 - 1 / (p : ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      exact inv_pos.mpr hpos
    · norm_num
  · intro p hp
    cases p with
    | zero => exact absurd hp (by decide)
    | succ k =>
      have hp2 : (2 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast hp.two_le
      unfold OMA.S_mse_1726236.product
      simp only [Nat.add_sub_cancel]
      rw [Finset.prod_range_succ, if_pos hp]
      have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by linarith
      have h2 : ((k + 1 : ℕ) : ℚ) - 1 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
  · intro n hn hnp
    cases n with
    | zero => omega
    | succ k =>
      unfold OMA.S_mse_1726236.product
      simp only [Nat.add_sub_cancel]
      rw [Finset.prod_range_succ, if_neg hnp, mul_one]
