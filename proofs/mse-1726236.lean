import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p hp
    split_ifs with hprime
    · have hpq : (1 : ℚ) < (p : ℚ) := by
        exact_mod_cast hprime.one_lt
      have hpq0 : (0 : ℚ) < (p : ℚ) := lt_trans zero_lt_one hpq
      have hfrac : 1 / (p : ℚ) < 1 := (div_lt_one hpq0).2 hpq
      exact inv_pos.mpr (sub_pos.mpr hfrac)
    · exact zero_lt_one
  · intro p hp
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hrec : product p = product (p - 1) *
        (if p.Prime then (1 - 1 / (p : ℚ))⁻¹ else 1) := by
      conv_lhs => rw [← hsub]
      simp [product, Finset.prod_range_succ, hsub]
    rw [hrec, if_pos hp]
    have hpq : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast hp.one_lt
    have hpq0 : (0 : ℚ) < (p : ℚ) := lt_trans zero_lt_one hpq
    have hpq1 : (p : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hpq)
    have hfrac : 1 / (p : ℚ) < 1 := (div_lt_one hpq0).2 hpq
    have hden : (1 : ℚ) - 1 / (p : ℚ) ≠ 0 :=
      ne_of_gt (sub_pos.mpr hfrac)
    field_simp [hpq0.ne', hpq1, hden] <;> ring
  · intro n hn hnp
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc
      product n = product (n - 1) *
          (if n.Prime then (1 - 1 / (n : ℚ))⁻¹ else 1) := by
        conv_lhs => rw [← hsub]
        simp [product, Finset.prod_range_succ, hsub]
      _ = product (n - 1) := by simp [hnp]
