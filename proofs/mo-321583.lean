import OMAStatements.S_mo_321583

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  constructor
  · intro hq
    have hqpos : 0 < q := zero_lt_one.trans hq
    have hrpos : 0 < q⁻¹ := inv_pos.mpr hqpos
    have hr : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hrpos]
      exact inv_lt_one_of_one_lt₀ hq
    have hterm (n : ℕ+) :
        (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) =
          -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      have hp := one_lt_pow₀ hq (ne_of_gt n.property)
      rw [inv_pow]
      have hne : q ^ (n : ℕ) ≠ 0 := (zero_lt_one.trans hp).ne'
      have hne' : 1 - q ^ (n : ℕ) ≠ 0 := (sub_neg.mpr hp).ne
      have hne'' : 1 - (q ^ (n : ℕ))⁻¹ ≠ 0 :=
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)).ne'
      rw [← neg_div]
      apply (div_eq_div_iff hne' hne'').mpr
      linear_combination -((n : ℝ) ^ a) * (inv_mul_cancel₀ hne)
    simp_rw [hterm]
    refine ⟨(summable_norm_pow_mul_geometric_div_one_sub a hr).subtype (fun n => 0 < n) |>.neg, ?_⟩
    rw [tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr]
  · intro hq0 hq
    have hr : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq0] using hq
    have hden (n : ℕ) (hn : n ≠ 0) : 0 < 1 - q ^ n :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq hn)
    refine ⟨?_, ?_, (summable_norm_pow_mul_geometric_div_one_sub a hr).subtype (fun n => 0 < n),
      tsum_pow_div_one_sub_eq_tsum_sigma hr a⟩
    · intro hs
      have hge (n : ℕ+) : (1 : ℝ) ≤ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) := by
        apply (le_div_iff₀ (hden n n.property.ne')).mpr
        have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.property
        have hp : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ hn
        have hnn : 0 ≤ q ^ (n : ℕ) := pow_nonneg hq0.le _
        linarith
      have h : (1 : ℝ) ≤ 0 := ge_of_tendsto hs.tendsto_cofinite_zero
        (Eventually.of_forall hge)
      norm_num at h
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      have hpos := (hden n hne).ne'
      field_simp
      ring
