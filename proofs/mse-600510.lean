import OMAStatements.S_mse_600510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_600510.main := by
  constructor
  · have hlo : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [sub_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc 1 - 1 / ((n : ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, 1 / ((n : ℝ) + 1) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            first
            | (field_simp; ring)
            | (field_simp; done)
        _ ≤ ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + k) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + k := add_pos_of_pos_of_nonneg (pow_pos hn0 2) k.cast_nonneg
            apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos)
            exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt ((n : ℝ) ^ 2 + k) ≤ ∑ k ∈ Finset.Icc 1 n, 1 / (n : ℝ) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            apply one_div_le_one_div_of_le hn0
            exact (Real.le_sqrt hn0.le (by positivity)).mpr (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        _ = 1 := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            have hn' : (n : ℝ) ≠ 0 := hn0.ne'
            field_simp
  · have hr : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
      tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc (1 : ℝ) = 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
            have hn' : (n : ℝ) ≠ 0 := hn0.ne'
            field_simp
        _ ≤ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 / (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            exact Real.one_le_rpow hk1 (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (1 / (n : ℝ))
          ≤ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ (1 / (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            exact Real.rpow_le_rpow k.cast_nonneg hkn (by positivity)
        _ = (n : ℝ) ^ (1 / (n : ℝ)) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            have hn' : (n : ℝ) ≠ 0 := hn0.ne'
            field_simp
