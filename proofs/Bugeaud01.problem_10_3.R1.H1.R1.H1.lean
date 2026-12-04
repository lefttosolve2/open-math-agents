import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1

-- Credit: @eltociear
-- Take c = k. For n ≥ 2, e^n ≥ 1, so m = round (e^n) is an integer ≥ 1 and
-- distToNearestInt (e^n) = |e^n - m|. The hypothesis 1 < n^k |e^n - m| is n^(-k) < |e^n - m|.

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_3_R1_H1_R1.H1 := by
  rintro ⟨k, hk1, hk⟩
  refine ⟨k, by exact_mod_cast hk1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hexp : (1 : ℝ) ≤ Real.exp n := Real.one_le_exp (by positivity)
  have hr1 : (1 : ℤ) ≤ round (Real.exp n) := by
    rw [round_eq]
    exact Int.le_floor.mpr (by push_cast; linarith)
  have hcast : (((round (Real.exp n)).toNat : ℕ) : ℝ) = ((round (Real.exp n) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have h := hk n hn (round (Real.exp n)).toNat (by omega)
  rw [hcast] at h
  unfold distToNearestInt
  rw [Real.rpow_neg hn0.le, Real.rpow_natCast, inv_eq_one_div, div_lt_iff₀ (by positivity)]
  linarith [mul_comm ((n : ℝ) ^ k) |Real.exp n - ((round (Real.exp n) : ℤ) : ℝ)|]
