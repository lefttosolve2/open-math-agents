import OMAStatements.S_arxiv_1909_00459

namespace OMA.P_arxiv_1909_00459

open OMA.S_arxiv_1909_00459

theorem disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro hmain
  have h := hmain (10 : ℝ) (by norm_num) 2 2 (by norm_num) (by norm_num)
  unfold f at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by
    have := Real.log_two_lt_d9
    linarith
  have hpos2 : Real.posLog 2 = Real.log 2 := by
    rw [Real.posLog, max_eq_right hlog2_pos.le]
  have hlog4 : Real.log (2 + 2 : ℝ) = 2 * Real.log 2 := by
    have h4 : (2 + 2 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  have hpos4 : Real.posLog (2 + 2 : ℝ) = 2 * Real.log 2 := by
    rw [Real.posLog, hlog4, max_eq_right (by linarith)]
  rw [hpos2, hpos4] at h
  have hpow2 : Real.log 2 ^ (10 : ℝ) < (7 / 10 : ℝ) ^ (10 : ℕ) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_lt_pow_left₀ hlog2_lt hlog2_pos.le (by norm_num)
  have hpow4 : (138 / 100 : ℝ) ^ (10 : ℕ) < (2 * Real.log 2) ^ (10 : ℝ) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
  have hnum2 : (7 / 10 : ℝ) ^ (10 : ℕ) < 1 / 20 := by norm_num
  have hnum4 : (20 : ℝ) < (138 / 100 : ℝ) ^ (10 : ℕ) := by norm_num
  have h1 : Real.log 2 ^ (10 : ℝ) < 1 / 20 := lt_trans hpow2 hnum2
  have h2 : (20 : ℝ) < (2 * Real.log 2) ^ (10 : ℝ) := lt_trans hnum4 hpow4
  have hnn : 0 ≤ Real.log 2 ^ (10 : ℝ) := Real.rpow_nonneg hlog2_pos.le (10 : ℝ)
  have ha : 1 + Real.log 2 ^ (10 : ℝ) < 21 / 20 := by linarith
  have ha0 : 0 ≤ 1 + Real.log 2 ^ (10 : ℝ) := add_nonneg zero_le_one hnn
  have hsq : (1 + Real.log 2 ^ (10 : ℝ)) * (1 + Real.log 2 ^ (10 : ℝ)) < (21 / 20) * (21 / 20) :=
    mul_lt_mul'' ha ha ha0 ha0
  have h10 : 2 * (1 + Real.log 2 ^ (10 : ℝ)) *
      ((1 + Real.log 2 ^ (10 : ℝ)) * 2 + (1 + Real.log 2 ^ (10 : ℝ)) * 2) =
      8 * ((1 + Real.log 2 ^ (10 : ℝ)) * (1 + Real.log 2 ^ (10 : ℝ))) := by ring
  linarith

end OMA.P_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) :=
  OMA.P_arxiv_1909_00459.disproof
