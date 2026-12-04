import OMAStatements.S_arxiv_1909_00459

open OMA.S_arxiv_1909_00459

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  let e := Real.exp 1
  have he : 0 < e := Real.exp_pos _
  have hlog : Real.log (2 * e) = Real.log 2 + 1 := by
    rw [Real.log_mul (by norm_num) he.ne']
    simp [e]
  have hl : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h₁ : Real.posLog e = 1 := by
    change max 0 (Real.log (Real.exp 1)) = 1
    rw [Real.log_exp]
    norm_num
  have h₂ : Real.posLog (2 * e) = Real.log 2 + 1 := by
    change max 0 (Real.log (2 * e)) = _
    rw [hlog, max_eq_right (by linarith)]
  have h₃ := h 4 (by norm_num) e e he.le he.le
  rw [show e + e = 2 * e by ring] at h₃
  simp only [f, h₁, h₂, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at h₃
  have hp : 1 + (Real.log 2 + 1) ^ 4 ≤ 4 * (1 + Real.log 2 ^ 4) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * e by positivity)).mp
    norm_num only [one_pow] at h₃
    calc
      _ = (1 + (Real.log 2 + 1) ^ 4) * (2 * e) := mul_comm _ _
      _ ≤ 2 * (1 + Real.log 2 ^ 4) * (2 * e + 2 * e) := h₃
      _ = _ := by ring
  have hsq : 0 < Real.log 2 ^ 2 := pow_pos (by linarith) _
  have hc : 0 ≤ Real.log 2 ^ 3 := pow_nonneg (by linarith) _
  have hm := mul_nonneg (sub_nonneg.mpr hu.le) hc
  nlinarith only [hp, hl, hsq, hc, hm]
