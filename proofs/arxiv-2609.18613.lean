import OMAStatements.S_arxiv_2609_18613

-- Problem: arxiv-2609.18613
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  have hp : 0 < β₁ - 1 := by linarith
  have hrp : 0 < β₂ - β₁ := by linarith
  refine ⟨max 1 (max ((20 : ℝ) ^ (1 / (β₁ - 1))) ((20 : ℝ) ^ (1 / (β₂ - β₁)))),
    le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  have hNp : (20 : ℝ) ^ (1 / (β₁ - 1)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNr : (20 : ℝ) ^ (1 / (β₂ - β₁)) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hP20 : 20 ≤ N ^ (β₁ - 1) := by
    have h := Real.rpow_le_rpow (by positivity) hNp hp.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one] at h
  have hQ20 : 20 ≤ N ^ (β₂ - β₁) := by
    have h := Real.rpow_le_rpow (by positivity) hNr hrp.le
    rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hrp.ne', Real.rpow_one] at h
  have hR : N ^ (β₂ - 1) = N ^ (β₁ - 1) * N ^ (β₂ - β₁) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hR20 : 20 * N ^ (β₁ - 1) ≤ N ^ (β₂ - 1) := by
    rw [hR, mul_comm]
    exact mul_le_mul_of_nonneg_left hQ20 (by linarith)
  have e1 : (N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * a ^ (β₁ - 1) := Real.mul_rpow hN0.le ha.le
  have e2 : (N * N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * N ^ (β₁ - 1) * a ^ (β₁ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have e3 : (N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * a ^ (β₂ - 1) := Real.mul_rpow hN0.le ha.le
  have e4 : (N * N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * N ^ (β₂ - 1) * a ^ (β₂ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have hA : 0 < a ^ (β₁ - 1) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (β₂ - 1) := Real.rpow_pos_of_pos ha _
  simp only [OMA.S_arxiv_2609_18613.linearization, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]
  rw [e1, e2, e3, e4]
  generalize N ^ (β₁ - 1) = P at *
  generalize N ^ (β₂ - 1) = R at *
  generalize a ^ (β₁ - 1) = A at *
  generalize a ^ (β₂ - 1) = B at *
  have hb1 : 0 < β₁ := by linarith
  have hb2 : 0 < β₂ := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hR0 : 0 ≤ R := by linarith
  have k1 : 0 ≤ (R - 20 * P) * (P / 10 - 1) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ P * (P - 20) := mul_nonneg hP0 (by linarith)
  have k3 : 0 ≤ P * R / 10 - P ^ 2 - R := by nlinarith [k1, k2]
  have k4 : 0 ≤ R * (P * R / 10 - P ^ 2 - R) := mul_nonneg hR0 k3
  have k5 : 0 ≤ P * (P - 1) := mul_nonneg hP0 (by linarith)
  have k6 : 0 ≤ P * R ^ 2 - P ^ 2 * R - R ^ 2 + P ^ 2 + R - P - 9 / 10 * (P * R ^ 2) := by
    nlinarith [k4, k5, hR0]
  have hK : 0 ≤ β₁ * β₂ * (A * B) := by positivity
  have k7 := mul_nonneg hK k6
  nlinarith [k7]
