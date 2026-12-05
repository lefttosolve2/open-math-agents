import OMAStatements.S_arxiv_2609_18613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h2
  have hp : 0 < β₁ - 1 := by linarith
  have hqp : 0 < β₂ - β₁ := by linarith
  refine ⟨max 1 (max ((20:ℝ) ^ (1 / (β₁ - 1))) ((20:ℝ) ^ (1 / (β₂ - β₁)))),
    le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : (1:ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hNa : (20:ℝ) ^ (1 / (β₁ - 1)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNb : (20:ℝ) ^ (1 / (β₂ - β₁)) ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith
  have hx : (20:ℝ) ≤ N ^ (β₁ - 1) := by
    have h := Real.rpow_le_rpow (by positivity) hNa hp.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp.ne', Real.rpow_one] at h
    exact h
  have hz : (20:ℝ) ≤ N ^ (β₂ - β₁) := by
    have h := Real.rpow_le_rpow (by positivity) hNb hqp.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hqp.ne', Real.rpow_one] at h
    exact h
  have hxy : N ^ (β₂ - 1) = N ^ (β₁ - 1) * N ^ (β₂ - β₁) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hA : 0 < a ^ (β₁ - 1) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (β₂ - 1) := Real.rpow_pos_of_pos ha _
  have e1 : (N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * a ^ (β₁ - 1) :=
    Real.mul_rpow hN0.le ha.le
  have e2 : (N * N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * N ^ (β₁ - 1) * a ^ (β₁ - 1) := by
    rw [Real.mul_rpow (mul_nonneg hN0.le hN0.le) ha.le, Real.mul_rpow hN0.le hN0.le]
  have e3 : (N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * a ^ (β₂ - 1) :=
    Real.mul_rpow hN0.le ha.le
  have e4 : (N * N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * N ^ (β₂ - 1) * a ^ (β₂ - 1) := by
    rw [Real.mul_rpow (mul_nonneg hN0.le hN0.le) ha.le, Real.mul_rpow hN0.le hN0.le]
  unfold OMA.S_arxiv_2609_18613.linearization
  rw [e1, e2, e3, e4]
  have hy : 20 * N ^ (β₁ - 1) ≤ N ^ (β₂ - 1) := by
    rw [hxy]
    nlinarith
  clear hxy hz e1 e2 e3 e4 hNa hNb
  generalize N ^ (β₁ - 1) = x at *
  generalize N ^ (β₂ - 1) = y at *
  generalize a ^ (β₁ - 1) = A at *
  generalize a ^ (β₂ - 1) = B at *
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have key : (9 / 10 : ℝ) * x * y ^ 2 ≤
      x * y ^ 2 - x ^ 2 * y - y ^ 2 + x ^ 2 + y - x := by
    nlinarith [mul_nonneg (mul_nonneg hy0 hx0) (sub_nonneg.2 hy),
      mul_nonneg (mul_nonneg hy0 hy0) (sub_nonneg.2 hx),
      mul_nonneg hx0 (sub_nonneg.2 hx1), hy0]
  have hpos : 0 ≤ β₁ * β₂ * A * B := by
    have hb1 : 0 < β₁ := by linarith
    have hb2 : 0 < β₂ := by linarith
    positivity
  have hmul := mul_le_mul_of_nonneg_left key hpos
  simp [Matrix.det_fin_three]
  linear_combination hmul
