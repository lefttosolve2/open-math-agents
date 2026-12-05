import OMAStatements.S_arxiv_2609_18613

open OMA.S_arxiv_2609_18613

namespace OMA.P_arxiv_2609_18613

theorem poly (b1 b2 x y s r : ℝ) (hb1 : 0 < b1) (hb2 : 0 < b2) (hx : 0 < x) (hy : 0 < y)
    (hs : 40 ≤ s) (hr : 40 ≤ r) :
    0 ≤ b1 * b2 * x * y * (s ^ 2 * r * (s * r / 10 - s - r) + (s ^ 2 + s * r - s)) := by
  have hA : 0 ≤ s * r / 10 - s - r := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hr)]
  have h1 : 0 ≤ s ^ 2 * r := by positivity
  have h2 : 0 ≤ s ^ 2 + s * r - s := by nlinarith
  have h3 := mul_nonneg h1 hA
  exact mul_nonneg (by positivity) (by linarith)

theorem big (z : ℝ) (hz : 0 < z) (N : ℝ) (hN : (40 : ℝ) ^ (1 / z) ≤ N) : 40 ≤ N ^ z := by
  calc (40 : ℝ) = ((40 : ℝ) ^ (1 / z)) ^ z := by
        rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hz.ne', Real.rpow_one]
    _ ≤ N ^ z := Real.rpow_le_rpow (by positivity) hN hz.le

end OMA.P_arxiv_2609_18613

open OMA.P_arxiv_2609_18613 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro β₁ β₂ h1 h12
  have hp0 : 0 < β₁ - 1 := by linarith
  have hqp : 0 < (β₂ - 1) - (β₁ - 1) := by linarith
  have ha1 : (1 : ℝ) ≤ (40 : ℝ) ^ (1 / (β₁ - 1)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have ha2 : (1 : ℝ) ≤ (40 : ℝ) ^ (1 / ((β₂ - 1) - (β₁ - 1))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨(40 : ℝ) ^ (1 / (β₁ - 1)) + (40 : ℝ) ^ (1 / ((β₂ - 1) - (β₁ - 1))), by linarith, ?_⟩
  intro N hN a ha
  have hNpos : 0 < N := by linarith
  have hs : 40 ≤ N ^ (β₁ - 1) := big _ hp0 N (by linarith)
  have hr : 40 ≤ N ^ ((β₂ - 1) - (β₁ - 1)) := big _ hqp N (by linarith)
  have ht : N ^ (β₂ - 1) = N ^ (β₁ - 1) * N ^ ((β₂ - 1) - (β₁ - 1)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have e1 : (N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * a ^ (β₁ - 1) := Real.mul_rpow hNpos.le ha.le
  have e2 : (N * N * a) ^ (β₁ - 1) = N ^ (β₁ - 1) * N ^ (β₁ - 1) * a ^ (β₁ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hNpos.le hNpos.le]
  have e3 : (N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * a ^ (β₂ - 1) := Real.mul_rpow hNpos.le ha.le
  have e4 : (N * N * a) ^ (β₂ - 1) = N ^ (β₂ - 1) * N ^ (β₂ - 1) * a ^ (β₂ - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hNpos.le hNpos.le]
  have hx : 0 < a ^ (β₁ - 1) := Real.rpow_pos_of_pos ha _
  have hy : 0 < a ^ (β₂ - 1) := Real.rpow_pos_of_pos ha _
  have key := poly β₁ β₂ _ _ _ _ (by linarith) (by linarith) hx hy hs hr
  unfold linearization
  rw [e1, e2, e3, e4, ht]
  generalize a ^ (β₁ - 1) = x at *
  generalize a ^ (β₂ - 1) = y at *
  generalize N ^ (β₁ - 1) = s at *
  generalize N ^ ((β₂ - 1) - (β₁ - 1)) = r at *
  rw [Matrix.det_fin_three]
  simp
  linarith [key]
