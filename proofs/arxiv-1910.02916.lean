import OMAStatements.S_arxiv_1910_02916
import Mathlib

/-!
The optimisation problem of arXiv:1910.02916: minimise `vol = 3c₁ + 3c₂² + c₃³` over nonnegative
triples with `gain = 6c₁ + 3c₁² + 4c₂³ + 3c₂⁴ + c₃⁶ ≥ δ`.

Key inequality (`gain_le`): with `V = vol`, always `gain ≤ 2V + V²/3` or `gain ≤ V²`. Writing
`a = 3c₁`, `b = 3c₂²`, `c = c₃³`:
* if `c ≤ 3 + a + b` and `c₂ ≤ 3/2`, then
  `2V + V²/3 - gain = 2c₂²(3 - 2c₂) + (2/3)c(3 + a + b - c) + (2/3)ab ≥ 0`;
* if `c ≤ 3 + a + b` and `c₂ > 3/2`, then
  `V² - gain = (2/3)a² + 2c₂³(3c₂ - 2) + 2a(b - 1) + 2ac + 2bc ≥ 0`;
* if `c > 3 + a + b`, then
  `V² - gain = (2/3)a² + (2/3)b² + 2ab + 2a(c - 1) + 2c₂²(3c - 2c₂) ≥ 0`.

So `δ ≤ gain` gives `V ≥ √(9 + 3δ) - 3` or `V ≥ √δ` (`lower`), and the two values are attained at
`((√(9 + 3δ) - 3)/3, 0, 0)` and `(0, 0, δ^(1/6))` (`point1`, `point2`).
-/

namespace AX191002916

open OMA.S_arxiv_1910_02916

/-- With `V = vol`, the constraint function is at most `2V + V²/3` or at most `V²`. -/
theorem gain_le (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    gain c1 c2 c3 ≤ 2 * vol c1 c2 c3 + (vol c1 c2 c3) ^ 2 / 3 ∨
      gain c1 c2 c3 ≤ (vol c1 c2 c3) ^ 2 := by
  unfold gain vol
  have hc3 : 0 ≤ c3 ^ 3 := pow_nonneg h3 3
  have hc22 : 0 ≤ c2 ^ 2 := pow_nonneg h2 2
  have hc23 : 0 ≤ c2 ^ 3 := pow_nonneg h2 3
  by_cases hc : c3 ^ 3 ≤ 3 + 3 * c1 + 3 * c2 ^ 2
  · by_cases hb : c2 ≤ 3 / 2
    · left
      have key : 2 * (3 * c1 + 3 * c2 ^ 2 + c3 ^ 3) + (3 * c1 + 3 * c2 ^ 2 + c3 ^ 3) ^ 2 / 3 -
          (6 * c1 + 3 * c1 ^ 2 + 4 * c2 ^ 3 + 3 * c2 ^ 4 + c3 ^ 6) =
          2 * (c2 ^ 2 * (3 - 2 * c2)) + 2 / 3 * (c3 ^ 3 * (3 + 3 * c1 + 3 * c2 ^ 2 - c3 ^ 3)) +
            2 / 3 * ((3 * c1) * (3 * c2 ^ 2)) := by ring
      have t1 : 0 ≤ c2 ^ 2 * (3 - 2 * c2) := mul_nonneg hc22 (by linarith)
      have t2 : 0 ≤ c3 ^ 3 * (3 + 3 * c1 + 3 * c2 ^ 2 - c3 ^ 3) := mul_nonneg hc3 (by linarith)
      have t3 : 0 ≤ (3 * c1) * (3 * c2 ^ 2) := mul_nonneg (by linarith) (by linarith)
      linarith
    · right
      have hb' : 3 / 2 < c2 := not_le.mp hb
      have key : (3 * c1 + 3 * c2 ^ 2 + c3 ^ 3) ^ 2 -
          (6 * c1 + 3 * c1 ^ 2 + 4 * c2 ^ 3 + 3 * c2 ^ 4 + c3 ^ 6) =
          2 / 3 * (3 * c1) ^ 2 + 2 * (c2 ^ 3 * (3 * c2 - 2)) + 2 * ((3 * c1) * (3 * c2 ^ 2 - 1)) +
            2 * ((3 * c1) * c3 ^ 3) + 2 * ((3 * c2 ^ 2) * c3 ^ 3) := by ring
      have t0 : 0 ≤ (3 * c1) ^ 2 := sq_nonneg _
      have t1 : 0 ≤ c2 ^ 3 * (3 * c2 - 2) := mul_nonneg hc23 (by linarith)
      have hc2sq : 1 ≤ 3 * c2 ^ 2 := by nlinarith
      have t2 : 0 ≤ (3 * c1) * (3 * c2 ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
      have t3 : 0 ≤ (3 * c1) * c3 ^ 3 := mul_nonneg (by linarith) hc3
      have t4 : 0 ≤ (3 * c2 ^ 2) * c3 ^ 3 := mul_nonneg (by linarith) hc3
      linarith
  · right
    have hc' : 3 + 3 * c1 + 3 * c2 ^ 2 < c3 ^ 3 := not_le.mp hc
    have key : (3 * c1 + 3 * c2 ^ 2 + c3 ^ 3) ^ 2 -
        (6 * c1 + 3 * c1 ^ 2 + 4 * c2 ^ 3 + 3 * c2 ^ 4 + c3 ^ 6) =
        2 / 3 * (3 * c1) ^ 2 + 2 / 3 * (3 * c2 ^ 2) ^ 2 + 2 * ((3 * c1) * (3 * c2 ^ 2)) +
          2 * ((3 * c1) * (c3 ^ 3 - 1)) + 2 * (c2 ^ 2 * (3 * c3 ^ 3 - 2 * c2)) := by ring
    have t0 : 0 ≤ (3 * c1) ^ 2 := sq_nonneg _
    have t1 : 0 ≤ (3 * c2 ^ 2) ^ 2 := sq_nonneg _
    have t2 : 0 ≤ (3 * c1) * (3 * c2 ^ 2) := mul_nonneg (by linarith) (by linarith)
    have t3 : 0 ≤ (3 * c1) * (c3 ^ 3 - 1) := mul_nonneg (by linarith) (by linarith)
    have h9 : 2 * c2 ≤ 3 * c3 ^ 3 := by nlinarith [sq_nonneg (3 * c2 - 1 / 3)]
    have t4 : 0 ≤ c2 ^ 2 * (3 * c3 ^ 3 - 2 * c2) := mul_nonneg hc22 (by linarith)
    linarith

theorem lower (δ : ℝ) (v : ℝ) (hv : v ∈ feasibleVols δ) :
    min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) ≤ v := by
  obtain ⟨c1, c2, c3, h1, h2, h3, hg, rfl⟩ := hv
  have hV : 0 ≤ vol c1 c2 c3 := by
    unfold vol
    have := pow_nonneg h2 2
    have := pow_nonneg h3 3
    linarith
  rcases gain_le c1 c2 c3 h1 h2 h3 with h | h
  · refine le_trans (min_le_left _ _) ?_
    have h5 : Real.sqrt (9 + 3 * δ) ≤ vol c1 c2 c3 + 3 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    linarith
  · refine le_trans (min_le_right _ _) ?_
    rw [Real.sqrt_le_iff]
    exact ⟨hV, by linarith⟩

theorem point1 (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ (Real.sqrt (9 + 3 * δ) - 3) / 3 ∧
      δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 ∧
      vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
  have hs : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have h3 : (3 : ℝ) ≤ Real.sqrt (9 + 3 * δ) := by
    have h0 := Real.sqrt_nonneg (9 + 3 * δ)
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · unfold gain
    have e : 6 * ((Real.sqrt (9 + 3 * δ) - 3) / 3) + 3 * ((Real.sqrt (9 + 3 * δ) - 3) / 3) ^ 2 +
        4 * (0 : ℝ) ^ 3 + 3 * (0 : ℝ) ^ 4 + (0 : ℝ) ^ 6 =
        (Real.sqrt (9 + 3 * δ) ^ 2 - 9) / 3 := by ring
    rw [e, hs]
    linarith
  · unfold vol
    ring

theorem point2 (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ δ ^ ((1 : ℝ) / 6) ∧ δ ≤ gain 0 0 (δ ^ ((1 : ℝ) / 6)) ∧
      vol 0 0 (δ ^ ((1 : ℝ) / 6)) = Real.sqrt δ := by
  have h6 : (δ ^ ((1 : ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  have h3 : (δ ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  refine ⟨Real.rpow_nonneg hδ.le _, ?_, ?_⟩
  · unfold gain
    rw [h6]
    norm_num
  · unfold vol
    rw [h3]
    norm_num

theorem sInf_eq (δ : ℝ) (hδ : 0 < δ) :
    sInf (feasibleVols δ) = min (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) := by
  apply IsLeast.csInf_eq
  refine ⟨?_, fun v hv => lower δ v hv⟩
  obtain ⟨p0, pg, pv⟩ := point1 δ hδ
  obtain ⟨q0, qg, qv⟩ := point2 δ hδ
  rcases min_choice (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h
  · rw [h]
    exact ⟨_, 0, 0, p0, le_refl _, le_refl _, pg, pv.symm⟩
  · rw [h]
    exact ⟨0, 0, _, le_refl _, le_refl _, q0, qg, qv.symm⟩

end AX191002916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  obtain ⟨_, pg, pv⟩ := AX191002916.point1 δ hδ
  obtain ⟨_, qg, qv⟩ := AX191002916.point2 δ hδ
  exact ⟨AX191002916.sInf_eq δ hδ, ⟨pg, pv⟩, ⟨qg, qv⟩⟩
