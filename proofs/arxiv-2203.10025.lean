import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  set A : ℝ := 1 + a * u with hA
  set B : ℝ := 1 + (1 + u) * a with hB
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hAB : A ≤ B := by rw [hA, hB]; nlinarith
  have hBA : B / A ≤ 1 + a := by
    rw [div_le_iff₀ hA0, hA, hB]
    nlinarith [mul_nonneg ha.le hu, mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hr1 : 1 ≤ B / A := by rw [le_div_iff₀ hA0]; linarith
  have key : (1 + u) / A ^ k * B ^ (k - 1) = (1 + u) / B * (B / A) ^ k := by
    rw [Real.rpow_sub_one hB0.ne', Real.div_rpow hB0.le hA0.le]
    field_simp
  rw [key]
  have hpow1 : 1 ≤ (B / A) ^ k := Real.one_le_rpow hr1 hk
  have hpow2 : (B / A) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by positivity) hBA hk
  have hq0 : 0 < (1 + u) / B := by positivity
  constructor
  · have h1 : 1 / (1 + a) ≤ (1 + u) / B := by
      rw [div_le_div_iff₀ (by positivity) hB0, hB]
      nlinarith
    calc 1 / (1 + a) ≤ (1 + u) / B := h1
      _ = (1 + u) / B * 1 := by ring
      _ ≤ (1 + u) / B * (B / A) ^ k := mul_le_mul_of_nonneg_left hpow1 hq0.le
  · have h2 : (1 + u) / B ≤ 1 / a := by
      rw [div_le_div_iff₀ hB0 ha, hB]
      nlinarith
    calc (1 + u) / B * (B / A) ^ k ≤ (1 / a) * (1 + a) ^ k :=
          mul_le_mul h2 hpow2 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring
