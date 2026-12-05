import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hA : 0 < 1 + a * u := by positivity
  have hB : 0 < 1 + (1 + u) * a := by positivity
  have hAk : 0 < (1 + a * u) ^ k := Real.rpow_pos_of_pos hA k
  have hr1 : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ hA]; nlinarith
  have hr2 : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ hA]; nlinarith [mul_nonneg ha.le hu, mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hrk1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k := Real.one_le_rpow hr1 hk
  have hrk2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by positivity) hr2 hk
  have key : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1)
      = (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hB.ne', Real.div_rpow hB.le hA.le]
    field_simp
  rw [key]
  have hg1 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by positivity) hB]; nlinarith [mul_nonneg ha.le hu]
  have hg2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hB ha]; nlinarith
  have hg0 : 0 ≤ (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · calc 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) * 1 := by rw [mul_one]; exact hg1
      _ ≤ _ := mul_le_mul_of_nonneg_left hrk1 hg0
  · calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ 1 / a * (1 + a) ^ k := mul_le_mul hg2 hrk2 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring
