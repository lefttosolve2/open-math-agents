import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hp : 0 < 1 + a * u := by positivity
  have hs : 0 < 1 + (1 + u) * a := by positivity
  have hE : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1)
      = (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hs.ne', Real.div_rpow hs.le hp.le]
    have h1 : 0 < (1 + a * u) ^ k := Real.rpow_pos_of_pos hp k
    have h2 : 0 < (1 + (1 + u) * a) ^ k := Real.rpow_pos_of_pos hs k
    field_simp
  rw [hE]
  have hq1 : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ hp]; nlinarith
  have hq2 : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ hp]; nlinarith [mul_nonneg ha.le hu, mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hk1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k := Real.one_le_rpow hq1 hk
  have hk2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by linarith) hq2 hk
  have hr1 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by linarith) hs]; nlinarith [mul_nonneg ha.le hu]
  have hr2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hs ha]; nlinarith
  have hr0 : 0 ≤ (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · calc 1 / (1 + a) = 1 / (1 + a) * 1 := by ring
      _ ≤ (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
        mul_le_mul hr1 hk1 (by norm_num) hr0
  · calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ 1 / a * (1 + a) ^ k := mul_le_mul hr2 hk2 (by linarith) (by positivity)
      _ = (1 + a) ^ k / a := by ring
