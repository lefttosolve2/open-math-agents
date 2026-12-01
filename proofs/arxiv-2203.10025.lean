import OMAStatements.S_arxiv_2203_10025
import Mathlib

open OMA.S_arxiv_2203_10025

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hP : 0 < 1 + a * u := by positivity
  have hQ : 0 < 1 + (1 + u) * a := by positivity
  have e : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) =
      (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hQ.ne', Real.div_rpow hQ.le hP.le]
    have : 0 < (1 + a * u) ^ k := Real.rpow_pos_of_pos hP k
    field_simp
  rw [e]
  have hR1 : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ hP]; nlinarith
  have hR2 : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ hP]; nlinarith [mul_nonneg ha.le hu, mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hp1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k := Real.one_le_rpow hR1 hk
  have hp2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by linarith) hR2 hk
  have hF1 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by linarith) hQ]; nlinarith
  have hF2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hQ ha]; nlinarith
  have hF0 : 0 ≤ (1 + u) / (1 + (1 + u) * a) := by positivity
  constructor
  · calc 1 / (1 + a) = 1 / (1 + a) * 1 := by ring
      _ ≤ (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
        mul_le_mul hF1 hp1 zero_le_one hF0
  · calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ 1 / a * (1 + a) ^ k := mul_le_mul hF2 hp2 (by linarith) (by positivity)
      _ = (1 + a) ^ k / a := by ring
