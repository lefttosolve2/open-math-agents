import OMAStatements.S_arxiv_2203_10025
import Mathlib

namespace OMA.S_arxiv_2203_10025

lemma solution_aux : ∀ (k u a : ℝ), 0 ≤ k → 0 ≤ u → 0 < a →
    1 / (1 + a) ≤ (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) ∧
    (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) ≤ (1 + a) ^ k / a := by
  intro k u a hk hu ha
  have h1au : 0 < 1 + a * u := by positivity
  have h1ua : 0 < 1 + (1 + u) * a := by positivity
  have h1a : 0 < 1 + a := by positivity
  have hE : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) =
      ((1 + u) / (1 + (1 + u) * a)) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub h1ua, Real.rpow_one, Real.div_rpow h1ua.le h1au.le]
    ring
  rw [hE]
  have hA_lo : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ h1a h1ua]
    nlinarith
  have hA_hi : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ h1ua ha]
    nlinarith
  have hB_lo : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ h1au]
    nlinarith
  have hB_hi : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ h1au]
    nlinarith [mul_nonneg (sq_nonneg a) hu]
  have hBk_lo : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
    Real.one_le_rpow hB_lo hk
  have hBk_hi : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by linarith) hB_hi hk
  constructor
  · calc 1 / (1 + a) = 1 / (1 + a) * 1 := by ring
      _ ≤ (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
        mul_le_mul hA_lo hBk_lo (by norm_num) (by positivity)
  · calc (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ (1 / a) * (1 + a) ^ k :=
          mul_le_mul hA_hi hBk_hi (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring

end OMA.S_arxiv_2203_10025

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := OMA.S_arxiv_2203_10025.solution_aux
