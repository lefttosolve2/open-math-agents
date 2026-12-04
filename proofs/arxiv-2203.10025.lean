import OMAStatements.S_arxiv_2203_10025

namespace OMA.P_arxiv_2203_10025

open OMA.S_arxiv_2203_10025

theorem solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have h1au : 0 < 1 + a * u := by positivity
  have h1a : 0 < 1 + a := by positivity
  have h1ua : 0 < 1 + (1 + u) * a := by positivity
  have hrew : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) =
      ((1 + u) / (1 + (1 + u) * a)) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.div_rpow h1ua.le h1au.le, Real.rpow_sub h1ua, Real.rpow_one]
    field_simp
  rw [hrew]
  have hf1_low : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ h1a h1ua]
    nlinarith
  have hf1_high : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ h1ua ha]
    nlinarith
  have hratio_low : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [one_le_div h1au]
    linarith
  have hratio_high : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ h1au]
    have hsq : 0 ≤ a ^ 2 * u := by positivity
    nlinarith
  have hf2_low : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
    Real.one_le_rpow hratio_low hk
  have hf2_high : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by positivity) hratio_high hk
  constructor
  · calc 1 / (1 + a) = (1 / (1 + a)) * 1 := (mul_one _).symm
      _ ≤ ((1 + u) / (1 + (1 + u) * a)) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k :=
          mul_le_mul hf1_low hf2_low zero_le_one (by positivity)
  · calc ((1 + u) / (1 + (1 + u) * a)) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k
        ≤ (1 / a) * (1 + a) ^ k :=
          mul_le_mul hf1_high hf2_high (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring

end OMA.P_arxiv_2203_10025

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main :=
  OMA.P_arxiv_2203_10025.solution
