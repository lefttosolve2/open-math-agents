import OMAStatements.S_mse_2295950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2295950.main := by
  constructor
  · refine ⟨⟨0, 0, 0, 0, 0, 12, by norm_num⟩, ?_⟩
    rintro s ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, _, rfl⟩
    positivity
  · refine ⟨⟨6, 6, 0, 0, 0, 0, by norm_num⟩, ?_⟩
    rintro s ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, hs, rfl⟩
    have hs2 : (a + b + c + d + e + f) ^ 2 = 144 := by rw [hs]; norm_num
    nlinarith [mul_nonneg ha hd, mul_nonneg hc hf, mul_nonneg he hb, sq_nonneg (a + c + e - b - d - f)]
