import OMAStatements.S_mse_4643076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4643076.main := by
  refine ⟨⟨7, 7, 6, by norm_num, by norm_num⟩, ?_⟩
  rintro s ⟨a, b, c, h, rfl⟩
  have hz : ((a : ℤ) + b + c) = 20 := by exact_mod_cast h
  have hsq : ((a : ℤ) + b + c) ^ 2 = 400 := by rw [hz]; norm_num
  have h3 : 3 * ((a : ℤ) * b + a * c + b * c) ≤ 400 := by
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]
  have h3' : 3 * (a * b + a * c + b * c) ≤ 400 := by exact_mod_cast h3
  generalize a * b + a * c + b * c = q at h3' ⊢
  omega
