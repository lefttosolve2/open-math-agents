import OMAStatements.S_mse_1145283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1145283.main := by
  intro x hx
  apply irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hx) _ (by norm_num)
  rintro ⟨y, rfl⟩
  have h1 : y ^ 3 = 2 := by exact_mod_cast hx
  have h2 : Even (y ^ 3) := by
    rw [h1]
    exact ⟨1, by norm_num⟩
  rw [Int.even_pow] at h2
  obtain ⟨k, hk⟩ := h2.1
  subst hk
  have h3 : 8 * k ^ 3 = 2 := by linear_combination h1
  generalize k ^ 3 = t at h3
  omega
