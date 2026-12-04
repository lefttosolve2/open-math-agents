import OMAStatements.S_mo_231469
import Mathlib

open OMA.S_mo_231469


theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : ∀ x, (h x)^2 = 1/2 := by
    intro x; unfold h; split_ifs <;> simp only [neg_sq, div_pow, one_pow, h2]
  have hi : (∫ x in (0 : ℝ)..1, (h x)^2) = 1/2 := by simp_rw [hh]; norm_num
  exact ⟨hi, by rw [hi]; norm_num⟩
