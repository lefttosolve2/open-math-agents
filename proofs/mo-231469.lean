import OMAStatements.S_mo_231469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have key : ∀ x : ℝ, (OMA.S_mo_231469.h x)^2 = 1/2 := by
    intro x
    unfold OMA.S_mo_231469.h
    split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hI : ∫ x in (0:ℝ)..1, (OMA.S_mo_231469.h x)^2 = 1/2 := by
    simp only [key]
    rw [intervalIntegral.integral_const]
    simp
  exact ⟨hI, by rw [hI]; norm_num⟩
