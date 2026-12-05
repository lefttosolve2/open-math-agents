import OMAStatements.S_mo_233902
import Mathlib

open OMA.S_mo_233902


theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  have hm1 := min_le_left w v
  have hm2 := min_le_right w v
  have hm0 : 0 ≤ min w v := le_min hw hv
  refine ⟨?_, ?_, ?_⟩
  · have htri : y - x ≤ |t-x| + |t-y| := by
      rcases abs_cases (t-x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases (t-y) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
    have a1 : min w v * |t-x| ≤ w * |t-x| := mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
    have a2 : min w v * |t-y| ≤ v * |t-y| := mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left htri hm0]
  · intro h; rw [min_eq_right h, sub_self, abs_zero, abs_of_nonpos (by linarith)]; ring
  · intro h; rw [min_eq_left h, sub_self, abs_zero, abs_of_nonneg (by linarith)]; ring
