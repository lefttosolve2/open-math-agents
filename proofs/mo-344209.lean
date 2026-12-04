import OMAStatements.S_mo_344209
import Mathlib

open OMA.S_mo_344209


theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, fun u hu => ?_⟩
  · have e : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by ring
    rw [e, sq_eq_sq_iff_eq_or_eq_neg]
  · constructor
    · intro h
      have : (u ^ 2 - 1) * u = 0 := by linear_combination h / 2
      rcases mul_eq_zero.1 this with h1 | h1
      · have : (u - 1) * (u + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.1 this with h2 | h2
        · right; left; linear_combination h2
        · right; right; linear_combination h2
      · left; exact h1
    · rintro (rfl | rfl | rfl) <;> ring
  · rcases hu with rfl | rfl | rfl <;> norm_num
