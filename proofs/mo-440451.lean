import OMAStatements.S_mo_440451
import Mathlib

/-!
Distinct integers differ by at least 1 in absolute value, which exceeds 1/2; and consecutive
integers differ by exactly 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · have h1 : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
    have h2 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast h1
    linarith
  · rw [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one]
