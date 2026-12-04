import OMAStatements.S_mo_335417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by rw [Int.cast_abs]⟩, ?_⟩
  intro h
  have h2 : ((3 * |D| : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : 3 * |D| = 2 := by exact_mod_cast h2
  omega
