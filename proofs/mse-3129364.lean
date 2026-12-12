import OMAStatements.S_mse_3129364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3129364.main := by
  intro a
  have h1 := Int.floor_le a
  have h2 := Int.lt_floor_add_one a
  by_cases h : a < (⌊a⌋ : ℝ) + 1 / 2
  · have e1 : ⌊a + 1 / 2⌋ = ⌊a⌋ := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    have e2 : ⌊2 * a⌋ = 2 * ⌊a⌋ := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, e2]; ring
  · push_neg at h
    have e1 : ⌊a + 1 / 2⌋ = ⌊a⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have e2 : ⌊2 * a⌋ = 2 * ⌊a⌋ + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [e1, e2]; ring
