import OMAStatements.S_mse_878854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_878854.main := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · have e : ((2 * k : ℤ) : ℝ) / 2 = ((k : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, Int.floor_intCast, Int.ceil_intCast]
    ring
  · have h1 : ⌊((2 * k + 1 : ℤ) : ℝ) / 2⌋ = k := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have h2 : ⌈((2 * k + 1 : ℤ) : ℝ) / 2⌉ = k + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h1, h2]
    ring
