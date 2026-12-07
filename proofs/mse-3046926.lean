import OMAStatements.S_mse_3046926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3046926.main := by
  intro x y
  have h1 : ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ := Int.le_floor_add x y
  have h2 : ⌊x + y⌋ < ⌊x⌋ + ⌊y⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  omega
