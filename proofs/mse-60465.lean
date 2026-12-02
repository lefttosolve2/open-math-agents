import OMAStatements.S_mse_60465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_60465.main := by
  intro x
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le x]
  · have h : Int.floor (2 * x) < 2 * Int.floor x + 1 + 1 := Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one x])
    omega
