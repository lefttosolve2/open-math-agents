import OMAStatements.S_mo_454369
import Mathlib

open OMA.S_mo_454369

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr : 0 < 12 * Real.sqrt 2 - 16 := by nlinarith
  have hs : (Real.sqrt (12 * Real.sqrt 2 - 16))^2 = 12 * Real.sqrt 2 - 16 :=
    Real.sq_sqrt (le_of_lt hr)
  have ht : 0 < Real.sqrt (12 * Real.sqrt 2 - 16) := Real.sqrt_pos.2 hr
  have hroot : root^2 = Real.sqrt (12 * Real.sqrt 2 - 16) := by
    exact Real.sq_sqrt (le_of_lt ht)
  have h4 : root^4 = 12 * Real.sqrt 2 - 16 := by
    calc
      root^4 = (root^2)^2 := by ring
      _ = (Real.sqrt (12 * Real.sqrt 2 - 16))^2 := by rw [hroot]
      _ = 12 * Real.sqrt 2 - 16 := hs
  have h8 : root^8 = (12 * Real.sqrt 2 - 16)^2 := by
    calc
      root^8 = (root^4)^2 := by ring
      _ = (12 * Real.sqrt 2 - 16)^2 := by rw [h4]
  constructor
  · exact Real.sqrt_pos.2 ht
  · rw [h8, h4]
    nlinarith [h2]