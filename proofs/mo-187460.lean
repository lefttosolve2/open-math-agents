import OMAStatements.S_mo_187460
import Mathlib

open scoped Interval

 theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  constructor
  · ring
  · intro h
    have hint : (∫ x in (0 : ℝ)..L, (1 : ℝ)^2) = L := by
      simp
    rw [hint] at h
    nlinarith
