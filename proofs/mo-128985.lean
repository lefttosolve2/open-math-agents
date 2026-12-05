import OMAStatements.S_mo_128985
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  constructor
  · intro x y
    linarith [dist_nonneg (x := x) (y := y)]
  constructor
  · intro x y
    rw [dist_comm]
  constructor
  · intro x y z
    have h := dist_triangle x y z
    linarith
  · intro x
    rw [dist_self, zero_add]
