import OMAStatements.S_mo_128985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h := dist_nonneg (x := x) (y := y)
    linarith
  · intro x y
    rw [dist_comm]
  · intro x y z
    have h := dist_triangle x y z
    linarith
  · intro x
    simp
