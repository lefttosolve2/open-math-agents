import OMAStatements.S_mo_74053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_74053.D
    have h0 := dist_nonneg (x := x 0) (y := y 0)
    have h1 := dist_nonneg (x := x 1) (y := y 1)
    have h2 := dist_nonneg (x := x 2) (y := y 2)
    have h3 := dist_nonneg (x := x 3) (y := y 3)
    linarith
  · intro x y
    unfold OMA.S_mo_74053.D
    rw [dist_comm (x 0) (y 0), dist_comm (x 1) (y 1), dist_comm (x 2) (y 2),
      dist_comm (x 3) (y 3)]
  · intro x y
    constructor
    · intro h
      unfold OMA.S_mo_74053.D at h
      have h0 := dist_nonneg (x := x 0) (y := y 0)
      have h1 := dist_nonneg (x := x 1) (y := y 1)
      have h2 := dist_nonneg (x := x 2) (y := y 2)
      have h3 := dist_nonneg (x := x 3) (y := y 3)
      have e0 : x 0 = y 0 := dist_eq_zero.mp (by linarith)
      have e1 : x 1 = y 1 := dist_eq_zero.mp (by linarith)
      have e2 : x 2 = y 2 := dist_eq_zero.mp (by linarith)
      have e3 : x 3 = y 3 := dist_eq_zero.mp (by linarith)
      funext i
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact e3
    · rintro rfl
      simp [OMA.S_mo_74053.D]
  · intro x y z
    unfold OMA.S_mo_74053.D
    linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
      dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]
