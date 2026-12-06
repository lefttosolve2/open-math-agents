import OMAStatements.S_mo_74053
import Mathlib

/-!
Proof that the L1 product distance `D` on `Fin 4 → ℝ` satisfies the metric axioms:
nonnegativity, symmetry, definiteness, and the triangle inequality.
-/

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold D
    have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
    have h1 : 0 ≤ dist (x 1) (y 1) := dist_nonneg
    have h2 : 0 ≤ dist (x 2) (y 2) := dist_nonneg
    have h3 : 0 ≤ dist (x 3) (y 3) := dist_nonneg
    linarith
  · intro x y
    unfold D
    rw [dist_comm (x 0) (y 0), dist_comm (x 1) (y 1),
        dist_comm (x 2) (y 2), dist_comm (x 3) (y 3)]
  · intro x y
    constructor
    · intro h
      unfold D at h
      have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
      have h1 : 0 ≤ dist (x 1) (y 1) := dist_nonneg
      have h2 : 0 ≤ dist (x 2) (y 2) := dist_nonneg
      have h3 : 0 ≤ dist (x 3) (y 3) := dist_nonneg
      have hd0 : x 0 = y 0 := dist_eq_zero.mp (by linarith)
      have hd1 : x 1 = y 1 := dist_eq_zero.mp (by linarith)
      have hd2 : x 2 = y 2 := dist_eq_zero.mp (by linarith)
      have hd3 : x 3 = y 3 := dist_eq_zero.mp (by linarith)
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      simp [D]
  · intro x y z
    unfold D
    have h0 : dist (x 0) (z 0) ≤ dist (x 0) (y 0) + dist (y 0) (z 0) := dist_triangle _ _ _
    have h1 : dist (x 1) (z 1) ≤ dist (x 1) (y 1) + dist (y 1) (z 1) := dist_triangle _ _ _
    have h2 : dist (x 2) (z 2) ≤ dist (x 2) (y 2) + dist (y 2) (z 2) := dist_triangle _ _ _
    have h3 : dist (x 3) (z 3) ≤ dist (x 3) (y 3) + dist (y 3) (z 3) := dist_triangle _ _ _
    linarith
