import OMAStatements.S_mo_74053
import Mathlib

open OMA.S_mo_74053

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  constructor
  · intro x y
    unfold D
    positivity
  constructor
  · intro x y
    unfold D
    rw [dist_comm (x 0) (y 0), dist_comm (x 1) (y 1),
      dist_comm (x 2) (y 2), dist_comm (x 3) (y 3)]
  constructor
  · intro x y
    constructor
    · intro h
      have h0 : dist (x 0) (y 0) = 0 := by
        have hnon : 0 ≤ dist (x 1) (y 1) + dist (x 2) (y 2) + dist (x 3) (y 3) := by positivity
        have h0non : 0 ≤ dist (x 0) (y 0) := dist_nonneg
        dsimp [D] at *
        grind
      have h1 : dist (x 1) (y 1) = 0 := by
        have hnon : 0 ≤ dist (x 0) (y 0) + dist (x 2) (y 2) + dist (x 3) (y 3) := by positivity
        have h1non : 0 ≤ dist (x 1) (y 1) := dist_nonneg
        dsimp [D] at *
        grind
      have h2 : dist (x 2) (y 2) = 0 := by
        have hnon : 0 ≤ dist (x 0) (y 0) + dist (x 1) (y 1) + dist (x 3) (y 3) := by positivity
        have h2non : 0 ≤ dist (x 2) (y 2) := dist_nonneg
        dsimp [D] at *
        grind
      have h3 : dist (x 3) (y 3) = 0 := by
        have hnon : 0 ≤ dist (x 0) (y 0) + dist (x 1) (y 1) + dist (x 2) (y 2) := by positivity
        have h3non : 0 ≤ dist (x 3) (y 3) := dist_nonneg
        simp_all [D, h2, h1, h0, h]
      funext i
      fin_cases i <;> simp_all [dist_eq_zero]
    · intro h
      simp [h]
      simp_all [D, h]
  · intro x y z
    unfold D
    have h0 := dist_triangle (x 0) (y 0) (z 0)
    have h1 := dist_triangle (x 1) (y 1) (z 1)
    have h2 := dist_triangle (x 2) (y 2) (z 2)
    have h3 := dist_triangle (x 3) (y 3) (z 3)
    linarith
