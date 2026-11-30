-- Adapted from lefttosolve2/open-math-agents#118090 (Apache-2.0); modified.
import OMAStatements.S_mo_294241
import Mathlib

open OMA.S_mo_294241 Finset

theorem OMA.solution : type_of% @OMA.S_mo_294241.main := by
  intro a b c u v x y t ht h1 h2
  constructor
  · have : u*(t*x) + v*(t*y) = t * (u*x + v*y) := by ring
    rw [this]
    exact mul_nonneg ht h1
  · have : a*(t*x)^2 + b*(t*x)*(t*y) + c*(t*y)^2 = t^2 * (a*x^2 + b*x*y + c*y^2) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg t) h2
