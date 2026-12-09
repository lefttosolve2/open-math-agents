import Mathlib

open Polynomial

theorem main : minpoly ℚ (‖(1 + ((2 + Real.sqrt 2 : ℝ) : ℂ) * Complex.I)‖) = (X^4 - C 14 * X^2 + C 17 : ℚ[X]) := by sorry