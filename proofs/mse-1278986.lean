import OMAStatements.S_mse_1278986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1278986.main := by
  intro a b x₁ x₂ p q r hne hb r1 r2 c1 c2 c3
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : (x₁ - x₂) * (x₁ + x₂ + a) = 0 := by linear_combination r1 - r2
  have hs : x₁ + x₂ + a = 0 := (mul_eq_zero.mp h1).resolve_left hd
  have h2 : (x₁ - x₂) * (x₁ + x₂ - 2 * p) = 0 := by linear_combination c1 - c2
  have hp : x₁ + x₂ - 2 * p = 0 := (mul_eq_zero.mp h2).resolve_left hd
  have h3 : b * (b + 1 - 2 * q) = 0 := by linear_combination (c3 - c1) + x₁ * hp + r1 - x₁ * hs
  have hq : b + 1 - 2 * q = 0 := (mul_eq_zero.mp h3).resolve_left hb
  linear_combination c3 + (1 - b) * hq
