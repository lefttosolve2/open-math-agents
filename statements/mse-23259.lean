import Mathlib

/-!
# |u × v|² = |u|²|v|² − (u·v)², so for unit u, v the cross product is a unit vector exactly when u ⊥ v

The question: is the cross product of two unit vectors a unit vector, and in general what is the magnitude of the cross product? Stated for `u, v ∈ ℝ³`: `|u × v|² = |u|²|v|² − (u · v)²` (Lagrange's identity), and for unit vectors `u × v` is a unit vector exactly when `u · v = 0`. Squared lengths are written as dot products.

Source: https://math.stackexchange.com/questions/23259
-/

namespace OMA.S_mse_23259

theorem main : (∀ u v : Fin 3 → ℝ, dotProduct (crossProduct u v) (crossProduct u v) = dotProduct u u * dotProduct v v - dotProduct u v ^ 2) ∧ ∀ u v : Fin 3 → ℝ, dotProduct u u = 1 → dotProduct v v = 1 → (dotProduct (crossProduct u v) (crossProduct u v) = 1 ↔ dotProduct u v = 0) := by
  sorry

end OMA.S_mse_23259
