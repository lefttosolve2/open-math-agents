import Mathlib

/-!
# Odd coprime u > v with u − v ∣ u + v force u − v = 2

The question asks: for odd coprime naturals `u > v` with `u − v ∣ u + v`, is it possible that `u − v > 2`? It is not.
Formalized here as: under these hypotheses `u − v = 2`.

Source: https://math.stackexchange.com/questions/3848929
-/

namespace OMA.S_mse_3848929

theorem main : ∀ u v : ℕ, Odd u → Odd v → Nat.Coprime u v → v < u → (u - v) ∣ (u + v) → u - v = 2 := by
  sorry

end OMA.S_mse_3848929
