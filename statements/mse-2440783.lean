import Mathlib

/-!
# The inverse of g^n is (g^-1)^n

The question asks for a proof of `(g^n)^-1 = g^-n`, taking `g^-n` to mean `(g^-1)^n`.
Formalized here: `(g ^ n)⁻¹ = (g⁻¹) ^ n` for `g` in a group and `n : ℕ`.

Source: https://math.stackexchange.com/questions/2440783
-/

namespace OMA.S_mse_2440783

theorem main : ∀ (G : Type) [Group G] (g : G) (n : ℕ), (g ^ n)⁻¹ = (g⁻¹) ^ n := by
  sorry

end OMA.S_mse_2440783
