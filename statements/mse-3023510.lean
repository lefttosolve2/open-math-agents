import Mathlib

/-!
# An odd prime p with x - 2 dividing x^4 + x^3 + 3x^2 + x + 1 in Z_p[x]

The question asks for an odd prime `p` such that `x - 2` divides `x^4 + x^3 + 3x^2 + x + 1` in
`ℤ_p[x]`. The value at `2` is `39 = 3 · 13`, so `p = 13` (or `3`) works. Formalized here as an
existence statement.

Source: https://math.stackexchange.com/questions/3023510
-/

namespace OMA.S_mse_3023510

theorem main : ∃ p : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧
    (Polynomial.X - Polynomial.C (2 : ZMod p)) ∣
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod p)) := by
  sorry

end OMA.S_mse_3023510
