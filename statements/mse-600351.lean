import Mathlib

/-!
# x^p + a factors into linear factors over Z_p

The question asks to show that for prime `p` and `a ∈ ℤ_p`, `x^p + a` factors into linear factors in `ℤ_p[x]`.
Formalized here: `X ^ p + C a = (X + C a) ^ p` in `(ZMod p)[X]`, a product of `p` linear factors.

Source: https://math.stackexchange.com/questions/600351
-/

namespace OMA.S_mse_600351

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), (Polynomial.X + Polynomial.C a) ^ p = Polynomial.X ^ p + Polynomial.C a := by
  sorry

end OMA.S_mse_600351
