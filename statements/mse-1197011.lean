import Mathlib

/-!
# p divides binom(p, i) for 0 < i < p

The question asks for a proof that a prime `p` divides `C(p, i)` for `0 < i < p`.
Formalized here: for a prime `p` and natural `i` with `0 < i < p`, `p ∣ p.choose i`.

Source: https://math.stackexchange.com/questions/1197011
-/

namespace OMA.S_mse_1197011

theorem main : ∀ p i : ℕ, p.Prime → 0 < i → i < p → p ∣ Nat.choose p i := by
  sorry

end OMA.S_mse_1197011
