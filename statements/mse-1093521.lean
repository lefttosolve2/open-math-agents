import Mathlib

/-!
# A prime followed by its reversal is never prime

The question: take a prime, append its decimal reversal (`37 ↦ 3773`, `523 ↦ 523325`); why is the result always composite? The digits of the result form an even-length palindrome, so it is divisible by `11`, and it is at least `10p ≥ 20`. In the statement `Nat.digits 10 p` lists digits least significant first, so `(digits p).reverse ++ digits p` is the digit list of `p` followed by its reversal.

Source: https://math.stackexchange.com/questions/1093521
-/

namespace OMA.S_mse_1093521

theorem main : ∀ p : ℕ, p.Prime → ¬ (Nat.ofDigits 10 ((Nat.digits 10 p).reverse ++ Nat.digits 10 p)).Prime := by
  sorry

end OMA.S_mse_1093521
