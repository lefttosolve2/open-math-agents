import Mathlib

/-!
# (n − 2)! ≡ 1 (mod n) ⟹ n is prime

The question: show that a number `n` is prime if `(n − 2)! ≡ 1 (mod n)`. Stated for `n ≥ 2`; the proof turns the hypothesis into `(n − 1)! ≡ −1 (mod n)` and uses the converse of Wilson's theorem.

Source: https://math.stackexchange.com/questions/2124719
-/

namespace OMA.S_mse_2124719

theorem main : ∀ n : ℕ, 2 ≤ n → Nat.factorial (n - 2) ≡ 1 [MOD n] → n.Prime := by
  sorry

end OMA.S_mse_2124719
