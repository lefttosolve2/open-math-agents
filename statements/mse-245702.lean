import Mathlib

/-!
# A composite number coprime to n below n

The question asks to prove that for every n > 30 there is a natural number m with 1 < m ≤ n, gcd(n, m) = 1 and m not prime.
Formalized here: for every natural number n > 30 there is m with 1 < m ≤ n, gcd(n, m) = 1 and m not prime.

Source: https://math.stackexchange.com/questions/245702
-/

namespace OMA.S_mse_245702

theorem main : ∀ n : ℕ, 30 < n → ∃ m : ℕ, 1 < m ∧ m ≤ n ∧ Nat.gcd n m = 1 ∧ ¬ m.Prime := by
  sorry

end OMA.S_mse_245702
