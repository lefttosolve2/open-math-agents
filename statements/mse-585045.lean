import Mathlib

/-!
# If phi(ap) = phi(a) phi(p) with p prime then p does not divide a

The question asks whether `φ(ap) = φ(a)φ(p)` for a prime `p` forces `p` not to divide `a`.
Formalized here: for a positive natural number `a` and a prime `p` with `φ (a * p) = φ a * φ p`, `¬ p ∣ a`.

Source: https://math.stackexchange.com/questions/585045
-/

namespace OMA.S_mse_585045

theorem main : ∀ a p : ℕ, 0 < a → p.Prime → Nat.totient (a * p) = Nat.totient a * Nat.totient p → ¬ p ∣ a := by
  sorry

end OMA.S_mse_585045
