import Mathlib

/-!
# gcd(a,b)=gcd(c,b)=1 iff gcd(ac,b)=1

The question asks: whether `(a,b)=(c,b)=1 ⇔ (ac,b)=1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2317332
-/

namespace OMA.S_mse_2317332

theorem main : ∀ a b c : ℕ, (Nat.gcd a b = 1 ∧ Nat.gcd c b = 1) ↔ Nat.gcd (a * c) b = 1 := by
  sorry

end OMA.S_mse_2317332
