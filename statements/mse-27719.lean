import Mathlib

/-!
# gcd(0, a) = a for positive a

The question asks what `gcd(0, a)` is for a positive integer `a`.
Formalized here: for every natural number `a > 0`, `Nat.gcd 0 a = a`.

Source: https://math.stackexchange.com/questions/27719
-/

namespace OMA.S_mse_27719

theorem main : ∀ a : ℕ, 0 < a → Nat.gcd 0 a = a := by
  sorry

end OMA.S_mse_27719
