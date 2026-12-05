import Mathlib

/-!
# gcd(a/c, b/c) = gcd(a,b)/c when c divides a and b

The question asks to show that if `c ∣ a`, `c ∣ b` and `d = gcd(a, b)`, then `gcd(a/c, b/c) = d/c`.
Formalized here: for natural numbers `a b c` with `c ∣ a` and `c ∣ b`, `Nat.gcd (a / c) (b / c) = Nat.gcd a b / c`.

Source: https://math.stackexchange.com/questions/2630685
-/

namespace OMA.S_mse_2630685

theorem main : ∀ a b c : ℕ, c ∣ a → c ∣ b → Nat.gcd (a / c) (b / c) = Nat.gcd a b / c := by
  sorry

end OMA.S_mse_2630685
