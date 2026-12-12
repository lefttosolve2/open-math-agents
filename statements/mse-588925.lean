import Mathlib

/-!
# Congruence is compatible with multiplication

The question asks whether `a ≡ a' (mod n)` and `b ≡ b' (mod n)` imply `ab ≡ a'b' (mod n)`.
Formalized here: for integers, that implication.

Source: https://math.stackexchange.com/questions/588925
-/

namespace OMA.S_mse_588925

theorem main : ∀ n a a' b b' : ℤ, a ≡ a' [ZMOD n] → b ≡ b' [ZMOD n] → a * b ≡ a' * b' [ZMOD n] := by
  sorry

end OMA.S_mse_588925
