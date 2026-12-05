import Mathlib

/-!
# a R b iff a² ≡ b² (mod 7) has 4 equivalence classes on ℤ

The question asks into how many equivalence classes the relation `R = {(a, b) ∈ ℤ × ℤ | a² ≡ b² (mod 7)}` partitions `ℤ`.
Formalized here for any setoid on `ℤ` whose relation is `a² ≡ b² (mod 7)`: its quotient has exactly `4` elements.

Source: https://math.stackexchange.com/questions/1418951
-/

namespace OMA.S_mse_1418951

theorem main : ∀ s : Setoid ℤ, (∀ a b : ℤ, s.r a b ↔ a ^ 2 ≡ b ^ 2 [ZMOD 7]) → Nat.card (Quotient s) = 4 := by
  sorry

end OMA.S_mse_1418951
