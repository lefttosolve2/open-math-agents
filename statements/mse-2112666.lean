import Mathlib

/-!
# a^61 ≡ a (mod 1001) for every natural a

The question asks to show that `a^61 ≡ a (mod 1001)` for every `a ∈ ℕ`. Since `1001 = 7 · 11 · 13`, the congruence is checked modulo each prime and combined.

Source: https://math.stackexchange.com/questions/2112666
-/

namespace OMA.S_mse_2112666

theorem main : ∀ a : ℕ, a ^ 61 ≡ a [MOD 1001] := by
  sorry

end OMA.S_mse_2112666
