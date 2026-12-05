import Mathlib

/-!
# If a³b = ba³ and a has order 7, then ab = ba

The question: if `a³b = ba³` and `a` has order `7`, show that `ab = ba`. The proof writes `a = a^15 = (a³)^5`, which commutes with `b`.

Source: https://math.stackexchange.com/questions/206263
-/

namespace OMA.S_mse_206263

theorem main : ∀ (G : Type*) [Group G] (a b : G), a ^ 3 * b = b * a ^ 3 → orderOf a = 7 → a * b = b * a := by
  sorry

end OMA.S_mse_206263
