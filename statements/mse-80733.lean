import Mathlib

/-!
# If a has order n and a^k = e then n divides k

The question asks for a proof that if `a` has order `n` in a group and `a^k = e`, then `n` divides `k`.
Formalized here: for an element `a` of a group with `orderOf a = n` and a natural number `k` with `a ^ k = 1`, `n ∣ k`.

Source: https://math.stackexchange.com/questions/80733
-/

namespace OMA.S_mse_80733

theorem main : ∀ (G : Type) [Group G] (a : G) (n k : ℕ), orderOf a = n → a ^ k = 1 → n ∣ k := by
  sorry

end OMA.S_mse_80733
