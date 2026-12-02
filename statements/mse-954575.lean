import Mathlib

/-!
# The order of a finite p-group is a power of p

The question asks for the most concise proof that the order of any finite `p`-group is a power of `p`.
Formalized here: for a prime `p` and a finite group `G` in which every element has `p`-power order, the cardinality of `G` is `p ^ n` for some natural number `n`.

Source: https://math.stackexchange.com/questions/954575
-/

namespace OMA.S_mse_954575

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], IsPGroup p G →
    ∃ n : ℕ, Nat.card G = p ^ n := by
  sorry

end OMA.S_mse_954575
