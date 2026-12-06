import Mathlib

/-!
# If |a| and |b| are coprime, then ⟨a⟩ ∩ ⟨b⟩ = {e}

The question: let `a` and `b` be elements of a group with `|a| = m`, `|b| = n` and `gcd(m, n) = 1`; show `⟨a⟩ ∩ ⟨b⟩ = {e}`. The orders are `orderOf a` and `orderOf b`. An element `x` of the intersection has order dividing both, so its order is `1` and `x = e`.

Source: https://math.stackexchange.com/questions/2550595
-/

namespace OMA.S_mse_2550595

theorem main : ∀ (G : Type) [Group G] (a b : G), Nat.Coprime (orderOf a) (orderOf b) → Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  sorry

end OMA.S_mse_2550595
