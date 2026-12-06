import Mathlib

/-!
# If every subgroup is normal, then ab = ba^k for some k

The question: if every subgroup of a group `G` is normal, show that for all `a, b` there is an integer `k` with `ab = baᵏ`. The cyclic subgroup `⟨a⟩` is normal, so `b⁻¹ab = aᵏ` for some `k`, i.e. `ab = baᵏ`.

Source: https://math.stackexchange.com/questions/1099984
-/

namespace OMA.S_mse_1099984

theorem main : ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ a b : G, ∃ k : ℤ, a * b = b * a ^ k := by
  sorry

end OMA.S_mse_1099984
