import Mathlib

/-!
# A group of order 21 with one subgroup of order 3 and one of order 7 is cyclic

The question: if `|G| = 21` and `G` has only one subgroup of order `3` and only one of order `7`, show that `G` is cyclic. By Cauchy there are `a` of order `3` and `b` of order `7`; uniqueness makes `⟨a⟩` and `⟨b⟩` closed under conjugation, so `aba⁻¹b⁻¹` lies in both and is `1`. Then `a, b` commute and `ab` has order `21`.

Source: https://math.stackexchange.com/questions/154709
-/

namespace OMA.S_mse_154709

theorem main : ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 21 → (∀ H K : Subgroup G, Nat.card H = 3 → Nat.card K = 3 → H = K) → (∀ H K : Subgroup G, Nat.card H = 7 → Nat.card K = 7 → H = K) → IsCyclic G := by
  sorry

end OMA.S_mse_154709
