import Mathlib

/-!
# An element of every automorphism fixed subgroup
For an internal direct product of two cyclic groups of distinct power-of-two orders,
the involution in the larger cyclic factor belongs to every automorphism fixed subgroup.
Source: https://mathoverflow.net/questions/175738
-/

namespace OMA.S_mo_175738

theorem main :
    ∀ (G : Type) [CommGroup G] (a₁ a₂ : G) (k₁ k₂ : ℕ),
      k₂ < k₁ →
      orderOf a₁ = 2 ^ k₁ →
      orderOf a₂ = 2 ^ k₂ →
      Disjoint (Subgroup.zpowers a₁) (Subgroup.zpowers a₂) →
      (∀ g : G, ∃ i j : ℕ, g = a₁ ^ i * a₂ ^ j) →
      ∀ H : Subgroup G, (∃ φ : G ≃* G, ∀ g : G, g ∈ H ↔ φ g = g) →
      a₁ ^ (2 ^ (k₁ - 1)) ∈ H := by sorry

end OMA.S_mo_175738
