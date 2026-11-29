import Mathlib

namespace OMA.S_mo_450815

/-- Must a T₁ group with jointly continuous multiplication and a dense abelian
subgroup be abelian, without assuming continuity of inversion? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [T1Space G] [ContinuousMul G]
      (H : Subgroup G), Dense (H : Set G) →
      (∀ a b : H, a * b = b * a) → ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mo_450815
