import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Number of elements in the spectrum of a finite simple group

Source: https://mathoverflow.net/questions/278200 (Timm von Puttkamer)
Credit: @flash631

The source also asks for a proof that applies to all finite simple groups of Lie type without
handling the families separately. This is a question about the proof of the bound stated here.
-/

namespace OMA.S_mo_278200

/-- The spectrum of a finite group is the set of its element orders. -/
def spectrum (G : Type*) [Group G] : Set ℕ :=
  Set.range (orderOf : G → ℕ)

/-- The element orders with no proper multiple in the spectrum. -/
def maximalOrders (G : Type*) [Group G] : Set ℕ :=
  {n ∈ spectrum G | ∀ m ∈ spectrum G, n ∣ m → m = n}

/-- A finite nonabelian simple group has at least three distinct maximal element orders. -/
theorem main :
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G],
      (∃ x y : G, x * y ≠ y * x) → 3 ≤ (maximalOrders G).ncard := by
  sorry

end OMA.S_mo_278200
