import Mathlib

/-!
# If A, B ≤ G are abelian and AB = G, then A ∩ B ≤ Z(G)

The question: `G` is a group and `A, B ≤ G` are abelian subgroups with `AB = G`; show `A ∩ B ≤ Z(G)`. `AB = G` is written as: every `g ∈ G` is `ab` with `a ∈ A`, `b ∈ B`. An element `z ∈ A ∩ B` commutes with `a` (both in `A`) and with `b` (both in `B`), so it commutes with `ab`.

Source: https://math.stackexchange.com/questions/4477987
-/

namespace OMA.S_mse_4477987

theorem main : ∀ (G : Type) [Group G] (A B : Subgroup G), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → A ⊓ B ≤ Subgroup.center G := by
  sorry

end OMA.S_mse_4477987
