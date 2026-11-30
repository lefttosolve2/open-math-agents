import Mathlib

/-!
# Paradoxical decompositions in extensions

Claim: if a group `G` has a paradoxical decomposition and `N` is a normal
subgroup of `G`, then either `G / N` or `N` has a paradoxical decomposition.

A group `G` has a paradoxical decomposition if there are pairwise disjoint
subsets `A₁, …, Aₙ, B₁, …, Bₘ` of `G` and elements `g₁, …, gₙ, h₁, …, hₘ` of `G`
such that `G = ⋃ gᵢ Aᵢ = ⋃ hⱼ Bⱼ` (`G` acting on itself by left multiplication).

Source: https://mathoverflow.net/questions/142302

-- Credit: @max-otc
-/

namespace OMA.S_mo_142302

/-- `G` has a paradoxical decomposition (for the action on itself by left translation). -/
def HasParadoxicalDecomposition (G : Type*) [Group G] : Prop :=
  ∃ (n m : ℕ) (A : Fin n → Set G) (B : Fin m → Set G) (g : Fin n → G) (h : Fin m → G),
    (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧
    (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧
    (∀ i j, Disjoint (A i) (B j)) ∧
    (⋃ i, (fun x => g i * x) '' A i) = Set.univ ∧
    (⋃ j, (fun x => h j * x) '' B j) = Set.univ

theorem main :
    ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      HasParadoxicalDecomposition G →
        (HasParadoxicalDecomposition (G ⧸ N) ∨ HasParadoxicalDecomposition N) := by
  sorry

end OMA.S_mo_142302
