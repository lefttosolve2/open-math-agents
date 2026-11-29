import Mathlib

/-!
# Centerless overgroups without new prime orders

Source: https://mathoverflow.net/questions/324538

Question (MathOverflow 324538). Suppose `G` is a group. Is `G` a subgroup of some group `H`
such that `H` is centerless and, whenever `h ∈ H` has prime order `p`, there is also some
`g ∈ G` of order `p`? In other words, does every group embed in a centerless group without
introducing an element of a new prime order?

`main` states the answer: yes. For every group `G` there is a group `H` (in the same universe)
with an injective homomorphism `G →* H` such that the center of `H` is trivial and every prime
that occurs as the order of an element of `H` occurs as the order of an element of `G`.
-/

universe u

namespace OMA.S_mo_324538

/-- Every group embeds in a centerless group with no elements of new prime order. -/
theorem main :
    ∀ (G : Type u) [Group G], ∃ (H : Type u) (_ : Group H) (ι : G →* H),
      Function.Injective ι ∧ Subgroup.center H = ⊥ ∧
      ∀ (h : H) (p : ℕ), p.Prime → orderOf h = p → ∃ g : G, orderOf g = p := by
  sorry

end OMA.S_mo_324538
