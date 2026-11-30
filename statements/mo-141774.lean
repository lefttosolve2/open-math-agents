import Mathlib

/-!
Source: MathOverflow question mo-141774 (https://mathoverflow.net/questions/141774)

For a finite group `G`, let `P(G)` be the product of the orders of all elements of `G`.
Let `A = {P(G) | G a finite group}` and `B = {P(G) | G a finite abelian group}`.
The source states that `2^2009 ∉ B` (Putnam-style problem A5) and that `3, 5, 7 ∉ A`.
The open-ended question (characterizing `A` and `B`) has no precise claim, so only these
explicitly stated facts are formalized.

-- Credit: @max-otc
-/

namespace OMA.S_mo_141774

/-- The product of the orders of all elements of a finite group. -/
noncomputable def elementOrderProduct (G : Type) [Group G] [Fintype G] : ℕ :=
  ∏ x : G, orderOf x

/-- The set of products of element orders over finite groups. -/
def A : Set ℕ :=
  {n | ∃ (G : Type) (_ : Group G) (_ : Fintype G), elementOrderProduct G = n}

/-- The set of products of element orders over finite abelian groups. -/
def B : Set ℕ :=
  {n | ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G), elementOrderProduct G = n}

theorem main : (2 ^ 2009 ∉ B) ∧ (3 ∉ A) ∧ (5 ∉ A) ∧ (7 ∉ A) := by
  sorry

end OMA.S_mo_141774
