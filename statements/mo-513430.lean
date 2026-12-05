import Mathlib

/-!
# How to combine the proofs that Cat, Top, Met etc. are not regular?

Source: https://mathoverflow.net/questions/513430
Credit: @qitanda

Martin Brandenburg asks for a common necessary property of regular categories
which fails on the endpoint inclusion in his seven examples. We give the
property using a separator G. For a regular epi p, if over each G-probe of j
there is at most one lift, then the map j itself lifts uniquely. The hypothesis
only tests uniqueness, and is allowed to hold on an empty fibre.

In Pos and PreOrd take G to be a point. Identifying the inner objects of the
two disjoint chains gives the quotient chain, while its endpoint comparison
cannot lift. The same argument works for their finite Alexandrov spaces in Top
(a map out of one is continuous exactly when it preserves specialization).
In Cat test with the walking arrow. Each endpoint identity lifts uniquely and
the composite has no lift into the disjoint union of the two arrows. A functor
out of this quotient is determined by the two composable arrows.

In Met, extended Met and pseudo-Met the point is a separator. Identifying 1
and 2 in the four-point unit path gives the three-point unit path as coequalizer:
any nonexpansive map identifying the middle pair descends by the triangle
inequality. The two endpoints have unique preimages, but their distance would
have to increase from 2 to 3 in a lift.
-/

open CategoryTheory

universe u v

namespace OMA.S_mo_513430

theorem main : ∀ (C : Type u) [Category.{v} C] [Regular C] {G A B X : C}
    (hG : IsSeparator G) (p : A ⟶ B) [IsRegularEpi p] (j : X ⟶ B)
    (h : ∀ (x : G ⟶ X) (a b : G ⟶ A), a ≫ p = x ≫ j → b ≫ p = x ≫ j → a = b),
    ∃! s : X ⟶ A, s ≫ p = j := by
  sorry

end OMA.S_mo_513430
