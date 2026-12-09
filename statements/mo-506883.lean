import Mathlib

/-!
# Finite groups in which every nontrivial conjugacy class squares to the whole group

Source https://mathoverflow.net/questions/506883.

The covering number of a group G is the least n with C^n = G for every conjugacy class C.
The post examines the folklore claim that every nontrivial group has a nontrivial
conjugacy class C and an element g that is not a product of two elements of C, with the
single exception of the sporadic Janko group J1 of order 175560. It asks for the correct
version of this claim and for a proof. Comments on the post point out that infinite
counterexamples exist, so the correct version concerns finite groups. Arad, Chillag and
Moran showed that a finite counterexample other than J1 must be a group 3D4(q^3) with q
odd, relying on an unpublished remark of Seitz.

We state the finite version as a characterization: a nontrivial finite group G has the
property that C C = G for every nontrivial conjugacy class C exactly when G is a simple
group of order 175560. The post suspects that some groups 3D4(q^3) with q odd might be
further exceptions; if one of them had the property, this statement would be false, and
its negation would answer the post in that direction.

Modelling choices.
* The condition C C = G is written elementwise: every g in G equals x y with x and y in
  the carrier of C.
* A conjugacy class is nontrivial when it differs from the class of the identity. The
  group itself is assumed nontrivial, as in the post.
* J1 is described as a simple group of order 175560. A group with the covering property
  is simple, because a proper nontrivial normal subgroup contains a nontrivial class whose
  square stays inside that subgroup, and J1 is the only simple group of order 175560. So
  the right-hand side singles out J1 up to isomorphism. The forward direction is the
  claim that J1 is the only finite exception, and the backward direction is the fact
  that J1 itself has covering number 2.
* Groups are taken in Type. Every finite group has an isomorphic copy there, and both sides
  of the equivalence are invariant under isomorphism.
-/

namespace OMA.S_mo_506883

theorem main :
    ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
      (∀ c : ConjClasses G, c ≠ ConjClasses.mk 1 →
          ∀ g : G, ∃ x ∈ c.carrier, ∃ y ∈ c.carrier, x * y = g) ↔
        IsSimpleGroup G ∧ Nat.card G = 175560 := by
  sorry

end OMA.S_mo_506883
