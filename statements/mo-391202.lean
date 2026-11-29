import Mathlib

/-!
# Finitely presented group with exactly two conjugacy classes

Source: https://mathoverflow.net/questions/391202
Credit: @MBMMurad

The question: "Is there a finitely presented group with exactly two conjugacy classes other than
ℤ/2ℤ?" A comment calls this a famous open question and points to problem FP18 of the list of open
problems of Baumslag, Myasnikov and Shpilrain (an infinite finitely presented group with finitely
many conjugacy classes). No answer has been posted.

Formalization notes:
* Finitely presented is Mathlib's `Group.IsFinitelyPresented`; the conjugacy classes of `G` form
  the type `ConjClasses G`, and "exactly two" is `Nat.card (ConjClasses G) = 2`.
* "Other than ℤ/2ℤ" is read up to isomorphism: `G` is not isomorphic to the group of order two,
  `Multiplicative (ZMod 2)`. (A finite group with exactly two conjugacy classes has order two, so
  such a `G` is necessarily infinite.)
* The group lives in `Type`; a finitely presented group is countable, so this loses nothing.
-/

namespace OMA.S_mo_391202

/-- Some finitely presented group other than `ℤ/2ℤ` has exactly two conjugacy classes. -/
theorem main : ∃ (G : Type) (_ : Group G),
    Group.IsFinitelyPresented G ∧ Nat.card (ConjClasses G) = 2 ∧
      IsEmpty (G ≃* Multiplicative (ZMod 2)) := by
  sorry

end OMA.S_mo_391202
