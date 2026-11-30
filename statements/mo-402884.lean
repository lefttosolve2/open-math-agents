import Mathlib

/-!
# mo-402884: can a finitely presented group be isomorphic to its own square?

Source: https://mathoverflow.net/questions/402884

Question (MathOverflow): does there exist a nontrivial **finitely presented** group `G`
with `G ≃* G × G`?  The question explicitly contrasts this with the finitely *generated*
case, where examples were already known.

Background (why this is still open, as of the question date).
* Baumslag & Miller, *Some odd finitely presented groups*, Bull. LMS 20 (1988) 239-244:
  - **Theorem C** gives a nontrivial **finitely presented** group `G` together with a
    **surjective homomorphism** `G ↠ G × G`, **without** establishing that `G` is isomorphic
    to `G × G`;
  - **Theorem D** gives a **nontrivial finitely generated** group `K` with `K ≃* K × K`,
    **without** establishing finite presentability.
* So the combination asked here — finitely presented **and** isomorphic — is not settled
  by that paper.
* A comment on the MO thread (Y. Stalder, 2021-09-02, citing work of D. Osin) records a
  conditional result: a **nontrivial** finitely presented `G` with `G ≃* G × G` would have
  to be **extremely non-hopfian**, i.e. for every finite subset `F ⊆ G` there is a
  surjective endomorphism `f : G ↠ G` which is **not** injective while `f ↾ F` **is**
  injective.  "Nontrivial" matters for that phrasing: the trivial group is finitely
  presented and satisfies `G ≃* G × G`, yet is hopfian, hence not extremely non-hopfian.
  (The theorem below already carries `Nontrivial G`.)

Formalization notes.
* `G^2` in the question is the direct product `G × G`.
* `Group.IsFinitelyPresented` is Mathlib's `GroupTheory.FinitelyPresentedGroup`.
* "Nontrivial" is `Nontrivial G` (at least two elements).
* Universes: `G` is quantified over `Type` (= `Type 0`).  This loses nothing, but the sense
  in which nothing is lost is **isomorphism**, not definitional equality.

  Concretely, let `G : Type u` be finitely presented.  Then `G` is isomorphic to a quotient
  `H = Fₙ / N` of a finite-rank free group, and `H` can be taken in `Type 0`; write
  `α : H ≃* G`.  If some `φ : G ≃* G × G` existed, the composite

      H --α--> G --φ--> G × G --(α⁻¹ × α⁻¹)--> H × H

  would be a multiplicative equivalence `H ≃* H × H`.  So a witness in `Type u` yields one
  in `Type 0`: `∃ G : Type, …` is equivalent to its `Type u` version, with the equivalence
  carried by group isomorphisms rather than by definitional unfolding.

  Introducing `universe u` would add noise without adding content, so the statement stays
  at `Type`.

This is an existence claim, so both a proof and a refutation are meaningful: `OMA.disproof`
would assert that no such `G` exists.
-/

namespace OMA.S_mo_402884

/-- Does there exist a nontrivial finitely presented group `G` with `G ≃* G × G`? -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧ Nontrivial G ∧ Nonempty (G ≃* G × G) := by
  sorry

end OMA.S_mo_402884