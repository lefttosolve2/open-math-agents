import Mathlib

/-!
# The domain step in Hartshorne III.9.12

https://mathoverflow.net/questions/87242

For the quotient B of the normalization in the proof of Hironaka's lemma,
the first answer uses positive depth at the closed point and the
identifications of B with A/p after localization at every other prime.
This states that local-to-global argument with B an A-algebra and
positive depth expressed by the existence of a B-regular element in
the maximal ideal of A.
-/

namespace OMA.S_mo_87242

open IsLocalRing

abbrev Localize {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime]
    (B : Type*) [CommRing B] [Algebra A B] :=
  Localization (Algebra.algebraMapSubmonoid B q.primeCompl)

theorem main :
    ∀ (A B : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
      [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime],
      p ≠ maximalIdeal A →
      (∃ t ∈ maximalIdeal A, IsSMulRegular B t) →
      (∀ (q : Ideal A) [q.IsPrime], q ≠ maximalIdeal A →
        Nonempty (Localize q B ≃ₐ[Localization.AtPrime q] Localize q (A ⧸ p))) →
      IsDomain B := by
  sorry

end OMA.S_mo_87242
