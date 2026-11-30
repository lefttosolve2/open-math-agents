import Mathlib

/-!
# Formally étale algebras over fields of characteristic 0

Source: https://mathoverflow.net/questions/368849
-- Credit: @max-otc

The asker hopes for a non-trivial example of a formally étale algebra over a field of
characteristic 0 that is not ind-étale (i.e. not a union of étale extensions). The answers
refute this hope, at least for noetherian or reduced algebras. The claim stated here is the
asker's hoped-for existence: there is a field `k` of characteristic 0 and a formally étale
`k`-algebra `A` that is not ind-étale.

Conventions: `A` is ind-étale over `k` if every finite subset of `A` lies in an étale
`k`-subalgebra, i.e. `A` is a directed union of étale `k`-subalgebras. The image of an étale
algebra over a field is étale, so this is the same as being a filtered colimit of étale
`k`-algebras.
-/

namespace OMA.S_mo_368849

/-- `A` is ind-étale over `k`: every finite subset lies in an étale `k`-subalgebra. -/
def IndEtale (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ s : Finset A, ∃ B : Subalgebra k A, Algebra.Etale k B ∧ (s : Set A) ⊆ B

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (A : Type) (_ : CommRing A)
      (_ : Algebra k A), Algebra.FormallyEtale k A ∧ ¬ IndEtale k A := by
  sorry

end OMA.S_mo_368849
