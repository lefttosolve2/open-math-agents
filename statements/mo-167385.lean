import Mathlib

/-!
# Are these rings Cohen Macaulay?

Source: https://mathoverflow.net/questions/167385
Credit: @bufoproover

Let R = k[M] be the monoid algebra of a fine and saturated monoid M.
The source recalls Hochster’s field case and asks whether R is Cohen–Macaulay
when k is a Dedekind domain. It then asks whether the analogous field-case
claim for the invariant ring R^G of a finite group G acting on R extends to a
Dedekind base. The source also asks for a precise reference.

Here fine means finitely generated, commutative, and cancellative. Saturation
means that if a positive integral power of an element of the group completion
lies in the image of M, then the element itself lies in that image. Dedekind
domains use the Mathlib convention, which includes fields. The action is by
unital ring automorphisms, with no additional requirement that it fix k, and
R^G is the subring of elements fixed by every group element. A ring is
Cohen–Macaulay if it is Noetherian and its localization at every prime admits
a regular sequence of length equal to the Krull dimension of that localization.

Both questions are stated in the affirmative, without taking the field-case
claims as hypotheses. The unrestricted affirmative claim for invariants is
false: a cyclic group of order four acting by a four-cycle on the variables
of a polynomial ring over ℤ gives a counterexample. For the modular
obstruction, see Blum-Smith and Marques, Algebra & Number Theory 12 (2018),
1787–1821, DOI 10.2140/ant.2018.12.1787.
-/

namespace OMA.S_mo_167385

def IsRootSaturated (M : Type*) [CommMonoid M] : Prop :=
  ∀ (x : Algebra.GrothendieckGroup M) (n : ℕ), 0 < n →
    (∃ m : M, Algebra.GrothendieckGroup.of m = x ^ n) →
    ∃ m : M, Algebra.GrothendieckGroup.of m = x

def IsCohenMacaulay (A : Type*) [CommRing A] : Prop :=
  IsNoetherianRing A ∧
    ∀ (p : Ideal A) [p.IsPrime],
      ∃ s : List (Localization.AtPrime p),
        RingTheory.Sequence.IsRegular (Localization.AtPrime p) s ∧
          ringKrullDim (Localization.AtPrime p) = ↑s.length

theorem main :
    ∀ (k M : Type*) [CommRing k] [IsDedekindDomain k]
      [CommMonoid M] [IsCancelMul M] [Monoid.FG M],
      IsRootSaturated M →
        IsCohenMacaulay (MonoidAlgebra k M) ∧
          (∀ (G : Type*) [Group G] [Finite G] [MulSemiringAction G (MonoidAlgebra k M)],
            IsCohenMacaulay ↥(FixedPoints.subring (MonoidAlgebra k M) G)) := by
  sorry

end OMA.S_mo_167385
