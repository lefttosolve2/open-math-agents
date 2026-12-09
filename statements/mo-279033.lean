import Mathlib

/-!
# Atomic unit-cancellative monoids with finitely many atoms up to associates are BF
Source: https://mathoverflow.net/questions/279033

The asker considers a (commutative) monoid `H` that is atomic and unit-cancellative
(`x * y = x` implies `y` is a unit) and whose set of atoms is finite up to associates, and asks
whether `H` is a BF-monoid, i.e. every non-unit has a factorization into atoms and the set of
factorization lengths of every non-unit is finite and non-empty.

The claim below answers affirmatively: atoms are `Irreducible` elements, atomicity is
existence of a multiset of atoms with product `x` for every non-unit `x`, "finite up to
associates" is finiteness of the set of `Associates` classes of atoms, and the conclusion says
that the set of lengths `{k | x = a_1 * ... * a_k, a_i atoms}` is finite and non-empty for
every non-unit `x`.
-/

namespace OMA.S_mo_279033

theorem main : ∀ (H : Type) [CommMonoid H],
    (∀ x : H, ¬ IsUnit x →
      ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x) →
    {c : Associates H | ∃ a : H, Irreducible a ∧ Associates.mk a = c}.Finite →
    (∀ x y : H, x * y = x → IsUnit y) →
    ∀ x : H, ¬ IsUnit x →
      {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k}.Finite ∧
      {k : ℕ | ∃ s : Multiset H, (∀ a ∈ s, Irreducible a) ∧ s.prod = x ∧
        Multiset.card s = k}.Nonempty := by
  sorry

end OMA.S_mo_279033
