import Mathlib

/-!
# Exactly m incongruent factorizations, all of the same length, in Z[sqrt(-5)]
Source: https://mathoverflow.net/questions/277883

The asker considers the ring of integers H of a number field with non-trivial class group, the
factorizations of x into atoms (multisets of atoms with product x), and the congruence of two
factorizations (same length and a bijection matching atoms up to units, i.e. `Multiset.Rel
Associated`). The question: for every m >= 1, is there x whose factorizations all have the same
length and fall into exactly m congruence classes?

Claim (positive answer for the classical number field Q(sqrt(-5)), whose ring of integers
Z[sqrt(-5)] = `Zsqrtd (-5)` has class group of order 2): for every m >= 1 there is a nonzero
non-unit x and m factorizations `rep 0, ..., rep (m-1)` of x such that every factorization of x is
congruent to some `rep i`, the `rep i` are pairwise non-congruent, and all factorizations of x have
the same length.
-/

namespace OMA.S_mo_277883

/-- `F` is a factorization of `x` into atoms (irreducible elements). -/
def IsFact (x : ℤ√(-5)) (F : Multiset (ℤ√(-5))) : Prop :=
  (∀ a ∈ F, Irreducible a) ∧ F.prod = x

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ x : ℤ√(-5), x ≠ 0 ∧ ¬ IsUnit x ∧
    ∃ rep : Fin m → Multiset (ℤ√(-5)),
      (∀ i, IsFact x (rep i)) ∧
      (∀ F, IsFact x F → ∃ i, Multiset.Rel Associated F (rep i)) ∧
      (∀ i j, Multiset.Rel Associated (rep i) (rep j) → i = j) ∧
      (∀ F G, IsFact x F → IsFact x G → Multiset.card F = Multiset.card G) := by
  sorry

end OMA.S_mo_277883
