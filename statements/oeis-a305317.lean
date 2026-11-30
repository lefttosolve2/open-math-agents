import Mathlib

/-!
# A305317 — the Markoff–Frobenius uniqueness conjecture

Source: https://oeis.org/A305317
Credit: @synrize

The OEIS entry A305317 numbers the Markoff forms by the Markoff numbers of A002559 and
states, verbatim in its first comment:

  The index n enumerates the Markoff triples with largest member m from A002559 in
  increasing order. If the Markoff-Frobenius uniqueness conjecture (see, e.g. the book
  of Aigner) is true then the triples can be numbered by n if the largest member is
  m(n) = A002559(n). In the other (unlikely) case there may be more than one triple
  (hence forms) for some Markoff numbers m from A002559, and then one orders these
  triples lexicographically.

Thus the proposition on which the whole entry rests is the Markoff-Frobenius
uniqueness conjecture: a Markoff number (a member of A002559) is the largest member of
at most one Markoff triple, up to permutation. This file states that conjecture.

Reading decisions (all forced by the source text):
* A Markoff triple is a triple of positive integers (x, y, z) with
  x^2 + y^2 + z^2 = 3*x*y*z; the Markoff numbers A002559 are the members of such triples.
* Up to permutation is implemented by writing the triple in nondecreasing order
  x <= y <= z, so that the largest member is the third entry z; the conjecture is then
  the injectivity of the map (Markoff triple) -> (its largest member).
* The entry only uses the uniqueness direction (it presumes that for every Markoff
  number m = A002559(n) a triple with largest member m exists), and that is exactly
  what is stated here: two Markoff triples with the same largest member, both written
  in nondecreasing order, coincide.
-/

namespace OMA.S_oeis_a305317

/-- A Markoff triple: positive integers x, y, z with x^2 + y^2 + z^2 = 3*x*y*z. -/
def IsMarkoffTriple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

/-- The Markoff-Frobenius uniqueness conjecture: the largest member determines the
Markoff triple, up to permutation. Triples are written in nondecreasing order, so the
largest member is the third entry. -/
theorem main :
    ∀ x y z x' y' z' : ℕ,
      IsMarkoffTriple x y z → IsMarkoffTriple x' y' z' →
        x ≤ y → y ≤ z → x' ≤ y' → y' ≤ z' → z = z' →
          x = x' ∧ y = y' := by
  sorry

end OMA.S_oeis_a305317
