import Mathlib

/-!
# A325688: length-3 compositions of n whose distinct consecutive subsequences have distinct sums

Source: https://oeis.org/A325688 (OEIS Foundation, CC BY-SA 4.0)
Formalization: Claude (model claude-opus-5-5), submitted by @dogaozden.

Entry (Gus Wiseman, May 13 2019), offset 0: Number of length-3 compositions of n such that every
distinct consecutive subsequence has a different sum. A composition of n is a finite sequence of
positive integers summing to n. Data: 0, 0, 0, 1, 0, 4, 5, 12, 12, 25, 24, 40, 41, 60, 60, ...

Conjectures from Colin Barker, May 16 2019 (verbatim):
  G.f.: x^3*(1 + 2*x^2 + 4*x^3 + 5*x^4) / ((1 - x)^3*(1 + x)^2*(1 + x + x^2)).
  a(n) = 2*a(n-2) + a(n-3) - a(n-4) - 2*a(n-5) + a(n-7) for n>7.

Formalization notes:
* A length-3 composition of n is a triple (x, y, z) of positive integers with x + y + z = n; all
  three parts are at most n, so `a n` counts such triples in `{0..n}^3`.
* The consecutive subsequences of a list `l` are its nonempty infixes `s <:+: l`. "Every distinct
  consecutive subsequence has a different sum" is `DistinctInfixSums l`: two nonempty infixes with
  equal sums are equal (as lists). The quantifiers range over `l.sublists`, which contains every
  infix, only to make the predicate decidable; this does not change its meaning. This matches the
  entry's Mathematica program (`UnsameQ @@ Total /@ Union[ReplaceList[#, {___, s__, ___} :> {s}]]`).
* The g.f. is stated as A(x) * D(x) = N(x) in the power series ring over the integers, with N and D
  the entry's numerator and denominator; D has constant term 1, so this is the entry's quotient.
  The recurrence is stated in the integers for n > 7.
* `main` is the conjunction of both conjectures. `#eval (List.range 15).map a` reproduces the data.
-/

namespace OMA.S_oeis_a325688

open PowerSeries

/-- Any two nonempty consecutive subsequences (infixes) of `l` with equal sums are equal. -/
def DistinctInfixSums (l : List ℕ) : Prop :=
  ∀ s ∈ l.sublists, ∀ t ∈ l.sublists, s ≠ [] → t ≠ [] → s <:+: l → t <:+: l →
    s.sum = t.sum → s = t

instance (l : List ℕ) : Decidable (DistinctInfixSums l) := by
  unfold DistinctInfixSums; infer_instance

/-- A325688(n): the number of length-3 compositions (x, y, z) of n whose distinct consecutive
subsequences have distinct sums. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      DistinctInfixSums [t.1, t.2.1, t.2.2]).card

/-- Barker's conjectured generating function and linear recurrence for A325688. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
      X ^ 3 * (1 + 2 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) ∧
    ∀ n : ℕ, 7 < n →
      (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7) := by
  sorry

end OMA.S_oeis_a325688
