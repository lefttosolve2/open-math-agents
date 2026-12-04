import Mathlib

/-!
# A070961: a(n) = Card{ k<=n | bigomega(k) != bigomega(n) }.

Source: https://oeis.org/A070961
Credit: @bufoproover

For each positive integer n, let a(n) count the positive integers k with
1 ≤ k ≤ n for which Ω(k) ≠ Ω(n). Here Ω counts prime factors with
multiplicity, so Ω(1) = 0.

The conjecture is that lim (+) of a(n)/n is 1 and lim (-) is 0,7....
The two limits mean the limit superior and limit inferior, respectively,
as n tends to infinity through the positive integers, with division in ℝ.
The decimal prefix 0,7.... means that the first digit after the decimal
separator is 7, using the expansion that is not eventually all 9s.
Thus the conjectured limit inferior belongs to [7/10, 8/10).
The formal ratio is defined at n = 0 by Lean's division convention;
this extra term does not affect either limit.
-/

namespace OMA.S_oeis_a070961

def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter
    (fun k => ArithmeticFunction.cardFactors k ≠ ArithmeticFunction.cardFactors n)).card

noncomputable def ratio (n : ℕ) : ℝ :=
  (a n : ℝ) / (n : ℝ)

theorem main :
    Filter.limsup ratio Filter.atTop = 1 ∧
      Filter.liminf ratio Filter.atTop ∈ Set.Ico (7 / 10 : ℝ) (8 / 10) := by
  sorry

end OMA.S_oeis_a070961
