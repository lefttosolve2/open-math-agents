import Mathlib

/-!
# Stirling numbers of the second kind with minimum block size r
Source: https://mathoverflow.net/questions/38044
The asker wants a generalization of the Stirling numbers of the second kind counting partitions of
a k-element set into n classes with every class of size at least r (the r-associated Stirling
numbers).  Here a partition of `Fin k` is a `Setoid (Fin k)`.  For r >= 1 the number
`S_r(k,n)` of such partitions with exactly n classes, each of size at least r, satisfies the explicit
formula
  n! * S_r(k,n) = sum over (c_1..c_n) with c_j >= r and sum c_j = k of the multinomial k!/(c_1!...c_n!),
i.e. S_r(k,n) = k!/n! * [x^k] (e^x - sum_{j<r} x^j/j!)^n.  For r = 1 this recovers the usual Stirling
numbers of the second kind.
-/

namespace OMA.S_mo_38044

theorem main : ∀ r k n : ℕ, 1 ≤ r →
    n.factorial * Nat.card {s : Setoid (Fin k) //
        Nat.card (Quotient s) = n ∧ ∀ x : Fin k, r ≤ Nat.card {y : Fin k // s x y}} =
      ∑ c ∈ (Finset.univ : Finset (Fin n)).piAntidiag k with ∀ j, r ≤ c j,
        Nat.multinomial Finset.univ c := by
  sorry

end OMA.S_mo_38044
