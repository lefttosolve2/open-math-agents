import Mathlib

/-!
# A105875: primes for which `-3` is a primitive root

Source: https://oeis.org/A105875
Credit: @gaudinfrederic

Definition (OEIS): the primes `p` such that `-3` is a primitive root
modulo `p`.

Conjecture (verbatim in the entry, J. Song): "On Artin's conjecture,
the number of terms <= N is asymptotically equivalent to
(6/5)*C*primepi(N), where C = A005596 is Artin's constant."

`main` states the basic (open) consequence of Artin's conjecture for
this entry: there are infinitely many primes for which `-3` is a
primitive root.

## Encoding

* `-3` is a primitive root mod `p` iff `(-3 : ZMod p)` is a primitive
  `(p-1)`-th root of unity, written `IsPrimitiveRoot (-3 : ZMod p)
  (p - 1)` (the merged statement `oeis-a105877` uses the same
  predicate). For `p = 3` the element is `0`, which is not a
  primitive root, matching the data.
-/

namespace OMA.S_oeis_a105875

/-- The consequence of Artin's conjecture recorded in A105875:
infinitely many primes have `-3` as a primitive root. -/
theorem main :
    {p : ℕ | p.Prime ∧ IsPrimitiveRoot (-3 : ZMod p) (p - 1)}
      .Infinite := by
  sorry

end OMA.S_oeis_a105875
