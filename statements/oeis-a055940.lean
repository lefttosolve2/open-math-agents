import Mathlib

/-!
# A055940: counterbalanced numbers

Source: https://oeis.org/A055940
Credit: @gaudinfrederic

Definition (OEIS): composite numbers `k` such that
`φ(k) / (σ(k) - k)` is an integer, i.e. `σ(k) - k ∣ φ(k)`.

Conjecture (verbatim in the entry, A. Eldar 2020 on Banks-Luca 2007):
"... and that under Dickson's conjecture this sequence is infinite,
since for each positive integer m, if p = 5m + 1 and q = 20m + 13 are
primes, then p*q is a term."

`main` states the conjectured content unconditionally: the set of
counterbalanced numbers is infinite.

## Encoding

* `φ(k) = Nat.totient k`, `σ(k) = ArithmeticFunction.sigma 1 k`.
* `k` composite: `1 < k` and `¬ k.Prime`.
* Divisibility `σ(k) - k ∣ φ(k)` via `∣` on `ℕ`.
-/

namespace OMA.S_oeis_a055940

/-- `k` is counterbalanced: composite and `σ(k) - k` divides `φ(k)`. -/
def Counterbalanced (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧
    (ArithmeticFunction.sigma 1 k - k) ∣ Nat.totient k

/-- The conjecture recorded in A055940 (under Dickson's conjecture
there): the counterbalanced numbers are infinite. -/
theorem main :
    {k : ℕ | Counterbalanced k}.Infinite := by
  sorry

end OMA.S_oeis_a055940
