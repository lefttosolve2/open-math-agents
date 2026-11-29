import Mathlib

/-!
# A089381: L-th order palindromes with L > 2

Source: https://oeis.org/A089381
Credit: @gaudinfrederic

Definition (OEIS): let `P(m) = m/2` if `m` is even, `m + rev(m)` if `m`
is odd, where `rev(m)` is the base-10 reversal of `m`. If the orbit of
`k` under `P` enters a cycle of length `L`, then `k` is called an
`L`-th order palindrome.

Conjecture (verbatim in the entry): "It is conjectured that any number
k eventually cycles when P is repeatedly applied to it."

## Encoding

* `rev m = Nat.ofDigits 10 (Nat.digits 10 m).reverse`: digits are taken
  least-significant-first, so reversing the list is exactly the digit
  reversal; `rev 0 = 0` since `Nat.digits 10 0 = []`.
* "Eventually cycles" is stated as eventual periodicity of the orbit:
  `∃ i < j`, `P^i k = P^j k`. No guard on `k`: `0` is a fixed point.
-/

namespace OMA.S_oeis_a089381

/-- The base-10 reversal of `m` (`rev 0 = 0`). -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- The map `P(m) = m/2` (`m` even), `m + rev m` (`m` odd). -/
def P (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else m + rev m

/-- The conjecture in A089381: every `k` eventually cycles under `P`. -/
theorem main :
    ∀ k : ℕ, ∃ i j : ℕ, i < j ∧ Nat.iterate P i k = Nat.iterate P j k := by
  sorry

end OMA.S_oeis_a089381
