import Mathlib

/-!
# A271564: number of 6's in the first differences of a reduced residue system modulo a primorial

Source: https://oeis.org/A271564
Credit: @synrize

A271564 (Logan W. Wilbur, 2016) counts, for the `n`-th primorial `P = 2 * 3 * ... * p_n`, the
residues `m` modulo `P` such that `m` and `m + 6` are both coprime to `P` while each of
`m + 1, m + 2, ..., m + 5` shares a factor with `P`.  The entry's data line starts

  0, 0, 2, 14, 142, 1690, 26630, 470630, 10169950, ...

(the offset is 1, so the first term is the value for the modulus `2`).

Reading of the source (conventions made explicit):
* The comment of the entry fixes the meaning of the counted 6's: they are the `m` such that `m` and
  `m + 6` are relatively prime to the primorial modulus, while `m + 1, ..., m + 5` all share a
  factor with it.  Equivalently these are the gaps of size exactly 6 between consecutive elements
  of the reduced residue system modulo `P`: the last coprime residue `P - 1` is followed
  (cyclically) by `1`, and that wrap-around gap has size 2, so the two readings count the same
  thing.
* `a(n)` is indexed by the number `n` of primes in the primorial (offset 1), i.e. the modulus is
  the product of the first `n` primes.  For the moduli `2` and `6` there are no 6's and the entry
  lists the value 0; the closed form below also gives 0 there under the empty-product convention,
  so the statement is made for all `n >= 1`.
* The closed form stated in the entry is
  `a(n) = 2 * prod (p - 2) - 2 * prod (p - 3)`, the products running over the primes `p > 3`
  (necessarily `p <= p_n`).

Data check: evaluating the definition below gives `0, 0, 2, 14, 142, 1690, 26630` for
`n = 1, ..., 7`, matching the first seven terms of the data line, and the closed form gives the same
values for those `n`.  This also agrees with the examples printed in the entry: 2 occurrences
modulo `30` (namely `m = 1` and `m = 23`) and 14 occurrences modulo `210`.
-/

namespace OMA.S_oeis_a271564

/-- The `n`-th primorial: the product of the first `n` primes, an empty product being `1`. -/
noncomputable def primorial (n : ℕ) : ℕ :=
  (Finset.range n).prod (fun i => Nat.nth Nat.Prime i)

/-- A271564(n): the number of gaps of size exactly 6 in the reduced residue system modulo the `n`-th
primorial, i.e. the number of residues `m` such that `m` and `m + 6` are coprime to the modulus while
each of `m + 1, ..., m + 5` is not. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (primorial n)).filter fun m =>
    Nat.Coprime m (primorial n) ∧ Nat.Coprime (m + 6) (primorial n) ∧
      ¬ Nat.Coprime (m + 1) (primorial n) ∧ ¬ Nat.Coprime (m + 2) (primorial n) ∧
      ¬ Nat.Coprime (m + 3) (primorial n) ∧ ¬ Nat.Coprime (m + 4) (primorial n) ∧
      ¬ Nat.Coprime (m + 5) (primorial n)).card

/-- The closed form of A271564: `2 * prod (p - 2) - 2 * prod (p - 3)`, the products running over
the primes `p` with `3 < p <= p_n`. -/
noncomputable def closedForm (n : ℕ) : ℕ :=
  let P := (Finset.range n).filter (fun i => 3 < Nat.nth Nat.Prime i)
  2 * (P.prod (fun i => Nat.nth Nat.Prime i - 2)) - 2 * (P.prod (fun i => Nat.nth Nat.Prime i - 3))

/-- The formula recorded in A271564 for the number of 6's in the reduced residue system modulo the
`n`-th primorial. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = closedForm n := by
  sorry

end OMA.S_oeis_a271564
