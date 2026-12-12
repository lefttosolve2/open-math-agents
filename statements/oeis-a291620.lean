import Mathlib

/-!
# A291620: Branch term sn(b), b > 1 of equivalence classes of prime sequences {sn(k)} for k > 0 derived by records of first differences of Ro

Source: https://oeis.org/A291620
Credit: @SirMacke

OEIS comment (Ralf Steiner): "If the conjecture of an inverse tree of primes with the leaves in
A291528 using the same index n holds, except a(1)=0 all terms a(n) == 0 indicates that the branch
point is not yet found."  So the conjecture is: every equivalence class except the first one has a
branch point, i.e. a(n) ≠ 0 for all n > 1.

Translation of the Mathematica program of A291620 / A291528 (without its numerical truncation to
10^5 steps):
* for an even start `e`, the Rowland-like recurrence is `r(1) = e`, `r(k) = r(k-1) + gcd(k, r(k-1))`;
* `records e` is the set of values of the running maximum of `1, d(1), d(2), ...` where
  `d(k) = r(k+1) - r(k)` (in the program: `Union@FoldList[Max, 1, Rest@# - Most@#]`);
* starts `e = 2i` are processed for `i = 2, 3, 4, ...`, keeping the set `pl` of values already
  covered by earlier classes; the leaf (A291528) for `i` is the least `p ∈ records (2i)` with
  `i ≤ p` and `p ∉ pl`; if it exists, a new class starts, and all values `x ≥ p` of
  `records (2i)` are added to `pl`;
* the branch term (A291620) of that class is the least `x ∈ records (2i)` with `x > p` and
  `x ∈ pl` (as it was before adding the class), or `0` if there is none.
The first class is the one with `i = 2` (`p = 2`), whose term is `a(1) = 0`. The conjecture says
every class started at some `i ≥ 3` has a branch term. The index `n` of the OEIS sequence counts
the classes in order of `i`, so quantifying over the starting `i` is the same statement.
-/

namespace OMA.S_oeis_a291620

/-- The Rowland-like recurrence with start `e`: `rowland e k = r(k+1)` where `r(1) = e` and
`r(k) = r(k-1) + gcd(k, r(k-1))`. -/
def rowland (e : ℕ) : ℕ → ℕ
  | 0 => e
  | k + 1 => let r := rowland e k; r + Nat.gcd (k + 2) r

/-- Running maximum of `1, d(1), d(2), ...` with `d` the first differences of `rowland e`. -/
def runMax (e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => max (runMax e k) (rowland e (k + 1) - rowland e k)

/-- The set of record values (`Union@FoldList[Max, 1, differences]`). -/
def records (e : ℕ) : Set ℕ := Set.range (runMax e)

/-- Candidates for the leaf of the class started by `e = 2i`, given the covered set `S`. -/
def candidates (i : ℕ) (S : Set ℕ) : Set ℕ := {p | p ∈ records (2 * i) ∧ i ≤ p ∧ p ∉ S}

open Classical in
/-- `covered i`: values covered by the classes started at `2, ..., i-1` (the `pl` of the program
before processing `i`). -/
noncomputable def covered : ℕ → Set ℕ
  | 0 => ∅
  | i + 1 =>
    if 2 ≤ i ∧ (candidates i (covered i)).Nonempty then
      covered i ∪ {x | x ∈ records (2 * i) ∧ sInf (candidates i (covered i)) ≤ x}
    else covered i

/-- Inverse tree conjecture (A291620): every class except the first one (started at `i = 2`)
has a branch point: if `p` is the leaf of the class started at `i ≥ 3`, then some record
`x > p` of the start `2i` was already covered by an earlier class. -/
theorem main : ∀ i : ℕ, 3 ≤ i → ∀ p : ℕ,
    p ∈ candidates i (covered i) → (∀ q ∈ candidates i (covered i), p ≤ q) →
    ∃ x ∈ records (2 * i), p < x ∧ x ∈ covered i := by
  sorry

end OMA.S_oeis_a291620
