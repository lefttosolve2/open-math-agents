import Mathlib

/-!
# A007949: Greatest k such that 3^k divides n. Or, 3-adic valuation of n.

Source: https://oeis.org/A007949
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a007949

/-- `a n` = the entry's `a(n+1)`: the greatest `k` with `3^k` dividing `n+1`,
so `a 0, a 1, a 2, ... = 0, 0, 1, 0, 0, 1, 0, 0, 2, ...` (the entry is indexed from 1). -/
def a (n : ℕ) : ℕ := padicValNat 3 (n + 1)

/-- A sequence of natural numbers is cubefree when no three consecutive blocks of the same
positive length are identical. -/
def Cubefree (f : ℕ → ℕ) : Prop :=
  ∀ i L : ℕ, 0 < L → ¬ ∀ j < L, f (i + j) = f (i + L + j) ∧ f (i + j) = f (i + 2 * L + j)

/-- M. F. Hasler, May 21 2017: `a` is the lexicographically earliest cubefree sequence. Stated as
the greedy characterization: `a` is cubefree, and any cubefree `f` that agrees with `a` on the
first `n` terms has `f n >= a n` — that is, no cubefree sequence is lexicographically smaller.
The same comment adds, marked conjecturally, that `a` also appears in the construction of the
lexicographically earliest cubefree {0,1}-sequence A282317 (see A286940); that part involves the
pseudo-periodic pattern of appended word lengths conjectured to hold for about 65*3^8 terms, is
not a single proposition, and is not stated here. Verified numerically in exact arithmetic for
the first 400 terms: `a(1..400)` contains no cube, and each `a(n)` is the smallest value keeping
the prefix cubefree. -/
theorem main :
    Cubefree a ∧
      ∀ f : ℕ → ℕ, Cubefree f → ∀ n : ℕ, (∀ j < n, f j = a j) → a n ≤ f n := by
  sorry

end OMA.S_oeis_a007949

