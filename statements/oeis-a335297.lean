import Mathlib

/-!
# A335297: a strong Goldbach-type record conjecture

Source: https://oeis.org/A335297

For each `m`, let `d(m)` be the smallest half-gap `(q - p) / 2` over unordered
representations `2m = p + q` by odd primes `p ≤ q`, and let `r(m) = d(m) / m`.
The entry records the numbers `a(n)` after which `r` never exceeds its value
at `a(n)` and conjectures: if `a(n) ≤ m < a(n+1)` and
`r(m) ≥ r(a(n+1))`, then `2m` is a sum of two odd primes.

`d(m)` is implemented with `sInf`, which is `0` on an empty set of
representations; the hypothesis `r(m) ≥ r(a(n+1))` therefore also forces a
representation.
-/

namespace OMA.S_oeis_a335297

/-- `2m = p + q` with odd primes `p ≤ q`. -/
def GoldbachPair (m p q : ℕ) : Prop :=
  2 < p ∧ p.Prime ∧ p ≤ q ∧ q.Prime ∧ p + q = 2 * m

/-- The set of half-gaps of the odd-prime Goldbach representations of `2m`. -/
def halfGaps (m : ℕ) : Set ℕ :=
  {g | ∃ p q : ℕ, GoldbachPair m p q ∧ g = (q - p) / 2}

/-- The minimal half-gap; `0` when there is no representation. -/
noncomputable def d (m : ℕ) : ℕ :=
  sInf (halfGaps m)

/-- `r(m) = d(m) / m`. -/
noncomputable def ratio (m : ℕ) : ℚ :=
  (d m : ℚ) / (m : ℚ)

/-- `m` is a right-to-left record of `ratio`: no larger `m` has a larger ratio. -/
def IsRecord (m : ℕ) : Prop :=
  3 ≤ m ∧ ∀ k : ℕ, m < k → ratio k < ratio m

/-- The `n`-th right-to-left record (`Nat.nth` returns `0` past a finite list). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsRecord n

/-- The conjecture of the entry. -/
theorem main :
    ∀ n m : ℕ,
      a n ≤ m → m < a (n + 1) → ratio (a (n + 1)) ≤ ratio m →
        ∃ p q : ℕ, GoldbachPair m p q := by
  sorry

end OMA.S_oeis_a335297
