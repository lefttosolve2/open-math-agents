import Mathlib

/-!
# A307211: a(n) = the "maximum first open number" for prime(n).

Source: https://oeis.org/A307211
Credit: @frylouis

Let `P = prime(n)` (1-indexed, so `prime(1) = 2`). For a positive integer `c`, a positive integer
`d` is *open* for `c` and `P` if, for every prime `p ≤ P`, `d` is congruent neither to `c` nor to
`-c` modulo `p`. The *first open number* for `c` is the smallest such `d`, and `a(n)` is the largest
first open number over all `c ≥ 1`. This is the second ("equivalently") form of the definition in
the OEIS entry, and its formula
`a(n) = max over c >= 1 of min d, d >= 1, d !== c (mod p), d !== -c (mod p), p prime, p <= prime(n)`.

`d ≡ -c (mod p)` is written `p ∣ d + c`.

The entry states two conjectures, both of which are stated here:
Conjecture 1: `a(n) <= prime(n)^1.75`.
Conjecture 2: `a(n) <= prime(n) * (prime(n) - 1) / 2` for `n >= 5`.
(`prime(n) * (prime(n) - 1)` is even, so the division by 2 is exact.)
-/

namespace OMA.S_oeis_a307211

/-- `d` is open for `c` and `prime(n)`: for every prime `p ≤ prime(n)`, `d ≢ c` and `d ≢ -c`
modulo `p`. -/
def IsOpen (n c d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Nat.nth Nat.Prime (n - 1) → ¬ d ≡ c [MOD p] ∧ ¬ p ∣ d + c

/-- The first open number for `c` and `prime(n)`: the least `d ≥ 1` that is open (0 if none). -/
noncomputable def firstOpen (n c : ℕ) : ℕ := by
  classical
  exact if h : ∃ d, 1 ≤ d ∧ IsOpen n c d then Nat.find h else 0

/-- A307211(n): the maximum first open number for `prime(n)`, over all `c ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ c : ℕ, 1 ≤ c ∧ firstOpen n c = d}

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) ^ (1.75 : ℝ)) ∧
    (∀ n : ℕ, 5 ≤ n →
      a n ≤ Nat.nth Nat.Prime (n - 1) * (Nat.nth Nat.Prime (n - 1) - 1) / 2) := by
  sorry

end OMA.S_oeis_a307211
