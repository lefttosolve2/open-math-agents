import Mathlib

/-!
# A162175: Prime gaps for primes classified by weight

Source: https://oeis.org/A162175
Credit: @mickeyc17

This is the explicit pointwise bound in the entry, expressed using A001223
for the prime gap and A118534 for the reduced prime. The separate density
conjecture about primes classified by level is tracked under A162174.
-/

namespace OMA.S_oeis_a162175

/-- Forward prime gap, using the zero-based indexing of `Nat.nth`. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

/-- A118534, with value zero when the prime has no weight-level decomposition. -/
noncomputable def reducedPrime (n : ℕ) : ℕ :=
  let g := primeGap n
  let m := Nat.nth Nat.Prime n - g
  if g < m then m else 0

/-- The weight is the least divisor of the reduced prime above the gap,
and a prime is classified by weight when its weight is at most its level. -/
def IsClassifiedByWeight (n : ℕ) : Prop :=
  0 < reducedPrime n ∧ ∃ w : ℕ,
    primeGap n < w ∧ w ∣ reducedPrime n ∧
    (∀ d : ℕ, primeGap n < d → d ∣ reducedPrime n → w ≤ d) ∧
    w ≤ reducedPrime n / w

theorem main : ∀ n : ℕ, IsClassifiedByWeight n →
    (primeGap n : ℝ) ≤ Real.sqrt (reducedPrime n : ℝ) - 1 := by
  sorry

end OMA.S_oeis_a162175
