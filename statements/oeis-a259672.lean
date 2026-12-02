import Mathlib.Data.Nat.Prime.Defs

namespace OMA.S_oeis_a259672

/-- The greatest prime factor of `n`. -/
def IsGreatestPrimeFactor (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p

/-- Membership in OEIS A259672. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ p q : ℕ,
    IsGreatestPrimeFactor n p ∧ IsGreatestPrimeFactor (n + 1) q ∧ p < q ∧
    (∀ r : ℕ, r.Prime → p < r → q ≤ r)

/-- There are infinitely many consecutive pairs of terms in A259672.
Source https://oeis.org/A259672 -/
theorem main : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ IsTerm n ∧ IsTerm (n + 1) := by
  sorry

end OMA.S_oeis_a259672
