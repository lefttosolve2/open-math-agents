import Mathlib

/-!
# OEIS A363657: Numbers m where A217854(m) is a record minimum.

Conjecture, as written: "if m is a term, then abs((-m)^tau(m)) <= abs((-k)^tau(k))
for some k < m."

The theorem below is the NEGATION of this literal wording. It fails at m = 1.
-/

namespace OMA.S_oeis_a363657

/-- A217854(m) = (-m)^tau(m). -/
def f (m : ℕ) : ℤ := (-(m : ℤ)) ^ m.divisors.card

/-- m is a record minimum of A217854. -/
def IsTerm (m : ℕ) : Prop := 0 < m ∧ ∀ k, 0 < k → k < m → f m < f k

/-- Search over square roots r for the n-th remaining record minimum. -/
def go : ℕ → ℕ → ℤ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, r, best, n =>
    if f (r * r) < best then
      (if n = 0 then r * r else go fuel (r + 1) (f (r * r)) (n - 1))
    else go fuel (r + 1) best n

/-- The sequence, with offset 1. -/
def a (n : ℕ) : ℕ := go 3000 1 0 (n - 1)

theorem main : ¬ ∀ m : ℕ, IsTerm m → ∃ k : ℕ, 0 < k ∧ k < m ∧ |f m| ≤ |f k| := by
  sorry

end OMA.S_oeis_a363657
