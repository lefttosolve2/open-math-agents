import Mathlib
/-! # A324249: Dropping times exceeding five for odd starts under reduced Collatz iteration
https://oeis.org/A324249 -/
namespace OMA.S_oeis_a324249

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

/-- First dropping time (A122458 on its domain). -/
noncomputable def dropTime (n : ℕ) : ℕ := sInf {k : ℕ | step^[k] n < n}

/-- The odd starting values whose first five steps do not drop. -/
def qualifies (n : ℕ) : Prop := 1 < n ∧ Odd n ∧ ∀ i ≤ 5, n ≤ step^[i] n

/-- A324248 indexed from zero. -/
noncomputable def starts := Nat.nth qualifies

/-- A324249 indexed from zero. -/
noncomputable def times (i : ℕ) := dropTime (starts i)

theorem main : (∀ n : ℕ, 0 < n → ∃ k : ℕ, step^[k] n = 1) →
  StrictMono starts ∧ Set.range starts = {n | 1 < n ∧ Odd n ∧ 5 < dropTime n} ∧
  ∀ i, 5 < times i ∧ step^[times i] (starts i) < starts i ∧
    ∀ j < times i, starts i ≤ step^[j] (starts i) := by sorry
end OMA.S_oeis_a324249
