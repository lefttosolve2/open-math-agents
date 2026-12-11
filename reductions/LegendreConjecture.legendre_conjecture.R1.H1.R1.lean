import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1
import Mathlib

/-!
# Step `LegendreConjecture…R1.H1.R1`: halve the finite verified range

`H1` of that reduction is the finite part of Legendre's conjecture: between consecutive squares up to `1000²` there is
always a prime,

    ∀ n ≥ 1, n ≤ 1000 → ∃ p ∈ Ioo (n²) ((n+1)²), Nat.Prime p

The range is finite (1000 values of `n`), so halving it at `n = 500` splits one verification into two:

* `H1` — `1 ≤ n ≤ 500`;
* `H2` — `500 < n ≤ 1000`.

Both halves are nonempty, disjoint and exhaustive. Each `n` requires exhibiting a distinct prime in its own interval
`(n², (n+1)²)`, so the two halves are independent search problems with no shared data — the standard reason for
splitting a finite verification.

Note this is the **top-level** `H1` of the reduction (the bounded range), distinct from the `H2.R1` step whose
boundary `n = 1001` I split earlier this session: `H1` covers `n ≤ 1000` by finite search, while `H2` covers
`n > 1000` as the open tail.
-/

-- Reduction LegendreConjecture.legendre_conjecture.R1.H1.R1 of step
-- LegendreConjecture.legendre_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H1_R1

/-- The lower half of the finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 500 → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- The upper half of the finite range. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 1000 → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

theorem main : H1 → H2 →
    OMA.R_LegendreConjecture_legendre_conjecture_R1.H1 := by
  intro h1 h2 n hn1 hn1000
  by_cases h : n ≤ 500
  · exact h1 n hn1 h
  · exact h2 n (by omega) hn1000

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H1_R1
