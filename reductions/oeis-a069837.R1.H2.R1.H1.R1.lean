import OMAReductions.R_oeis_a069837_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a069837.R1.H2.R1.H1.R1`: halve the finite range `(100, 128]`

`H1` of that reduction is a finite existence claim: for every `n` in `(100, 128]` there is a prime with exactly `n`
decimal digits, all of them in `{2, 3, 5, 7}`:

    ∀ n, 100 < n → n ≤ 128 → ∃ p, p.Prime ∧ (digits 10 p).length = n ∧ ∀ d ∈ digits 10 p, d ∈ {2,3,5,7}

The range has 28 values, so halving it at `n = 114` splits one finite search into two:

* `H1` — `100 < n ≤ 114` (14 values);
* `H2` — `114 < n ≤ 128` (14 values).

Both halves are nonempty, disjoint and exhaustive. The split is worth making because each `n` requires exhibiting a
distinct prime of that digit-length with all digits in a fixed four-element set — an independent witness per `n`, so
the two halves are separate search problems with no shared data.

**Note on the proof status of `main`:** this file reduces `H1` of the parent step by splitting its range; both halves
are recorded as hypotheses. The glue is the range case split.
-/

-- Reduction oeis-a069837.R1.H2.R1.H1.R1 of step oeis-a069837.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a069837_R1_H2_R1_H1_R1

/-- The lower half of the range. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 114 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

/-- The upper half of the range. -/
def H2 : Prop :=
  ∀ n : ℕ, 114 < n → n ≤ 128 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

theorem main : H1 → H2 →
    OMA.R_oeis_a069837_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 114
  · exact h1 n hlo h
  · exact h2 n (by omega) hhi

end OMA.R_oeis_a069837_R1_H2_R1_H1_R1
