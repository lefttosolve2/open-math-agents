import Mathlib

/-!
# A006018: List of periods for game of Third One Lucky.

Source: https://oeis.org/A006018
Array and period definitions: Aidan Hennessey, Tree and Tripod Nim,
https://arxiv.org/abs/2401.07943, sections 4, 6, and 8.
Credit: @mikaeldusenne

This formalizes the two divisibility conjectures, with the source's shift
`b(n) = a(n+1)`. It does not assert a proof.
-/

namespace OMA.S_oeis_a006018

/-- The zeroth row and column of the center-two completion array: swap 0 and 2.
See Hennessey, arXiv:2401.07943v1, section 6, especially Remark 6.2. -/
def border (n : ℕ) : ℕ :=
  if n = 0 then 2 else if n = 2 then 0 else n

/-- The center-two tripod-Nim completion array. Each interior entry is the
least natural number absent from all earlier entries in its row and column.
This is the row-by-row construction in section 6 of the cited paper. The
excluded set is finite, so the set whose infimum is taken is nonempty. -/
noncomputable def completion (a b : ℕ) : ℕ :=
  if a = 0 then border b
  else if b = 0 then border a
  else sInf {v : ℕ |
    (∀ i : ℕ, i < a → completion i b ≠ v) ∧
    (∀ j : ℕ, j < b → completion a j ≠ v)}
termination_by a + b
decreasing_by all_goals omega

/-- Positive eventual additive periods of zero-based row `n`. -/
def rowPeriods (n : ℕ) : Set ℕ :=
  {p | 0 < p ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    completion n (j + p) = completion n j + p}

/-- This is `a(n+1)` in OEIS A006018. Section 8, Table 3 of Hennessey's paper
uses zero-based rows and lists the same sequence. Theorem 5 guarantees a
positive eventual additive period for each positive row; row zero is
eventually the identity. Thus this infimum is the least positive period. -/
noncomputable def b (n : ℕ) : ℕ := sInf (rowPeriods n)

/-- The two conjectures of Aidan Hennessey dated April 27, 2024 in A006018. -/
theorem main : ∀ k : ℕ, 0 < k →
    b (8 * k - 1) ∣ 8 * k ∧
      ((b (8 * k) ∣ 8 * k ∧
        b (8 * k + 1) ∣ 8 * k + 2 ∧
        b (8 * k + 2) ∣ 2 * (4 * k + 1) * (4 * k + 2) ∧
        b (8 * k + 3) ∣ 2 * (4 * k + 1) * (4 * k + 2)) ∨
       (b (8 * k) ∣ 8 * k * (4 * k + 1) ∧
        b (8 * k + 1) ∣ 8 * k * (4 * k + 1))) := by
  sorry

end OMA.S_oeis_a006018

