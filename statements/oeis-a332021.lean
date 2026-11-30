import Mathlib

/-!
# OEIS A332021: positive integers m which are quadratic nonresidues modulo prime(m)

Source: https://oeis.org/A332021
Credit: @synrize

A332021 is the complement of A332020: the positive integers `m` that are quadratic nonresidues
modulo `prime(m)`, where `prime(m)` is the `m`-th prime.  Its data line starts

  2, 3, 6, 7, 8, 10, 11, 13, 15, 18, 21, 24, 26, 27, 28, 32, 33, 39, 41, 44, ...

The entry's comment (Zhi-Wei Sun, 2020) records the conjecture, as a consequence of the
conjecture stated in A332020:

  The conjecture in A332020 implies that the number of terms not exceeding x is about x/2
  asymptotically.

Claim formalised here: if `B(x)` is the number of terms not exceeding `x`, then `B(x)/x` tends
to `1/2` as `x` tends to infinity.

Conventions: offset 1; `prime(m)` is `Nat.nth Nat.Prime (m - 1)`; `m` is a quadratic nonresidue
modulo `p` when no natural `x` has `x ^ 2` congruent to `m` modulo `p`.  Since `m < prime(m)`
for every `m >= 1`, `m` is never divisible by `prime(m)`, so this agrees with the usual notion of
a quadratic nonresidue.  Because residues and nonresidues partition the positive integers, this
claim is equivalent to the conjecture of A332020 (`A(x)/x` tending to `1/2`).

Data check: with this definition the terms begin `2, 3, 6, 7, 8, 10, 11, 13, 15, 18, 21, ...`
and the counts are `B(10) = 6`, `B(20) = 10`, `B(100) = 44`, `B(139) = 65`, matching the data
line of the entry.
-/

namespace OMA.S_oeis_a332021

/-- m is a positive integer that is not a square modulo prime(m). -/
noncomputable def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ ¬ ∃ x : ℕ, x ^ 2 ≡ m [MOD Nat.nth Nat.Prime (m - 1)]

/-- B(x): the number of terms not exceeding `x`. -/
noncomputable def B (x : ℕ) : ℕ := {m : ℕ | m ≤ x ∧ IsTerm m}.ncard

/-- The conjecture of A332021: the number of terms not exceeding `x` is asymptotic to `x/2`. -/
theorem main : Filter.Tendsto (fun x : ℕ => (B x : ℝ) / (x : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a332021
