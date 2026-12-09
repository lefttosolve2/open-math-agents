import Mathlib

/-!
# OEIS A175425: iterating the digit power tower
Source: https://oeis.org/A175425

A175420 maps `r` with decimal digits `d_0` (units), `d_1`, `d_2`, ... to the power tower
`((d_0 ^ d_1) ^ d_2) ^ ...` (A175419: "takes the base-10 digits of r = Sum_{i>=0} d_i*10^i and
assigns the power-tower ((d_0^d_1)^d_2)^d_3..."; single-digit numbers are fixed points). For
example `33 -> 3^3 = 27 -> 7^2 = 49 -> 9^4 = 6561 -> ((1^6)^5)^6 = 1`.

A175424(n) is the number of iterations of this map needed to reach a single-digit number starting
at `n`, or `-1` if a single-digit number is never reached. A175425(n) is the smallest number `m`
which needs exactly `n` iterations; the known terms are `0, 10, 24, 27, 33` (offset 0).

Comment of A175425: "Conjecture: sequence a(n) is finite for n = natural number, a(n) = 25 for
n = infinity. See A175424." Comment of A175424: "Conjecture: max(a(n)) = 4."

We state both parts of the comment:
* finiteness: no number needs more than 4 iterations, so A175425 has no term beyond `a(4) = 33`
  (this is the conjecture `max A175424 = 4`; the value 4 is attained at 33);
* `a(infinity) = 25`: 25 is the smallest number that never reaches a single-digit number.

Conventions: `Nat.digits 10 r` lists the digits from the units digit up, so `tower r` folds the
exponentiation from the left starting with the units digit. `0 ^ 0 = 1` as in Lean and as usual
(the data of A175420 does not reach a number where this matters: `a(10) = 0^1 = 0`).

This replaces an earlier version of this file, which defined `a` by its five listed terms extended
by the constant 33 and stated `a n ≤ 33`, which does not express the conjecture.
-/

namespace OMA.S_oeis_a175425

/-- A175420: the power tower `((d_0 ^ d_1) ^ d_2) ^ ...` of the decimal digits of `r`, where
`d_0` is the units digit. -/
def tower (r : ℕ) : ℕ :=
  match Nat.digits 10 r with
  | [] => 0
  | d :: ds => ds.foldl (· ^ ·) d

/-- `r` needs exactly `k` iterations of `tower` to reach a single-digit number (A175424(r) = k). -/
def NeedsSteps (r k : ℕ) : Prop :=
  tower^[k] r < 10 ∧ ∀ j : ℕ, j < k → 10 ≤ tower^[j] r

/-- The conjecture of A175425 (and A175424): no number needs more than 4 iterations, and 25 is the
smallest number that never reaches a single-digit number. -/
theorem main :
    (∀ r k : ℕ, NeedsSteps r k → k ≤ 4) ∧
    (∀ k : ℕ, 10 ≤ tower^[k] 25) ∧ (∀ r : ℕ, r < 25 → ∃ k : ℕ, tower^[k] r < 10) := by
  sorry

end OMA.S_oeis_a175425
