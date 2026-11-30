import Mathlib

/-!
# What is known about the mode of the number of divisors ≤ x?

Source: https://mathoverflow.net/questions/342473
Credit: @sebastianbachmaier

The post (MathOverflow 342473, read through the public API on 1 December 2026, when it had no
answer) begins:
  Let $d(x)$ be the divisor function. Let $M(x)$ ($x$ a positive integer) be the most frequent
  value of $d(y)$ for $1 \le y \le x$. Is an asymptotic known for $M(x)$, and failing that, can
  $M(x)$ at least be shown to diverge?
  [EDIT: Stanley Yao Xiao points out in the comments that $M(x)$ will certainly diverge by the
  asymptotic of Landau given below, but I am still curious about whether an asymptotic is known
  for $M(x)$.]
The rest of the post recalls Landau's asymptotic x (log log x)^(k-1) / ((k-1)! log x) for the
number of integers up to x with exactly k prime factors, and results on other modes.

What is stated: the second question, the one with a definite answer: M(x) diverges, that is,
M(x) tends to infinity with x.

What is not stated: 'Is an asymptotic known for M(x)', which names no formula.

Reading choices:
* d(y) is the number of positive divisors of y (`(Nat.divisors y).card`).
* A most frequent value of d(y) for 1 ≤ y ≤ x is a number m that is taken at least once and at
  least as often as every other number: `IsMode x m`. The most frequent value need not be
  unique, and the post does not say how ties are broken; the statement is made for every most
  frequent value, which is the strongest reading and implies the statement for any choice of
  M(x).
* M(x) diverges is read as M(x) → ∞: for every bound B there is x₀ such that every most frequent
  value for x ≥ x₀ exceeds B. (The post's own words: 'I expect M(x) to increase without bound'.)

True according to the edit of the post (by Landau's asymptotic: for fixed B, the values up to B
are taken by O(x (log log x)^c / log x) integers up to x with c depending on B, fewer than the
integers with d(y) = 2^k for a suitable larger k). No formal proof is known to me.
-/

namespace OMA.S_mo_342473

/-- The number of integers `y` with `1 ≤ y ≤ x` that have exactly `v` positive divisors. -/
def freq (x v : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun y => (Nat.divisors y).card = v).card

/-- `m` is a most frequent value of `d(y)` for `1 ≤ y ≤ x`. -/
def IsMode (x m : ℕ) : Prop :=
  0 < freq x m ∧ ∀ v : ℕ, freq x v ≤ freq x m

/-- The most frequent value of `d(y)`, `1 ≤ y ≤ x`, tends to infinity with `x`. -/
theorem main :
    ∀ B : ℕ, ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ m : ℕ, IsMode x m → B < m := by
  sorry

end OMA.S_mo_342473
