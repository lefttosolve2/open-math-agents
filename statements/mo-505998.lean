import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
https://mathoverflow.net/questions/505998
The first row of the table reports 50 occurrences for n = 5, x = -4, k = 48
and prime p ≤ 5000. Retain the third congruence with x^2 as printed.
Count distinct pairs (p, s), which is at least as permissive as counting
distinct p. The divisibility condition uses |s - 3*x|, including modulus 0.
-/
namespace OMA.S_mo_505998

def solutions : Set (ℕ × ℤ) := {q |
  q.1.Prime ∧ q.1 ≤ 5000 ∧
  (q.1 : ℤ) ∣ ((48 : ℤ)^2 - 64*((-4 : ℤ)^3 - 5^2*(-4))) ∧
  q.2^2 = (48 : ℤ)*q.1 + 4*5^2 - 3*(-4 : ℤ)^2 ∧
  |q.2 - 3*(-4 : ℤ)| ∣ ((48 : ℤ)^2 - 64*((-4 : ℤ)^2 - 5^2*(-4)))}

theorem main : solutions.ncard = 50 := by
  sorry

end OMA.S_mo_505998
