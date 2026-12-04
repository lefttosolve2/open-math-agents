import Mathlib

/-!
# A131397: Positions of negative integers in A131394, minus 1.

Source: https://oeis.org/A131397
Credit: @bufoproover

If A131394 is a permutation of the integers, as conjectured, then A131397
is the complement of A131396. ([oeis.org](https://oeis.org/A131397))

A131394 is the jump sequence for A131393, with initial value 0 at OEIS
position 1 and initial A131393 value 1. We use Georg Fischer's reconstruction
of Rule 2, since the rule printed at A131393 is marked defective. A jump is
eligible if neither it nor the resulting term has occurred before and the
resulting term is positive. Take the greatest eligible negative jump if one
exists, except when the preceding jump was negative and the candidate is
greater than it. In that exception, or if there is no eligible negative
jump, take the least eligible positive jump. ([oeis.org](https://oeis.org/A131394))

Lean index `m` corresponds to OEIS position `m + 1`. A131396 and A131397
are treated as sets of positions minus 1, rather than as ordered lists.
For each positive integer `m`, membership means that the A131394 term at
position `m + 1` is strictly positive and strictly negative, respectively.
For A131396 this follows the title rather than the cross-reference in its
formula. The complement is taken in the positive integers, excluding 0.
The permutation conjecture is a hypothesis of bijectivity onto the integers,
not part of the conclusion. ([oeis.org](https://oeis.org/A131396))
-/

namespace OMA.S_oeis_a131397

noncomputable def ruleTwoHistory : ℕ → List ℤ × List ℤ
  | 0 => ([1], [0])
  | n + 1 => by
      classical
      let h := ruleTwoHistory n
      let x := h.1.headD 1
      let prev := h.2.headD 0
      let eligible : Set ℤ := {d | 0 < x + d ∧ (x + d) ∉ h.1 ∧ d ∉ h.2}
      let neg : Set ℤ := {d | d ∈ eligible ∧ d < 0}
      let pos : Set ℤ := {d | d ∈ eligible ∧ 0 < d}
      let b := sSup neg
      let d := if neg.Nonempty ∧ ¬ (prev < b ∧ prev < 0) then b else sInf pos
      exact ((x + d) :: h.1, d :: h.2)

noncomputable def a131394 (n : ℕ) : ℤ :=
  (ruleTwoHistory n).2.headD 0

def a131396 : Set ℕ+ :=
  {m | 0 < a131394 (m : ℕ)}

def a131397 : Set ℕ+ :=
  {m | a131394 (m : ℕ) < 0}

theorem main : Function.Bijective a131394 → a131397 = a131396ᶜ := by
  sorry

end OMA.S_oeis_a131397
