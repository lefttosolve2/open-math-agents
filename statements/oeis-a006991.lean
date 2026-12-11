import Mathlib

/-!
# A006991: Primitive congruent numbers

A006991 (OEIS) lists the primitive congruent numbers: A positive integer `k` is a
*primitive congruent number* when it is a congruent number that is squarefree
(OEIS: "Squarefree terms of A003273").

Source: https://oeis.org/A006991
Credit: @vincentmele

Formalization notes:
* `IsCongruent k`, `reps` and `TunnellCondition k` are restated verbatim from
  the merged statement of A003273 (`OMA.S_oeis_a003273`): `IsCongruent k` says
  there is a right triangle with rational sides `a, b, c` (`a, b > 0`,
  `a ^ 2 + b ^ 2 = c ^ 2`) and area `a b / 2 = k`, and `TunnellCondition k` is
  Tunnell's elementary counting condition on the number of representations of
  `k` by the forms `2x² + y² + 8z²` (odd `k`) and `8x² + 2y² + 16z²` (even `k`).
* The `main` theorem is the full BSD-conditional classification of the primitive
  congruent numbers via Tunnell's criterion — the content of the OEIS comment
  that, assuming the Birch and Swinnerton-Dyer conjecture, determining whether
  a squarefree `k` is congruent (equivalently, primitive congruent) requires
  only counting solutions of a pair of elementary quadratic equations: `k` is
  congruent if and only if it satisfies Tunnell's condition.  This is strictly
  stronger than the one-directional converse of Tunnell's theorem recorded as
  A003273's `main`: it also contains Tunnell's unconditional theorem (a
  congruent number satisfies the counting condition), and it identifies the
  squarefree terms of A003273 as exactly the numbers certified by the criterion.
-/

namespace OMA.S_oeis_a006991

/-- `k` is a congruent number: the area of a right triangle with rational sides.
(Copied verbatim from the merged statement of A003273.) -/
def IsCongruent (k : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = k

/-- The number of integer triples `(x, y, z)` with `n = p x^2 + q y^2 + r z^2`
(each coordinate written as `i - n` with `0 ≤ i ≤ 2n`, i.e. counted in the box
`[-n, n]^3`, which contains all of them when `p, q, r ≥ 1`).
(Copied verbatim from the merged statement of A003273.) -/
def reps (n p q r : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    fun t => (p : ℤ) * ((t.1 : ℤ) - n) ^ 2 + q * ((t.2.1 : ℤ) - n) ^ 2 +
      r * ((t.2.2 : ℤ) - n) ^ 2 = n).card

/-- Tunnell's counting condition for `k`.
(Copied verbatim from the merged statement of A003273.) -/
def TunnellCondition (k : ℕ) : Prop :=
  if Odd k then reps k 2 1 8 = 2 * reps k 2 1 32 else reps k 8 2 16 = 2 * reps k 8 2 64

/-- `k` is a primitive congruent number: a congruent number that is squarefree
(the squarefree terms of A003273). -/
def IsPrimitiveCongruent (k : ℕ) : Prop :=
  IsCongruent k ∧ Squarefree k

/-- The open conjecture of A006991, in the full BSD-conditional form of Tunnell's
criterion: for a positive squarefree `k`, being congruent (equivalently, being a
primitive congruent number) is equivalent to Tunnell's elementary counting
condition.  The `←` direction is the BSD-conditional converse of Tunnell's
theorem (recorded as A003273's `main`); the `→` direction is Tunnell's
unconditional theorem.  Together they classify the squarefree terms of A003273
by a pair of counting equations, as the OEIS entry describes. -/
theorem main : ∀ k : ℕ, 0 < k → Squarefree k →
    (IsCongruent k ↔ TunnellCondition k) := by
  sorry

end OMA.S_oeis_a006991
