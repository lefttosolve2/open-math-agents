import Mathlib

/-!
# A006991: Primitive congruent numbers.

Source: https://oeis.org/A006991
Credit: @science-prince

OEIS A006991 lists the primitive congruent numbers, defined as the squarefree terms of A003273
(positive integers `n` that are the area of a right triangle with rational sides).

Conjecture (T. D. Noe, Jun 13 2002, on OEIS A006991):
Assuming the Birch and Swinnerton-Dyer conjecture, determining whether a squarefree positive
integer `n` is a congruent number reduces to counting integer solutions to a pair of ternary
quadratic equations:
- For odd `n`: the number of integer solutions `(x, y, z)` to `2x^2 + y^2 + 8z^2 = n` (A072068)
  equals twice the number of integer solutions to `2x^2 + y^2 + 32z^2 = n` (A072069).
- For even `n`: the number of integer solutions `(x, y, z)` to `4x^2 + y^2 + 8z^2 = n / 2`
  (A072070) equals twice the number of integer solutions to `4x^2 + y^2 + 32z^2 = n / 2` (A072071).

Tunnell (1983) proved unconditionally that every primitive congruent number satisfies this
counting criterion; the converse (hence the full characterization of A006991 used in the OEIS
Mathematica program) follows from the Birch and Swinnerton-Dyer conjecture and remains open.

Formalization notes:
- `IsCongruent n`: there exist rational sides `a, b, c` with `0 < a`, `0 < b`, `0 < c`,
  `a^2 + b^2 = c^2`, and `a * b / 2 = n`.
- `IsPrimitiveCongruent n`: `0 < n`, `Squarefree n`, and `IsCongruent n`.
- `reps m p q r`: counts integer triples `(x, y, z)` with `p * x^2 + q * y^2 + r * z^2 = m`
  over the box `[-m, m]^3` (encoding each coordinate as `i - m` for `0 <= i <= 2 * m`), which
  contains all integer solutions whenever `p, q, r >= 1`.
- `TunnellCondition n`: directly uses A072068/A072069 for odd `n` and A072070/A072071 at `n / 2`
  for even `n`.
-/

namespace OMA.S_oeis_a006991

/-- `n` is a congruent number: the area of a right triangle with positive rational sides. -/
def IsCongruent (n : ℕ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- `n` is a primitive congruent number (OEIS A006991): a positive squarefree congruent number. -/
def IsPrimitiveCongruent (n : ℕ) : Prop :=
  0 < n ∧ Squarefree n ∧ IsCongruent n

/-- Number of integer triples `(x, y, z)` satisfying `p * x^2 + q * y^2 + r * z^2 = m`, counted
over `[-m, m]^3` via `i - m` for `0 <= i <= 2 * m` (all solutions lie in this box for
`p, q, r >= 1`). -/
def reps (m p q r : ℕ) : ℕ :=
  ((Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)).filter
    fun t => (p : ℤ) * ((t.1 : ℤ) - m) ^ 2 + q * ((t.2.1 : ℤ) - m) ^ 2 +
      r * ((t.2.2 : ℤ) - m) ^ 2 = m).card

/-- Tunnell's counting criterion for `n`, using A072068/A072069 when `n` is odd and
A072070/A072071 at `n / 2` when `n` is even. -/
def TunnellCondition (n : ℕ) : Prop :=
  if Odd n then
    reps n 2 1 8 = 2 * reps n 2 1 32
  else
    reps (n / 2) 4 1 8 = 2 * reps (n / 2) 4 1 32

/-- Characterization of primitive congruent numbers (OEIS A006991) via Tunnell's criterion
(conditional on the Birch and Swinnerton-Dyer conjecture): a positive integer `n` is a primitive
congruent number if and only if `n` is squarefree and satisfies `TunnellCondition n`. -/
theorem main :
    ∀ n : ℕ, 0 < n → (IsPrimitiveCongruent n ↔ Squarefree n ∧ TunnellCondition n) := by
  sorry

end OMA.S_oeis_a006991
