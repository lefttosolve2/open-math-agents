import Mathlib

/-!
# A270920: Number of ordered ways to write n as the sum of a positive triangular number, a positive square, and a fifth power whose absolute value does not exceed n.

Source: https://oeis.org/A270920
Credit: @yotam1001

Formalizes the conjecture recorded in OEIS A270920 (Zhi-Wei Sun, Mar 25 2016), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 112, 770, 801, 1593, 1826, 2320, 2334, 2849, 7561.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 3, 3, 3, 4, 2, 2, 5, 5, 3, ...). `a n` counts the
  representations n = x*(x+1)/2 + y^2 + z^5 with x and y positive integers (so x*(x+1)/2 is a
  positive triangular number and y^2 a positive square) and z an integer with |z^5| <= n.
* The fifth power is written as e * w^5 with a sign e = 1 or e = -1 and w a natural number with
  w^5 <= n (so w = |z| and |z^5| = w^5 <= n). This follows the author's Mathematica program in
  the entry, which loops over the sign k = 0, 1 and x = 0, 1, ... and adds (-1)^k * x^5. A nonzero
  z corresponds to exactly one pair (e, w), while z = 0 is counted twice, once for each sign.
  The OEIS data require this: a(2) = 2, and the only way to write 2 is 1 + 1^2 + 0^5. Counting
  z = 0 once would give a(2) = 1 and contradict both the data and the conjectured list.
* Distinct positive x give distinct triangular numbers and distinct positive y distinct squares,
  so counting the parameters (x, y, e, w) counts the ordered ways.
* The equation is stated in `ℤ` with x, y, w, n cast; the integer division by 2 is exact.
* Only part (i) of the conjecture is formalized; part (ii) is a different statement.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a270920

/-- The condition in the name of A270920 on a tuple (x, y, e, w), for a given n:
n = x*(x+1)/2 + y^2 + z^5 with z^5 = e * w^5. -/
def P (n : ℕ) (x y : ℕ) (e : ℤ) (w : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ (e = 1 ∨ e = -1) ∧ w ^ 5 ≤ n ∧
    (x : ℤ) * (x + 1) / 2 + (y : ℤ) ^ 2 + e * (w : ℤ) ^ 5 = n

/-- A270920: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℤ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

/-- The conjecture recorded in A270920, part (i). -/
theorem main : ∀ n : ℕ, 0 < n → (0 < a n ∧ (a n = 1 →
      n ∈ ({1, 112, 770, 801, 1593, 1826, 2320, 2334, 2849, 7561} : Finset ℕ))) := by
  sorry

end OMA.S_oeis_a270920
