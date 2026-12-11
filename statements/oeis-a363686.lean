import Mathlib

/-!
# A363686: Predecessor number system for Collatz sequences

Source: https://oeis.org/A363686
Credit: @ewre324

The triangle is read level by level from the binary tree whose root is 5.  Every
odd node m carries an associated modulus M (a power of two); the root 5 receives
M = 8.  Its two predecessors use the factors 2 (the u-number) and 4 (the
d-number): one tries m' = m + j * M for j = 0, 1, 2, ... until (m' * factor - 1)
is divisible by 3, and the predecessor is (m' * factor - 1) / 3.  The u-number
gets the doubled modulus and the d-number the quadrupled modulus.  The flattened
level order is a(1), a(2), ... with a(1) = 5 and, for k >= 1, the u- and
d-predecessors of a(k) placed at a(2k) and a(2k+1).

Source (Comments): 'The offset 5 receives the modulo 8. Later the u-number gets
the doubled modulo, the d-number gets the quadrupled modulo.' and
'Conjecture: With the associated residue classes, this sequence forms a complete
decomposition of the odd integers. In other words: ... all odd numbers > 1 occur
once.'

The theorem below states that conjecture: every odd integer greater than 1 lies
in exactly one of the classes a k modulo its associated modulus.

Note: the Formula section also prints the modulus as 2^(A056792(floor(k/2))).
With A056792(0) = 0 and the sequence offset 1 that literal expression is
degenerate at k = 1 and k = 2 (moduli 1 and 2), so we formalise the Comments'
explicit construction of the associated moduli instead.
-/

noncomputable section

namespace OMA.S_oeis_a363686

/-- Associated modulus of the n-th term: 8 at the root (n = 1); an even index
(the u-predecessor) doubles the parent's modulus and an odd index (the
d-predecessor) quadruples it. -/
def modulus (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 8
  | m + 2 =>
      if (m + 2) % 2 = 0 then 2 * modulus ((m + 2) / 2)
      else 4 * modulus ((m + 2) / 2)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.div_lt_self (by omega) (by norm_num)
    | omega

/-- The flattened level-order triangle.  The children of index n sit at 2n and
2n+1.  Among the shifts j = 0, 1, 2 the first one for which 3 divides
((a(parent) + j * modulus parent) * 2^(1 + n % 2) - 1) is used. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 5
  | m + 2 =>
      let p := a ((m + 2) / 2)
      let M := modulus ((m + 2) / 2)
      let e := 2 ^ (1 + (m + 2) % 2)
      let j : ℕ :=
        if 3 ∣ (p + 0 * M) * e - 1 then 0
        else if 3 ∣ (p + 1 * M) * e - 1 then 1
        else if 3 ∣ (p + 2 * M) * e - 1 then 2
        else 0
      ((p + j * M) * e - 1) / 3
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.div_lt_self (by omega) (by norm_num)
    | omega

/-- Sloane's complete-decomposition conjecture for A363686: every odd integer
greater than 1 is congruent to exactly one term a(k), modulo that term's
associated modulus. -/
theorem main :
    ∀ m : ℕ, Odd m → 1 < m →
      ∃! k : ℕ, 1 ≤ k ∧ Nat.ModEq (modulus k) m (a k) := by
  sorry

end OMA.S_oeis_a363686
