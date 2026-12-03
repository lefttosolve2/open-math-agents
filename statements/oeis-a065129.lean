import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Bounds.Defs

/-!
# OEIS A065129: Period of continued fraction of sqrt(m) dividing m

Sources: https://oeis.org/A065129, https://oeis.org/A003285, https://oeis.org/A004613
(OEIS Foundation, CC BY-SA 4.0).

Let `A003285(m)` denote the period of the simple continued fraction of `sqrt(m)`
(or `0` if `m` is a perfect square). OEIS A065129 defines `a(n)` as the least
positive integer `m` with `m / A003285(m) = n` (or `0` if none exists).

Conjecture (OEIS A065129):
If `m > 0` is divisible by `A003285(m)`, then `A003285(m)` is either even or
in `A004613` (all its prime factors are congruent to `1 mod 4`); moreover,
every odd `m` divisible by `A003285(m)` (hence every odd term of A065129) is
itself in `A004613`.
-/

namespace OMA.S_oeis_a065129

/-- The `n`-th complete quotient of the simple continued fraction of `x`. -/
noncomputable def cfRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (cfRem x n - (⌊cfRem x n⌋ : ℝ))⁻¹

/-- The `n`-th partial quotient of the simple continued fraction of `x`. -/
noncomputable def cfTerm (x : ℝ) (n : ℕ) : ℤ :=
  ⌊cfRem x n⌋

/-- `p` is `A003285(m)`, the period of the simple continued fraction of `sqrt(m)`
(or `0` when `m` is a perfect square). -/
def IsCfPeriod (m p : ℕ) : Prop :=
  (IsSquare m ∧ p = 0) ∨
    (¬ IsSquare m ∧
      IsLeast {d : ℕ | 0 < d ∧ ∀ k : ℕ, 1 ≤ k →
        cfTerm (Real.sqrt m) (k + d) = cfTerm (Real.sqrt m) k} p)

/-- Membership in OEIS A004613: positive integers whose prime factors are all `1 mod 4`. -/
def InA004613 (k : ℕ) : Prop :=
  0 < k ∧ ∀ q : ℕ, q.Prime → q ∣ k → q % 4 = 1

theorem main :
    ∀ m p : ℕ, 0 < m → IsCfPeriod m p → p ∣ m →
      (Even p ∨ InA004613 p) ∧ (Odd m → InA004613 m) := by
  sorry

end OMA.S_oeis_a065129
