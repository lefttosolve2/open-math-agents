import Mathlib

/-!
# OEIS A308669: a greedy coprime-sum sequence starting 1, 3

Source: https://oeis.org/A308669
Credit: Sudharsan Rajendiran

A308669 is defined by `a(1) = 1`, `a(2) = 3`, and for `n ≥ 3`, `a(n) = x + y`, where `x < y` are the
two smallest integers greater than `a(n-1)` that are coprime to `s = a(1) + ... + a(n-1)` (the
entry says for n > 1, but `a(2) = 3` is given and the rule is used from `n = 3` on, as in the
examples and the PARI program). A131357 is the sequence with the same rule and `a(1) = 1`,
`a(2) = 2`.

The entry states two conjectures, which we state as a conjunction:
1. `a(n) ~ 2^(n+1) * 1.0136719224974731811...`; we state that there is a constant `c` whose decimal
   expansion begins with the given digits and `a(n) ~ 2^(n+1) c`;
2. there are infinitely many `n ≥ 1` such that the ratio
   `(a(n+1) - A131357(n+1)) / (a(n) - A131357(n))` equals exactly 2 (computed in `ℚ`; a zero
   denominator gives the value 0 in Lean, so such `n` do not count).
-/

namespace OMA.S_oeis_a308669

/-- The smallest integer greater than `m` that is coprime to `s`. -/
noncomputable def nextCop (m s : ℕ) : ℕ :=
  sInf {x : ℕ | m < x ∧ Nat.Coprime x s}

/-- The new term: the sum of the two smallest integers greater than `last` coprime to `s`. -/
noncomputable def step (last s : ℕ) : ℕ :=
  nextCop last s + nextCop (nextCop last s) s

/-- `state x1 x2 k` is the pair (last term, sum of terms) after the first `k + 2` terms of the
sequence with initial terms `x1, x2`. -/
noncomputable def state (x1 x2 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x2, x1 + x2)
  | k + 1 =>
    let p := state x1 x2 k
    (step p.1 p.2, p.2 + step p.1 p.2)

/-- The sequence with `b(1) = x1`, `b(2) = x2` and the coprime-sum rule (offset 1; `b 0 = 0` is
unused). -/
noncomputable def seqFrom (x1 x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => x1
  | 2 => x2
  | k + 3 => (state x1 x2 (k + 1)).1

/-- A308669. -/
noncomputable def a (n : ℕ) : ℕ := seqFrom 1 3 n

/-- A131357. -/
noncomputable def b (n : ℕ) : ℕ := seqFrom 1 2 n

theorem main :
    (∃ c : ℝ, 1.0136719224974731811 ≤ c ∧ c < 1.0136719224974731812 ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => (2 : ℝ) ^ (n + 1) * c)) ∧
    Set.Infinite {n : ℕ | 1 ≤ n ∧
      (((a (n + 1) : ℚ) - b (n + 1)) / ((a n : ℚ) - b n) = 2)} := by
  sorry

end OMA.S_oeis_a308669
