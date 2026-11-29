import Mathlib

/-!
# A383245: nonnegative integers with a 0, or an even digit followed by a digit at least as large

Source: https://oeis.org/A383245 and https://oeis.org/A342043 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

A383245 (Paolo Xausa, Apr 20 2025), offset 1: Nonnegative integers that contain the digit 0, or an even digit d immediately followed by a digit >= d.
Data: 0, 10, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 40, 44, 45, ...
Comment: Conjecture: these are the numbers missing from A342043.

A342043, offset 1: When a digit d is even, the next digit is < d. (Eric Angelini; the sequence is always extended with the smallest positive integer not yet present that does not lead to a contradiction.)
Data: 1, 2, 11, 3, 4, 12, 13, 5, 6, 14, 15, 7, 8, 16, 17, 9, 18, 19, 21, 31, ...

Formalization notes. The encoding of the greedy sequence follows the merged statement
statements/oeis-a383248.lean (the same kind of conjecture for A342044).
* `(Nat.digits 10 n).reverse` is the digit string of `n`, most significant digit first;
  `firstDigit` and `lastDigit` read its two ends.
* `digitStep p d` is the rule for two consecutive digits `p, d` of the digit stream:
  if `p` is even then `d < p` (each even digit is followed by a smaller one).
* `admissible n`: `n` is positive, has no digit 0, and the rule holds between consecutive digits of `n`. A digit 0 is a dead end (no digit is smaller), also as a final digit, since the next term would have to start with a digit less than 0; so the clause that a term must not lead to a contradiction excludes it.
* `follows n m`: the rule holds across the boundary from the term `n` to the next term `m`.
* `next used previous` is the least admissible `m`, not yet used, that follows the previous
  term; `a n` is the greedy sequence, zero-based (`a n` is the source term `n + 1`).
  The seed previous term `1` has the odd last digit 1, so it imposes no restriction on the first term.
  The greedy sequence is the lexicographically earliest one because every admissible term can be followed by an unused repunit `11…1`, which can itself be followed by any admissible term; so the smallest positive integer that does not lead to a contradiction is the least admissible unused `m` that follows the previous term.
* `bad m` is the defining property of A383245: `m` contains the digit 0 (the number 0 is written `0`), or some even digit `d` of `m` is immediately followed by a digit `e ≥ d`.
* `main` states the conjecture: a nonnegative integer `m` satisfies `bad m` iff it is not a term.
-/

namespace OMA.S_oeis_a383245

/-- The rule for consecutive digits `p, d` of the digit stream. -/
def digitStep (p d : ℕ) : Prop := p % 2 = 0 → d < p

/-- A possible term. -/
def admissible (n : ℕ) : Prop :=
  0 < n ∧ 0 ∉ Nat.digits 10 n ∧ ((Nat.digits 10 n).reverse).IsChain digitStep

def firstDigit (n : ℕ) : ℕ := (Nat.digits 10 n).reverse.headD 0

def lastDigit (n : ℕ) : ℕ := (Nat.digits 10 n).headD 0

def follows (n m : ℕ) : Prop := digitStep (lastDigit n) (firstDigit m)

noncomputable def next (used : Finset ℕ) (previous : ℕ) : ℕ :=
  sInf {m : ℕ | admissible m ∧ m ∉ used ∧ follows previous m}

noncomputable def state : ℕ → Finset ℕ × ℕ
  | 0 => (∅, 1)
  | n + 1 =>
    let m := next (state n).1 (state n).2
    (insert m (state n).1, m)

noncomputable def a (n : ℕ) : ℕ := next (state n).1 (state n).2

/-- The defining property of A383245. -/
def bad (m : ℕ) : Prop :=
  (m = 0 ∨ 0 ∈ Nat.digits 10 m) ∨
    ∃ d e : ℕ, [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 0 ∧ d ≤ e

/-- The conjecture: the numbers with `bad m` are exactly the numbers missing from A342043. -/
theorem main : ∀ m : ℕ, (bad m ↔ ¬ ∃ n : ℕ, a n = m) := by
  sorry

end OMA.S_oeis_a383245
