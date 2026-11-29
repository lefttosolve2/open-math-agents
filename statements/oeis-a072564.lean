import Mathlib

/-!
# A072564: the density constant of `m` with `|Re ζ(1/2 + m i)| < 1` and `|Im ζ(1/2 + m i)| < 1`

Source: https://oeis.org/A072564 (OEIS Foundation, CC BY-SA 4.0)
Credit: @leonidasbuechler

A072564 (offset 1): *Numbers m such that the absolute values of the real and imaginary part of
zeta(1/2 + m*i) are both < 1.* Data: 1, 2, 3, 4, 5, 6, 13, 14, 15, 21, ...
(Example from the entry: zeta(1/2 + 15 i) = 0.1471... + 0.7047... i, so 15 is a term.)

The entry records:
  *Conjecture: lim_{n->infinity} a(n)/n = C exists, with 5 < C < 6. [The conjecture was based on
  erroneous terms; C is about 2.05 (see graph). - Vaclav Kotesovec, Feb 18 2021]*

This file states the conjecture exactly as recorded (the editorial note says the range 5 < C < 6
came from erroneous terms, so the statement is expected to be false; it is stated as written).

Reading of the source:
* "Numbers m": positive integers `m` (the data start at 1, the offset is 1). `ζ` is Mathlib's
  `riemannZeta`, evaluated at `1/2 + m i`.
* `a(n)` is the `n`-th term in increasing order, `n ≥ 1`; with Mathlib's zero-indexed `Nat.nth`,
  `a(n + 1) = Nat.nth IsTerm n`.
* "lim a(n)/n = C exists, with 5 < C < 6": there is a real `C` with `5 < C < 6` such that
  `a(n)/n → C` as `n → ∞`, written with `n + 1` in place of `n` (same limit).
-/

namespace OMA.S_oeis_a072564

/-- `m` is a term of A072564: `m > 0` and both `|Re ζ(1/2 + m i)| < 1` and `|Im ζ(1/2 + m i)| < 1`. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ |(riemannZeta (1 / 2 + (m : ℂ) * Complex.I)).re| < 1 ∧
    |(riemannZeta (1 / 2 + (m : ℂ) * Complex.I)).im| < 1

/-- The conjecture recorded in OEIS A072564: `a(n)/n` tends to a limit `C` with `5 < C < 6`. -/
theorem main : ∃ C : ℝ, 5 < C ∧ C < 6 ∧
    Filter.Tendsto (fun n : ℕ => (Nat.nth IsTerm n : ℝ) / ((n : ℝ) + 1)) Filter.atTop
      (nhds C) := by
  sorry

end OMA.S_oeis_a072564
