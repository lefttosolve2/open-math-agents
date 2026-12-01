import Mathlib

/-!
# A291438: smallest prime of the form (2n) * 3^m + 1, or -1 if there is none

Source: https://oeis.org/A291438

For every `n >= 0` the entry searches the numbers `(2 * n) * 3 ^ m + 1`, `m = 0, 1, 2, ...`, and
records the smallest one that is prime; if all of them are composite the entry's value is `-1`. At
`n = 0` the searched numbers are all `1`, so the entry's first value is `-1`.

Encoding: `a n` is `(2 * n) * 3 ^ m + 1` for the least `m` with `(2 * n * 3 ^ m + 1).Prime`, and
`-1` if no such `m` exists. The values are in `ℤ` because of the `-1` marker; `Nat.find` gives the
least exponent and the `else` branch the marker. This is the companion of A291437, which records
the exponent `m` instead of the prime.

The entry's comment is the conjecture formalised by `main`: some even integers `2 * n` make
`(2 * n) * 3 ^ m + 1` composite for all `m >= 0`, and "it is conjectured that the smallest one is
125050976086 = A123159(3), therefore a(62525488043) = -1". As `2 * 62525488043 = 125050976086`,
`main` states the value at that index: no prime of this shape exists for `n = 62525488043`. (The
"smallest" part of the comment is the corresponding statement for all smaller indices.)

The values of `a` computed from this definition agree with the entry's b-file for `n = 0, ...,
1000` (e.g. `a(4) = 73 = 8 * 9 + 1`, `a(28) = 1102249 = 56 * 3^9 + 1`).

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a291438

/-- A291438(n): the smallest prime of the form `(2 * n) * 3 ^ m + 1` with `m >= 0`, and `-1` if
there is no such prime. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℕ, (2 * n * 3 ^ m + 1).Prime then ((2 * n * 3 ^ Nat.find h + 1 : ℕ) : ℤ)
    else -1

theorem main : a 62525488043 = -1 := by
  sorry

end OMA.S_oeis_a291438
