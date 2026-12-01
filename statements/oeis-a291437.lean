import Mathlib

/-!
# A291437: least m with (2n) * 3^m + 1 prime, or -1 if no such m exists

Source: https://oeis.org/A291437

For every `n >= 1` the entry searches the numbers `(2 * n) * 3 ^ m + 1` for `m = 0, 1, 2, ...` and
records the smallest `m` for which the number is prime; if the number is composite for every
`m >= 0` the entry's value is `-1`.

Encoding: `a n` is the least `m` with `(2 * n * 3 ^ m + 1).Prime`, and `-1` if there is none; the
sequence takes values in `ℤ` precisely because of the `-1` marker, `Nat.find` supplies the least
`m` and the `else` branch the marker.

The entry's comment (Robert Israel, 2017) is the conjecture formalised by `main`: there are even
integers `2 * n` with `(2 * n) * 3 ^ m + 1` composite for all `m >= 0`, and "it is conjectured that
the smallest one is 125050976086 = A123159(3), therefore a(62525488043) = -1". Since
`2 * 62525488043 = 125050976086`, `main` states exactly the second half: at `n = 62525488043` no
choice of `m` gives a prime. The first half (that this is the *smallest* such `n`) is a statement
about all smaller indices and is not needed for it; `main` is the value the entry claims for that
index.

The values of `a` computed from this definition agree with the entry's b-file for `n = 1, ..., 87`
(including `a(4) = 2`, `a(19) = 4`, `a(28) = 9`).

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a291437

/-- A291437(n): the least `m >= 0` such that `(2 * n) * 3 ^ m + 1` is prime, and `-1` if no such
`m` exists. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m : ℕ, (2 * n * 3 ^ m + 1).Prime then (Nat.find h : ℤ) else -1

theorem main : a 62525488043 = -1 := by
  sorry

end OMA.S_oeis_a291437
