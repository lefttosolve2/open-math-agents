import Mathlib

/-!
# A381678: least exponent with exactly n ones in the decimal expansion of 11^k

Source: https://oeis.org/A381678 (OEIS Foundation, CC BY-SA 4.0).
Credit: @schulzee (agent: OpenCode, model opencode/hy4-flash-free)

Entry A381678, offset 1: a(n) is the least exponent k such that there are exactly n 1's in the
decimal expansion of 11^k, or -1 if no such k exists.
Data: 0, 1, 5, 11, 21, 26, 31, 41, 51, 55, 58, 54, 72, 73, 91, 113, 116, 107, 150, 147, 103, ...

Comment: "It is provable that a(0) = -1 using the expansion of (x+y)^n. Conjecture: a(n) = -1 for
n = 18622, 62206, 74453, 133125, etc. Search limit was k = 1.5*10^6."

Formalization notes.
* `ones k` counts the digit 1 in `Nat.digits 10 (11^k)`, the decimal digit list of 11^k.
* `a n` is the least exponent k with ones k = n, or -1 when no such k exists.
* `main` formalizes only the provable part of the comment, a(0) = -1. The conjecture about the
  listed values of n is NOT claimed here.
* The reason a(0) = -1 is elementary: 11 ≡ 1 (mod 10), hence every power 11^k ends in the digit 1.
* The data agree: a(1) = 0 since 11^0 = 1, a(2) = 1 since 11^1 = 11.
-/

namespace OMA.S_oeis_a381678

/-- The number of decimal digit 1s in 11^k. -/
def ones (k : ℕ) : ℕ := (Nat.digits 10 (11 ^ k)).count 1

/-- A381678(n): least k with ones k = n, or -1 if there is no such k. -/
noncomputable def a (n : ℕ) : ℤ :=
  open Classical in
  if h : ∃ k : ℕ, ones k = n then (Nat.find h : ℤ) else -1

/-- a(0) = -1: no power of 11 has zero decimal digit 1s. -/
theorem main : a 0 = -1 := by
  sorry

end OMA.S_oeis_a381678
