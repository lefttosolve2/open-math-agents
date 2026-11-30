import Mathlib

/-!
# OEIS A374334: numerators of the BBP-type sequence for Pi (base 16), and the Bailey-Borwein conjecture

Source: https://oeis.org/A374334
-- Credit: @max-otc

A374334(n) is the numerator of `x(n)`, where
`x(n) = (16*x(n-1) + (120*n^2 - 89*n + 16)/(512*n^4 - 1024*n^3 + 712*n^2 - 206*n + 21)) mod 1`
with `x(0) = 0` (offset 0). This is the sequence for alpha = Pi with b = 2 in
Bailey and Borwein (2005), p. 505 (second example of Theorem 3).

Claim (conjecture of Bailey and Borwein 2005, p. 513): for `n >= 1`,
`y(n) = floor(16*x(n)) = A062964(n+1)`, where A062964 lists the hexadecimal digits of Pi
(`3, 2, 4, 3, 15, 6, ...`, starting with the integer part), so `A062964(n+1)` is the `n`-th
hexadecimal digit of Pi after the point.

Conventions: `x` is a rational sequence, `mod 1` is `Int.fract`, and the `n`-th hexadecimal digit
of Pi after the point is `⌊16^n * π⌋ % 16`.
-/

namespace OMA.S_oeis_a374334

/-- The sequence `x(n)` of the source, with `x 0 = 0` and, for `n ≥ 1`,
`x n = (16 * x (n-1) + (120 n^2 - 89 n + 16)/(512 n^4 - 1024 n^3 + 712 n^2 - 206 n + 21)) mod 1`. -/
def x : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    Int.fract (16 * x n +
      (120 * ((n : ℚ) + 1) ^ 2 - 89 * ((n : ℚ) + 1) + 16) /
        (512 * ((n : ℚ) + 1) ^ 4 - 1024 * ((n : ℚ) + 1) ^ 3 + 712 * ((n : ℚ) + 1) ^ 2
          - 206 * ((n : ℚ) + 1) + 21))

theorem main : ∀ n : ℕ, 1 ≤ n →
    ⌊16 * x n⌋ = ⌊(16 : ℝ) ^ n * Real.pi⌋ % 16 := by
  sorry

end OMA.S_oeis_a374334
