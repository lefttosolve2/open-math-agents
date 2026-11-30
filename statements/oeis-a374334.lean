import Mathlib

/-!
# A374334: the Bailey-Borwein conjecture on the hexadecimal digits of Pi

Source: https://oeis.org/A374334
Credit: @Jakeybakeypants

The entry lists the numerators of the rational numbers x(n) defined by
  x(0) = 0,
  x(n) = (16*x(n-1) + (120*n^2 - 89*n + 16)/(512*n^4 - 1024*n^3 + 712*n^2 - 206*n + 21)) mod 1.
Comments section:
  The present sequence gives the numerators of the associated sequence (with
  b = 2) for alpha = Pi. See Bailey and Borwein (2005), p. 505. In the same
  paper, on p. 513, they conjecture that, for n >= 1,
  y(n) = floor(16*x(n)) = A062964(n+1).
A062964 (offset 1) is Pi in hexadecimal, 3, 2, 4, 3, 15, 6, 10, 8, ..., so
A062964(n+1) is the n-th hexadecimal digit of Pi after the point, which equals
floor(16^n * Pi) mod 16.

Formalization.
* `x n` is the rational number x(n); `Int.fract` is reduction mod 1. The
  denominator 512*n^4 - 1024*n^3 + 712*n^2 - 206*n + 21 equals
  (8n-7)(8n-3)(4n-1)(2n-1) and never vanishes at an integer.
* `main`: for every n >= 1, floor(16*x(n)) is the n-th hexadecimal digit of Pi
  after the point. Check: x(1) = 2/15 and floor(32/15) = 2 = A062964(2).
-/

namespace OMA.S_oeis_a374334

/-- The Bailey-Borwein sequence x(n) for Pi in base 16. -/
def x : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    let m : ℚ := (n : ℚ) + 1
    Int.fract (16 * x n +
      (120 * m ^ 2 - 89 * m + 16) /
        (512 * m ^ 4 - 1024 * m ^ 3 + 712 * m ^ 2 - 206 * m + 21))

theorem main :
    ∀ n : ℕ, 1 ≤ n → ⌊16 * x n⌋ = ⌊(16 : ℝ) ^ n * Real.pi⌋ % 16 := by
  sorry

end OMA.S_oeis_a374334
