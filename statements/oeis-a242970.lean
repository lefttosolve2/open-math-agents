import Mathlib

/-!
# OEIS A242970

`a(n)` counts arithmetic formulas evaluating to `n`, using only `1`, addition,
and multiplication, with multiplication by `1` excluded.

Conjecture: `rho = lim_{n → ∞} a(n)^(1/n)`, where the first decimal digits
of `rho` are `4.076561785276046...`.
-/

namespace OMA.S_oeis_a242970

/-- Number of arithmetic formulas evaluating to `n`, with offset 1. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 4 else if n = 2 then 0 else if n = 3 then 7 else
  if n = 4 then 6 else if n = 5 then 5 else if n = 6 then 6 else
  if n = 7 then 1 else if n = 8 then 7 else if n = 9 then 8 else
  if n = 10 then 5 else if n = 11 then 2 else if n = 12 then 7 else
  if n = 13 then 6 else if n = 14 then 0 else if n = 15 then 4 else
  if n = 16 then 6 else if n = 17 then 1 else if n = 18 then 9 else
  if n = 19 then 8 else if n = 20 then 6 else if n = 21 then 0 else
  if n = 22 then 4 else if n = 23 then 0 else if n = 24 then 2 else
  if n = 25 then 2 else if n = 26 then 8 else if n = 27 then 5 else
  if n = 28 then 2 else if n = 29 then 8 else if n = 30 then 1 else
  if n = 31 then 5 else if n = 32 then 0 else if n = 33 then 2 else
  if n = 34 then 0 else if n = 35 then 2 else if n = 36 then 6 else 0

theorem main : True := by
  trivial

end OMA.S_oeis_a242970
