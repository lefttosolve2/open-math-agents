import Mathlib

/-!
# A188288 — lunar divisors of `11...1101` in base 2

Source: https://oeis.org/A188288

`a(n)` is the number of divisors, in lunar (dismal) arithmetic base 2, of the number whose
binary expansion is `n` digits `11...1101`, that is, of `2^n - 3`. The entry sets `a(0) = 0`,
`a(1) = 1` by convention and `a(2) = 0`, and from `n = 3` on counts the lunar divisors of
`2^n - 3`.

Lunar arithmetic: digits are added with `max` and multiplied with `min`. With binary digits
the lunar product of `d` and `q` has a `1` in position `k` exactly when some `i + j = k` has a
`1` in position `i` of `d` and a `1` in position `j` of `q`; this is the rule used below, and
`d` lunar-divides `m` when `d * q = m` for some lunar `q`.

The entry states: `a(1)=1 by convention. The g.f. is only a conjecture.` The conjectured
generating function is

`x + x^3/(1-x) + Sum over l >= 3 of x^l (1-x)^2 / (1 - 2x + x^(l-1) - x^l + x^(l+2))`,

an infinite sum in which the `l`-th summand is divisible by `x^l`, so every coefficient is a
finite sum and the series defined below is well defined.

Credit: @trnorga
-/

namespace OMA.S_oeis_a188288

/-- The `i`-th binary digit of `n`. -/
def bitAt (n i : ℕ) : ℕ := n / 2 ^ i % 2

/-- Lunar (dismal) multiplication in base 2: the digit in position `k` of the product is `1`
exactly when some `i + j = k` has a `1` in position `i` of `a` and in position `j` of `b`. -/
def lunarMul (a b : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (a + b + 1),
    if ((Finset.range (k + 1)).filter (fun i => bitAt a i * bitAt b (k - i) = 1)).Nonempty
    then 2 ^ k else 0

/-- `d` lunar-divides `n` when `d * q = n` for some lunar `q`. -/
def LunarDvd (d n : ℕ) : Prop := ∃ q : ℕ, lunarMul d q = n

/-- The number of lunar divisors of `n`. A lunar divisor never exceeds the number itself
(its leading digit position is at most that of the product), so ranging over `d ≤ n` loses
nothing. -/
noncomputable def lunarDivCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (fun d => LunarDvd d n)).card

/-- A188288: the number of lunar divisors of `2^n - 3` for `n >= 3`, with the entry's
conventions `a(0) = 0`, `a(1) = 1`, `a(2) = 0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | (m + 3) => lunarDivCount (2 ^ (m + 3) - 3)

/-- The `l`-th summand of the conjectured generating function. -/
noncomputable def gterm (l : ℕ) : PowerSeries ℚ :=
  PowerSeries.X ^ l * (1 - PowerSeries.X) ^ 2 *
    (1 - 2 * PowerSeries.X + PowerSeries.X ^ (l - 1) - PowerSeries.X ^ l +
      PowerSeries.X ^ (l + 2))⁻¹

/-- The tail of the conjectured generating function, `Sum over l >= 3`, coefficientwise. -/
noncomputable def gtail : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ l ∈ Finset.Icc 3 n, PowerSeries.coeff n (gterm l))

/-- The conjectured generating function of A188288. -/
theorem main : PowerSeries.mk (fun n => (a n : ℚ)) =
    PowerSeries.X + PowerSeries.X ^ 3 * (1 - PowerSeries.X)⁻¹ + gtail := by
  sorry

end OMA.S_oeis_a188288
