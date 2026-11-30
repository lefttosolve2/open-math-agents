import Mathlib

/-!
# A319906: Number of prime numbers of the form k^2 + k + 41 below 10^n

Source: https://oeis.org/A319906
Credit: @synrize

The OEIS entry (Amiram Eldar, 2018) counts, for `n >= 1`, the primes of the form
`k^2 + k + 41` that are below `10^n`.  The data line starts `0, 8, 31, 86, 221, 581, ...`;
the example in the entry is that for `k = 0, ..., 7` the values `41, 43, 47, 53, 61, 71,
83, 97` are prime and below `100`, so `a(2) = 8` (and `a(1) = 0` because all values exceed
`10`).

The formula formalised here is the Hardy-Littlewood Conjecture F prediction stated in the
entry:

  "According to Hardy and Littlewood's Conjecture F: a(n) ~ 2 * C * 10^(n/2)/(n*log(10)),
   where C = 3.319773... (Hardy-Littlewood constant for x^2+x+41, A221712)."

Reading of the source: `~` is asymptotic equivalence and `log` is the natural logarithm.
The constant `C` is the Hardy-Littlewood constant for the polynomial `x^2 + x + 41`; the
entry prints only its decimal digits, `3.319773...`, so it is used here literally as the
decimal `3319773/1000000` of the entry (cf. A221712 for the constant itself).

Conventions: `k` runs over the natural numbers, and the condition `k^2 + k + 41 < 10^n` is
checked in `ℕ`; `a 1 = 0` is reproduced because `k^2 + k + 41 >= 41 > 10`.  The asymptotic
is a `Filter.Tendsto` statement at infinity.
-/

namespace OMA.S_oeis_a319906

/-- A319906(n): the number of primes of the form `k^2 + k + 41` below `10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun k => Nat.Prime (k ^ 2 + k + 41))).card

/-- The Hardy-Littlewood constant `C` for `x^2 + x + 41`, as printed in the entry. -/
noncomputable def C : ℝ := 3319773 / 1000000

/-- Hardy and Littlewood's Conjecture F prediction for this sequence. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) /
        (2 * C * (10 : ℝ) ^ ((n : ℝ) / 2) / ((n : ℝ) * Real.log 10)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a319906
