import Mathlib

/-!
# OEIS A066001: Sum of digits of 5^n

Source: https://oeis.org/A066001
Credit: @max-otc

Claim: a(n) = digit sum of 5^n (offset 0) satisfies a(n) ~ 4.5 * log_10(5) * n, a(n) mod 9 is periodic with period (1,5,7,8,4,2), no term is divisible by 3, and a(n) ≡ (-1)^n (mod 3). The statement is the conjunction of these four, for all n ≥ 0.
Not stated here: the remarks about fluctuations of about 1% for n between 10^3 and 10^4 and the numerical values of a(10^3) and a(10^4) (heuristic).
-/

namespace OMA.S_oeis_a066001

/-- Sum of the decimal digits of `5^n`. -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (5 ^ n)).sum

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => (9 / 2 : ℝ) * Real.logb 10 5 * (n : ℝ)) ∧
    (∀ n : ℕ, a n % 9 = [1, 5, 7, 8, 4, 2].getD (n % 6) 0) ∧
    (∀ n : ℕ, ¬ 3 ∣ a n) ∧
    (∀ n : ℕ, (a n : ℤ) ≡ (-1) ^ n [ZMOD 3]) := by
  sorry

end OMA.S_oeis_a066001
