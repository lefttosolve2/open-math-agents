import Mathlib

/-!
# The first seven quartic evaluations

Source: https://math.stackexchange.com/questions/3839696
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question studies the quartic formed from three divisor-sum moments and
lists its first examples. We evaluate each of the first seven displayed
quartics at its defining odd integer, from 3 through 15.
-/

namespace OMA.S_mse_3839696

def sigma (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)

def moment (n i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range ((n-1)/2),
    (j+1 : ℤ)^i * sigma (j+1) * sigma (n-(j+1))

def quartic (n : ℕ) (x : ℤ) : ℤ :=
  x^4 - x^3 + 12 * moment n 0 * x^2 - 60 * moment n 1 * x + 60 * moment n 2

theorem main :
    quartic 3 3 = 18 ∧ quartic 5 5 = 200 ∧ quartic 7 7 = 882 ∧
    quartic 9 9 = 1620 ∧ quartic 11 11 = 6050 ∧ quartic 13 13 = 12168 ∧
    quartic 15 15 = 9450 := by
  sorry

end OMA.S_mse_3839696