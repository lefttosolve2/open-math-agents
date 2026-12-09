import Mathlib

/-!
# OEIS A213687: an Erdős–Straus decomposition for a polynomial family

Source: https://oeis.org/A213687

For every pair of nonnegative integers `k, t`, the integer
`p = 3 + 4*k + 7*t + 8*k*t` belongs to the sequence. The entry gives
an explicit decomposition of `4/p` into three positive unit fractions.
This is the claimed decomposition for the sequence, not the full
Erdős–Straus conjecture for every integer greater than one.
-/

namespace OMA.S_oeis_a213687

theorem main : ∀ k t : ℕ,
    let p : ℕ := 3 + 4*k + 7*t + 8*k*t
    let x : ℕ := 2*p*(1+k)
    let y : ℕ := (1+k)*(2*t+1)
    let z : ℕ := 2*(1+k)*(2*t+1)*p
    2 ≤ p ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  sorry

end OMA.S_oeis_a213687
