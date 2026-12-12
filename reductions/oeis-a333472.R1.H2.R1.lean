import OMAReductions.R_oeis_a333472_R1
import Mathlib

/-! Split at the least admissible prime. -/

namespace OMA.R_oeis_a333472_R1_H2_R1

open OMA.S_oeis_a333472
open PowerSeries

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p = 5 → ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ n k : ℕ, 0 < n → 0 < k → (p : ℤ) ^ (2 * k) ∣ a r s (n * p ^ k) - a r s (n * p ^ (k - 1))
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ 5 → ∀ r : ℕ, 0 < r → ∀ s : ℤ, ∀ n k : ℕ, 0 < n → 0 < k → (p : ℤ) ^ (2 * k) ∣ a r s (n * p ^ k) - a r s (n * p ^ (k - 1))
theorem main : H1 → H2 → OMA.R_oeis_a333472_R1.H2 := by
  intro hA hB p hp h5
  by_cases h : p = 5
  · exact hA p hp h5 h
  · exact hB p hp h5 h
end OMA.R_oeis_a333472_R1_H2_R1
