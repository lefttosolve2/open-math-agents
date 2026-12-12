import OMAReductions.R_oeis_a249903_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a249903_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 2 < n → (2 * n - 1).Prime → (2 * n + 1).Prime → n = 3 → 3 ∣ n
def H2 : Prop := ∀ n : ℕ, 2 < n → (2 * n - 1).Prime → (2 * n + 1).Prime → n ≠ 3 → 3 ∣ n
theorem main : H1 → H2 → OMA.R_oeis_a249903_R2.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 3
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_oeis_a249903_R2_H2_R1
