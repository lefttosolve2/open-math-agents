import OMAReductions.R_oeis_a075855_R1
import Mathlib
namespace OMA.R_oeis_a075855_R1_H2_R1
open OMA.S_oeis_a075855
def H1 : Prop := ∀ k : ℕ, 0 < k → k = 1 → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)
def H2 : Prop := ∀ k : ℕ, 0 < k → k ≠ 1 → IsGreatest (lengths (2 * k) (2 * k)) (2 * k ^ 2 - k + 1)
theorem main : H1 → H2 → OMA.R_oeis_a075855_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h
end OMA.R_oeis_a075855_R1_H2_R1
