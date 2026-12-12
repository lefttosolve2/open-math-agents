import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R1
import Mathlib
namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n = 2 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 ^ 19 → n ≠ 2 → (Nat.primeCounting n : ℝ) < Real.logIntegral (n : ℝ)
theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1.H1 := by
  intro h1 h2 n h2n h19
  by_cases h : n = 2
  · exact h1 n h2n h19 h
  · exact h2 n h2n h19 h
end OMA.R_SkewesNumber_skewes_crossover_known_bounds_R1_H1_R1
