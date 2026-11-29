import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Credit: @diesimones
-- H3 := ∀ (a b : EuclideanSpace ℝ (Fin 2)), a ≠ b → ∀ c : ℝ, c ≠ 0 → a + c • (b - a) ≠ a

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h0 : c • (b - a) = 0 := by
    have := congrArg (· - a) h
    simpa using this
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact hc h1
  · exact hab (sub_eq_zero.mp h1).symm

