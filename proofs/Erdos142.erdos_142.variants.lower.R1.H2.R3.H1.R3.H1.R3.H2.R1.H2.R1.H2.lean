import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1
import Mathlib

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro ε hε
  refine ⟨(Real.log 3) ^ ε, by positivity, ?_⟩
  intro j hj
  have h2 : 0 < ((2 ^ j : ℕ) : ℝ) := by positivity
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcast : (((3 ^ (2 ^ j) : ℕ) : ℝ)) = (3 : ℝ) ^ (2 ^ j) := by norm_num
  rw [hcast, Real.log_pow]
  have hmul := Real.mul_rpow h2.le h3.le (x := ((2 ^ j : ℕ) : ℝ)) (y := Real.log 3) (z := ε)
  rw [hmul, mul_comm]
