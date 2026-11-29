import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2.H1

Credit: @DPS0340
-/

namespace W14P_R2H1R3H2R1H1R3H2R2H1

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := by
  intro s hs
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hs p hp)
    exact one_div_le_one_div_of_le hp0 (by linarith)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp1 : (1 : ℚ) ≤ p := Nat.one_le_cast.mpr (hs p hp)
    have hp0 : (0 : ℚ) < p := by linarith
    have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by linarith
    rw [div_le_iff₀ hp0, mul_one_div]
    rw [show (2 : ℚ) / ((p : ℚ) + 1) * (p : ℚ) = (2 * (p : ℚ)) / ((p : ℚ) + 1) by ring]
    rw [le_div_iff₀ hp1_pos]
    linarith

end W14P_R2H1R3H2R1H1R3H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 :=
  W14P_R2H1R3H2R1H1R3H2R2H1.sol
