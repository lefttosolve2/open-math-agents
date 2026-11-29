import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1

-- Step Erdos396.erdos_396.R5.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5.H3.R1.H3.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R5_H3_R1_H3_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1
  intro B M T hB hM hT
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := by
    first
    | exact Nat.sqrt_le (M * T)
    | exact Nat.sqrt_le' (M * T)
    | nlinarith [Nat.sqrt_le' (M * T)]
  have h3 : 3 * B * Nat.sqrt (M * T) ≤ T := by
    by_contra hc
    push_neg at hc
    have h1 : T * T < (3 * B * Nat.sqrt (M * T)) * (3 * B * Nat.sqrt (M * T)) := Nat.mul_lt_mul'' hc hc
    have h4 : 9 * B ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) ≤ 9 * B ^ 2 * (M * T) :=
      Nat.mul_le_mul_left _ hs
    have h6 : (9 * B ^ 2 * M) * T ≤ T * T := Nat.mul_le_mul_right _ hT
    nlinarith
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hM9 : 9 * B ^ 2 ≤ 9 * B ^ 2 * M := Nat.le_mul_of_pos_right _ hM
  have hB3 : 3 * B ≤ T := by linarith
  have hkey : Nat.sqrt (M * T) + 1 ≤ T / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  omega

end ODStep_Erdos396_erdos_396_R5_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1.H1 := ODStep_Erdos396_erdos_396_R5_H3_R1_H3_R1_H1.leaf
