import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R1.H2.R3.H1
-- Credit: @mjsechrest2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hdvd hm
  haveI : Fact p.Prime := ⟨hp⟩
  have hq : m / p ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' hdvd
    rw [h0, mul_zero] at this
    exact hm this.symm
  conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
  rw [padicValNat.mul hp.ne_zero hq, padicValNat.self hp.one_lt, add_comm]
