import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3.H1: for p ∣ m, m ≠ 0: v_p(m) = v_p(m / p) + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hd hm
  haveI := Fact.mk hp
  obtain ⟨c, rfl⟩ := hd
  have hc : c ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left c hp.pos, padicValNat.mul hp.ne_zero hc, padicValNat_self]
  ring
