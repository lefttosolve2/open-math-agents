import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R3.H3.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro p m hp hm hpm
  obtain ⟨k, rfl⟩ := hpm
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left k hp.pos, Nat.factorization_mul hp.ne_zero hk, Finsupp.add_apply,
    hp.factorization_self]
  ring
