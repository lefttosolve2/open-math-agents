import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib
-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro p m hp hm hdvd
  obtain ⟨c, rfl⟩ := hdvd
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hm
  rw [Nat.mul_div_cancel_left c hp.pos, Nat.factorization_mul hp.ne_zero hc,
    Finsupp.add_apply, hp.factorization_self]
  omega
