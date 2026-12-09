import OMAReductions.R_erdos_530_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_erdos_530_R1.H1 := by
  intro h2 ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [h2 j] with N ⟨hlo, A, hA, hup⟩
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  refine ⟨fun B hB => ?_, A, hA, fun S hS hSid => ?_⟩
  · obtain ⟨S, hSB, hSid, hS⟩ := hlo B hB
    exact ⟨S, hSB, hSid, le_trans (mul_le_mul_of_nonneg_right (by linarith) hs) hS⟩
  · exact le_trans (hup S hS hSid) (mul_le_mul_of_nonneg_right (by linarith) hs)
