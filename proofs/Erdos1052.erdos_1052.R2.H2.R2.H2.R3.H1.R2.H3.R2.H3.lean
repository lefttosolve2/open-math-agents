import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2.H3 | PR 95063 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2.H3 := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, he.add_one⟩
  rw [add_comm, ← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr he.add_one
