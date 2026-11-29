import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1
open Finset


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R2_H3_R1.H1 := by
  intro p n _ ⟨r, h⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
