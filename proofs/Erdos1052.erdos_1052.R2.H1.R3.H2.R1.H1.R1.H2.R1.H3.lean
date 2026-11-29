import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H3 := by
  intro p e hp hp2
  refine ⟨?_, Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)⟩
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    exact even_iff_two_dvd.mp (by rw [add_comm]; exact hodd.pow.add_one)
  · exact (Nat.dvd_add_left (Nat.gcd_dvd_right (1 + p ^ e) (p ^ e))).mp (Nat.gcd_dvd_left _ _)
