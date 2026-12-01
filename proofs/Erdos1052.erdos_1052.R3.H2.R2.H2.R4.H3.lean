import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R4.H3
  refine ⟨3, ?_⟩
  intro n hn hmod
  have hpos : 0 < n := hn.2
  have hcard := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_card_le n hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hnotdvd4 : ¬ 4 ∣ n := by
    intro hd
    have hz : n % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hvle : padicValNat 2 n ≤ 1 := by
    by_contra hle
    have hge : 2 ≤ padicValNat 2 n := by omega
    have hdvd : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn0).mpr hge
    norm_num at hdvd
    exact hnotdvd4 hdvd
  omega
