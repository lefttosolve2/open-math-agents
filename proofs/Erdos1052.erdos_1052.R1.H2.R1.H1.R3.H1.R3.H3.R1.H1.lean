import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos1052_Up77584_H1

theorem solution_aux :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1.H1 := by
  intro a z hz hz2 d hd_pos hord_ev hd_dvd hdiv_odd
  haveI : Fact z.Prime := ⟨hz⟩
  have h2d_eq : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨k, hk⟩ := hord_ev
    dsimp only [d]
    omega
  have h2_ne0 : (2 : ZMod z) ≠ 0 := by
    intro h0
    have hzdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h0)
    have hle : z ≤ 2 := Nat.le_of_dvd (by norm_num) hzdvd
    have hge : 2 ≤ z := hz.two_le
    omega
  have hpow1 : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have h2d_dvd : 2 * d ∣ z - 1 := by
    rw [h2d_eq]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hz3 : 3 ≤ z := by have := hz.two_le; omega
  have h2d_le : 2 * d + 1 ≤ z := by
    have hle := Nat.le_of_dvd (by omega : 0 < z - 1) h2d_dvd
    omega
  have hdiv_pos : 0 < a / d := by
    obtain ⟨m, hm⟩ := hdiv_odd
    omega
  have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd
  have hnot2_div : ¬ 2 ∣ a / d := by
    intro h2
    obtain ⟨m, hm⟩ := hdiv_odd
    obtain ⟨k, hk⟩ := h2
    omega
  have hv2_eq : d.factorization 2 = a.factorization 2 := by
    rw [← ha_eq, Nat.factorization_mul hd_pos.ne' hdiv_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2_div, add_zero]
  have hceil : 2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
    have hpow_le : 2 ^ d.factorization 2 ≤ d :=
      Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d 2)
    rw [hv2_eq] at hpow_le
    rw [pow_succ']
    omega
  exact ⟨h2d_dvd, h2d_le, hv2_eq, hceil⟩

end OMA.Proof_Erdos1052_Up77584_H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1.H1 :=
  OMA.Proof_Erdos1052_Up77584_H1.solution_aux
