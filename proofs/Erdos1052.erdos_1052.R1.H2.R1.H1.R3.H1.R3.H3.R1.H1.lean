import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1.H1 := by
  intro a z hz hz2 d hdpos heven hda hodd
  haveI : Fact z.Prime := ⟨hz⟩
  have h2d : 2 * d = orderOf (2 : ZMod z) := by
    rcases heven with ⟨k, hk⟩
    dsimp [d]
    omega
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h0
    have hdvd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hdvd
    exact hz2 this
  have h2d_dvd : 2 * d ∣ z - 1 := by
    rw [h2d]
    have hpow : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    exact orderOf_dvd_of_pow_eq_one hpow
  have h2d_le : 2 * d + 1 ≤ z := by
    have hz_ge : 2 ≤ z := hz.two_le
    have := Nat.le_of_dvd (by omega : 0 < z - 1) h2d_dvd
    omega
  have hfac2 : d.factorization 2 = a.factorization 2 := by
    have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
    have hq_odd : ¬ 2 ∣ a / d := by rcases hodd with ⟨k, hk⟩; omega
    have hq_ne : a / d ≠ 0 := by
      intro h0; rw [h0] at hq_odd; exact hq_odd (by simp)
    conv_rhs => rw [ha_eq]
    rw [Nat.factorization_mul hdpos.ne' hq_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_odd, add_zero]
  have hpow_le : 2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
    rw [← hfac2, pow_succ']
    have h1 : 2 ^ d.factorization 2 ≤ d := Nat.le_of_dvd hdpos (Nat.ordProj_dvd d 2)
    omega
  exact ⟨h2d_dvd, h2d_le, hfac2, hpow_le⟩
