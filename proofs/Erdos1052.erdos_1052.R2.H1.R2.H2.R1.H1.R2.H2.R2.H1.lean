import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R2.H1
-- Credit: @Lexovian

private lemma not_two_dvd_ordCompl {d : ℕ} (hd_ne : d ≠ 0) : ¬ 2 ∣ ordCompl[2] d := by
  intro h2
  obtain ⟨k, hk⟩ := h2
  have hfac : 2 ^ d.factorization 2 * ordCompl[2] d = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have h2pow : 2 ^ (d.factorization 2 + 1) ∣ d :=
    ⟨k, by
      calc d = 2 ^ d.factorization 2 * ordCompl[2] d := hfac.symm
        _ = 2 ^ d.factorization 2 * (2 * k) := by rw [hk]
        _ = 2 ^ (d.factorization 2 + 1) * k := by ring⟩
  have hle : d.factorization 2 + 1 ≤ padicValNat 2 d := (padicValNat_dvd_iff_le hd_ne).mp h2pow
  rw [← Nat.factorization_def d Nat.prime_two] at hle
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro p q r hp hp2 hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    have hge := hp.two_le
    omega
  have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hd2
    have hge := hp.two_le
    omega
  have hz : ((1 + q ^ r : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdvd
  push_cast at hz
  have hqr_neg : (q : ZMod p) ^ r = -1 := by
    calc (q : ZMod p) ^ r = (1 + (q : ZMod p) ^ r) - 1 := by ring
      _ = 0 - 1 := by rw [hz]
      _ = -1 := by ring
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro hq0
    rw [hq0, zero_pow hr.ne'] at hqr_neg
    have h10 : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -((-1 : ZMod p)) := by ring
        _ = -(0 : ZMod p) := by rw [← hqr_neg]
        _ = 0 := by ring
    exact one_ne_zero h10
  set d := orderOf (q : ZMod p)
  have h2r_one : (q : ZMod p) ^ (2 * r) = 1 := by
    rw [mul_comm 2 r, pow_mul, hqr_neg]
    ring
  have hd_2r : d ∣ 2 * r := orderOf_dvd_of_pow_eq_one h2r_one
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd_2r
    omega
  have hd_not_r : ¬ d ∣ r := by
    intro hdr
    have hqr_one : (q : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdr
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + (q : ZMod p) ^ r := by rw [hqr_one]; ring
        _ = 0 := hz
    exact h2_ne_zero h20
  have hd_pm1 : d ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne)
  have hpow_dvd_d : 2 ^ (padicValNat 2 r + 1) ∣ d := by
    by_contra hnd
    have hv_le : d.factorization 2 ≤ padicValNat 2 r := by
      by_contra hgt
      have hge : padicValNat 2 r + 1 ≤ d.factorization 2 := by omega
      have hfac_d : 2 ^ d.factorization 2 * ordCompl[2] d = d :=
        Nat.ordProj_mul_ordCompl_eq_self d 2
      have hdvd_pow : 2 ^ (padicValNat 2 r + 1) ∣ 2 ^ d.factorization 2 :=
        Nat.pow_dvd_pow 2 hge
      have hdvd_d : 2 ^ (padicValNat 2 r + 1) ∣ d := by
        rw [← hfac_d]
        exact dvd_mul_of_dvd_left hdvd_pow _
      exact hnd hdvd_d
    have hfac_r : 2 ^ padicValNat 2 r * ordCompl[2] r = r := by
      simpa [Nat.factorization_def r Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self r 2
    have h2v_r : 2 ^ d.factorization 2 ∣ r := by
      rw [← hfac_r]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hv_le) _
    have hfac_d : 2 ^ d.factorization 2 * ordCompl[2] d = d :=
      Nat.ordProj_mul_ordCompl_eq_self d 2
    have hord_d : ordCompl[2] d ∣ d :=
      ⟨2 ^ d.factorization 2, (hfac_d.symm).trans (mul_comm _ _)⟩
    have hord_2r : ordCompl[2] d ∣ 2 * r := dvd_trans hord_d hd_2r
    have hcop2 : Nat.Coprime (ordCompl[2] d) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_ordCompl hd_ne)).symm
    have hord_r : ordCompl[2] d ∣ r := hcop2.dvd_of_dvd_mul_left hord_2r
    have hcop_pow : Nat.Coprime (2 ^ d.factorization 2) (ordCompl[2] d) :=
      Nat.Coprime.pow_left _ hcop2.symm
    have hdr_all : d ∣ r := by
      rw [← hfac_d]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd h2v_r hord_r
    exact hd_not_r hdr_all
  exact dvd_trans hpow_dvd_d hd_pm1
