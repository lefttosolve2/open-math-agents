import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2
import Mathlib

private lemma two_adic_step {d e : ℕ} (hd0 : d ≠ 0) (he0 : e ≠ 0) (hd2 : d ∣ 2 * e) (hnd : ¬ d ∣ e) :
    2 ^ (padicValNat 2 e + 1) ∣ d := by
  rw [← Nat.factorization_def e Nat.prime_two]
  have hgt : e.factorization 2 < d.factorization 2 := by
    by_contra hnot
    push Not at hnot
    have hpow_dvd : 2 ^ d.factorization 2 ∣ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization he0).mpr hnot
    have hodd_dvd : ordCompl[2] d ∣ 2 * e := (Nat.ordCompl_dvd d 2).trans hd2
    have hcop : Nat.Coprime (ordCompl[2] d) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hd0)).symm
    have hodd_e : ordCompl[2] d ∣ e := hcop.dvd_of_dvd_mul_left hodd_dvd
    have hcop_pow : Nat.Coprime (2 ^ d.factorization 2) (ordCompl[2] d) :=
      (hcop.symm).pow_left (d.factorization 2)
    have hprod : 2 ^ d.factorization 2 * ordCompl[2] d = d :=
      Nat.ordProj_mul_ordCompl_eq_self d 2
    exact hnd (hprod ▸ hcop_pow.mul_dvd_of_dvd_of_dvd hpow_dvd hodd_e)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr (by omega)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro p q r hp hodd hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hz : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hneg : (q : ZMod p) ^ r = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hpow2 : (q : ZMod p) ^ (2 * r) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow2
    exact zero_ne_one hpow2
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hord_pos : 0 < orderOf (q : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, hfermat⟩)
  have hd2 : orderOf (q : ZMod p) ∣ 2 * r := orderOf_dvd_iff_pow_eq_one.mpr hpow2
  have hord_fermat : orderOf (q : ZMod p) ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hfermat
  have hnd : ¬ orderOf (q : ZMod p) ∣ r := by
    intro hd
    have h1 : (-1 : ZMod p) = 1 := hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd
    have h2z : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [h1]
        _ = 0 := add_neg_cancel 1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1' | h2'
    · exact hp.ne_one h1'
    · exact hodd h2'
  exact (two_adic_step hord_pos.ne' hrpos.ne' hd2 hnd).trans hord_fermat
