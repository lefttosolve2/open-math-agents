import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib

namespace E1052P50436

lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ((2 : ZMod p)) ≠ 0 := by
  have hdvd : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide) h
    have hgt := hp.two_le
    omega
  simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr hdvd

end E1052P50436

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q e hp hp2 hdvd2
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd1 : p ∣ 1 + q ^ e := dvd_trans (dvd_pow_self p (by decide)) hdvd2
  have h2ne : (2 : ZMod p) ≠ 0 := E1052P50436.two_ne_zero_zmod hp hp2
  have hqe : (q : ZMod p) ^ e = -1 := by
    have hz : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hdvd1
    push_cast at hz
    linear_combination hz
  have he0 : e ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hqe
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [hqe]
        _ = 0 := by ring
    exact h2ne h20
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow he0] at hqe
    have : (1 : ZMod p) = 0 := by
      calc (1 : ZMod p) = -(-1) := by ring
        _ = -0 := by rw [← hqe]
        _ = 0 := by ring
    exact one_ne_zero this
  have hflt : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  set d := orderOf (q : ZMod p)
  have hd2e : d ∣ 2 * e := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hqe]
    norm_num
  have hdne : ¬ d ∣ e := by
    intro he
    rw [orderOf_dvd_iff_pow_eq_one] at he
    have h1m1 : (1 : ZMod p) = -1 := he.symm.trans hqe
    have h20 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [h1m1]
        _ = 0 := by ring
    exact h2ne h20
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd2e
    omega
  have hdp : d ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hflt
  have h2d : 2 ^ (padicValNat 2 e + 1) ∣ d := by
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hd0]
    have hnotle : ¬ d.factorization ≤ e.factorization := by
      rwa [Nat.factorization_le_iff_dvd hd0 he0]
    have hle2 : d.factorization ≤ (2 * e).factorization :=
      (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (by decide) he0)).mpr hd2e
    by_contra hlt
    apply hnotle
    intro r
    by_cases hr2 : r = 2
    · subst hr2
      have hfac2 : e.factorization 2 = padicValNat 2 e := Nat.factorization_def e Nat.prime_two
      omega
    · have h2r : (2 : ℕ).factorization r = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2)]
      have hmul : (2 * e).factorization r = e.factorization r := by
        rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, h2r, zero_add]
      exact (hle2 r).trans_eq hmul
  have hnpq : ¬ p ∣ q := by
    intro hpq
    have hpqe : p ∣ q ^ e := dvd_pow hpq he0
    have hp1 : p ∣ 1 := (Nat.dvd_add_iff_left hpqe).mpr hdvd1
    exact hp.not_dvd_one hp1
  have hc : Nat.Coprime q (p ^ 2) := ((hp.coprime_iff_not_dvd.mpr hnpq).symm).pow_right 2
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let u : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime q hc
  have hu_pow : u ^ Fintype.card (ZMod (p ^ 2))ˣ = 1 := pow_card_eq_one
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    ring
  rw [ZMod.card_units_eq_totient, htot] at hu_pow
  have hq_euler : (q : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    simpa [u, Units.val_pow_eq_pow_val] using congr_arg Units.val hu_pow
  have heuler_dvd : p ^ 2 ∣ 1 + q ^ (e % (p * (p - 1))) := by
    have hz2 : ((1 + q ^ e : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ e) (p ^ 2)).mpr hdvd2
    push_cast at hz2
    have hdiv := (Nat.div_add_mod e (p * (p - 1))).symm
    have hpow : (q : ZMod (p ^ 2)) ^ e = (q : ZMod (p ^ 2)) ^ (e % (p * (p - 1))) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, hq_euler, one_pow, one_mul]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rwa [← hpow]
  exact ⟨dvd_trans h2d hdp, heuler_dvd⟩
