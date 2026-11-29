import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q e hp hodd hdvd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hdvd_p : p ∣ 1 + q ^ e := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd
  have he0 : e ≠ 0 := by
    intro h0
    subst h0
    simp only [pow_zero] at hdvd_p
    have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd_p
    omega
  have hcop_p : q.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    have hpow : p ∣ q ^ e := dvd_pow hpq he0
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hdvd_p
    exact hp.not_dvd_one h1
  constructor
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hzero : ((1 + q ^ e : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hdvd_p
    have hx_neg : (q : ZMod p) ^ e = -1 := by
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    have h2e : (q : ZMod p) ^ (2 * e) = 1 := by
      rw [mul_comm, pow_mul, hx_neg]
      norm_num
    have hne1 : (q : ZMod p) ^ e ≠ 1 := by
      intro h1
      rw [hx_neg] at h1
      have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
        have : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) h1
        simpa [one_add_one_eq_two] using this.symm
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    have hx_ne0 : (q : ZMod p) ≠ 0 := by
      intro hq0
      have : (q : ZMod p) ^ e = 0 := by rw [hq0, zero_pow he0]
      rw [this] at hx_neg
      exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hx_neg.symm
    set d : ℕ := orderOf (q : ZMod p)
    have hd_dvd_2e : d ∣ 2 * e := orderOf_dvd_iff_pow_eq_one.mpr h2e
    have hd_ndvd_e : ¬ d ∣ e := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact hne1
    have hd_ne0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hd_dvd_2e
      omega
    have hd_dvd_p1 : d ∣ p - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx_ne0)
    have hval_gt : padicValNat 2 e < padicValNat 2 d := by
      by_contra hle
      push Not at hle
      have hfac_le : d.factorization ≤ e.factorization := by
        intro r
        by_cases hr : r = 2
        · subst hr
          simpa [Nat.factorization_def _ Nat.prime_two] using hle
        · have hle2e : d.factorization r ≤ (2 * e).factorization r :=
            (Nat.factorization_le_iff_dvd hd_ne0 (by omega)).mpr hd_dvd_2e r
          rw [Nat.factorization_mul (by decide : 2 ≠ 0) he0, Finsupp.add_apply,
            Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr), zero_add] at hle2e
          exact hle2e
      exact hd_ndvd_e ((Nat.factorization_le_iff_dvd hd_ne0 he0).mp hfac_le)
    have hpow_dvd_d : 2 ^ (padicValNat 2 e + 1) ∣ d :=
      (Nat.pow_dvd_pow 2 hval_gt).trans pow_padicValNat_dvd
    exact hpow_dvd_d.trans hd_dvd_p1
  · have hcop_p2 : q.Coprime (p ^ 2) := hcop_p.pow_right 2
    have htot : (p ^ 2).totient = p * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
      simp [mul_comm]
    have hpow_mod : q ^ e ≡ q ^ (e % (p * (p - 1))) [MOD p ^ 2] := by
      have he_eq : e = e % (p * (p - 1)) + (p * (p - 1)) * (e / (p * (p - 1))) :=
        (Nat.mod_add_div e (p * (p - 1))).symm
      conv_lhs => rw [he_eq, pow_add, pow_mul]
      have h1 : (q ^ (p * (p - 1))) ^ (e / (p * (p - 1))) ≡ 1 ^ (e / (p * (p - 1))) [MOD p ^ 2] := by
        rw [← htot]
        exact (Nat.ModEq.pow_totient hcop_p2).pow _
      simpa using h1.mul_left (q ^ (e % (p * (p - 1))))
    have hadd_mod : 1 + q ^ (e % (p * (p - 1))) ≡ 1 + q ^ e [MOD p ^ 2] :=
      hpow_mod.symm.add_left 1
    exact Nat.modEq_zero_iff_dvd.mp (hadd_mod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
