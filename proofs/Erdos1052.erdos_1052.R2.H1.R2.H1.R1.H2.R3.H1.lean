import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

private lemma two_adic_and_fermat_of_dvd {p q e : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hdvd : p ∣ 1 + q ^ e) :
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 ∧ p ∣ 1 + q ^ (e % (p - 1)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have he0 : e ≠ 0 := by
    intro h0
    subst h0
    simp only [pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd
    omega
  have hcop : q.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    have hpow : p ∣ q ^ e := dvd_pow hpq he0
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hdvd
    exact hp.not_dvd_one h1
  constructor
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hzero : ((1 + q ^ e : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ e) p).mpr hdvd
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
        intro s
        by_cases hs : s = 2
        · subst hs
          simpa [Nat.factorization_def _ Nat.prime_two] using hle
        · have hle2e : d.factorization s ≤ (2 * e).factorization s :=
            (Nat.factorization_le_iff_dvd hd_ne0 (by omega)).mpr hd_dvd_2e s
          rw [Nat.factorization_mul (by decide : 2 ≠ 0) he0, Finsupp.add_apply,
            Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hs), zero_add] at hle2e
          exact hle2e
      exact hd_ndvd_e ((Nat.factorization_le_iff_dvd hd_ne0 he0).mp hfac_le)
    have hpow_dvd_d : 2 ^ (padicValNat 2 e + 1) ∣ d :=
      (Nat.pow_dvd_pow 2 hval_gt).trans pow_padicValNat_dvd
    exact hpow_dvd_d.trans hd_dvd_p1
  · have htot : p.totient = p - 1 := Nat.totient_prime hp
    have hpow_mod : q ^ e ≡ q ^ (e % (p - 1)) [MOD p] := by
      have he_eq : e = e % (p - 1) + (p - 1) * (e / (p - 1)) :=
        (Nat.mod_add_div e (p - 1)).symm
      conv_lhs => rw [he_eq, pow_add, pow_mul]
      have h1 : (q ^ (p - 1)) ^ (e / (p - 1)) ≡ 1 ^ (e / (p - 1)) [MOD p] := by
        rw [← htot]
        exact (Nat.ModEq.pow_totient hcop).pow _
      simpa using h1.mul_left (q ^ (e % (p - 1)))
    have hadd_mod : 1 + q ^ (e % (p - 1)) ≡ 1 + q ^ e [MOD p] :=
      hpow_mod.symm.add_left 1
    exact Nat.modEq_zero_iff_dvd.mp (hadd_mod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3.H1 := by
  intro p q r e f hp hodd hq_dvd hr_dvd
  obtain ⟨h2e, hqf⟩ := two_adic_and_fermat_of_dvd hp hodd hq_dvd
  obtain ⟨h2f, hrf⟩ := two_adic_and_fermat_of_dvd hp hodd hr_dvd
  refine ⟨?_, hqf, hrf⟩
  rcases le_total (padicValNat 2 e) (padicValNat 2 f) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]
