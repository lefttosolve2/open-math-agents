import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro p k q r hp hodd hk hdvd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hdvd_p : p ∣ 1 + q ^ r := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    simp only [pow_zero] at hdvd_p
    have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd_p
    omega
  have hcop : q.Coprime p := by
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    have hpow : p ∣ q ^ r := dvd_pow hpq hr0
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hdvd_p
    exact hp.not_dvd_one h1
  refine ⟨Nat.pos_of_ne_zero hr0, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hzero : ((1 + q ^ r : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hdvd_p
    have hx_neg : (q : ZMod p) ^ r = -1 := by
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    have h2r : (q : ZMod p) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hx_neg]
      norm_num
    have hne1 : (q : ZMod p) ^ r ≠ 1 := by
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
      have : (q : ZMod p) ^ r = 0 := by rw [hq0, zero_pow hr0]
      rw [this] at hx_neg
      exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hx_neg.symm
    set d : ℕ := orderOf (q : ZMod p)
    have hd_dvd_2r : d ∣ 2 * r := orderOf_dvd_iff_pow_eq_one.mpr h2r
    have hd_ndvd_r : ¬ d ∣ r := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact hne1
    have hd_ne0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hd_dvd_2r
      omega
    have hd_dvd_p1 : d ∣ p - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx_ne0)
    have hval_gt : padicValNat 2 r < padicValNat 2 d := by
      by_contra hle
      push Not at hle
      have hfac_le : d.factorization ≤ r.factorization := by
        intro s
        by_cases hs : s = 2
        · subst hs
          simpa [Nat.factorization_def _ Nat.prime_two] using hle
        · have hle2r : d.factorization s ≤ (2 * r).factorization s :=
            (Nat.factorization_le_iff_dvd hd_ne0 (by omega)).mpr hd_dvd_2r s
          rw [Nat.factorization_mul (by decide : 2 ≠ 0) hr0, Finsupp.add_apply,
            Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hs), zero_add] at hle2r
          exact hle2r
      exact hd_ndvd_r ((Nat.factorization_le_iff_dvd hd_ne0 hr0).mp hfac_le)
    have hpow_dvd_d : 2 ^ (padicValNat 2 r + 1) ∣ d :=
      (Nat.pow_dvd_pow 2 hval_gt).trans pow_padicValNat_dvd
    exact hpow_dvd_d.trans hd_dvd_p1
  · have htot : p.totient = p - 1 := Nat.totient_prime hp
    have hpow_mod : q ^ r ≡ q ^ (r % (p - 1)) [MOD p] := by
      have hr_eq : r = r % (p - 1) + (p - 1) * (r / (p - 1)) :=
        (Nat.mod_add_div r (p - 1)).symm
      conv_lhs => rw [hr_eq, pow_add, pow_mul]
      have h1 : (q ^ (p - 1)) ^ (r / (p - 1)) ≡ 1 ^ (r / (p - 1)) [MOD p] := by
        rw [← htot]
        exact (Nat.ModEq.pow_totient hcop).pow _
      simpa using h1.mul_left (q ^ (r % (p - 1)))
    have hadd_mod : 1 + q ^ (r % (p - 1)) ≡ 1 + q ^ r [MOD p] :=
      hpow_mod.symm.add_left 1
    exact Nat.modEq_zero_iff_dvd.mp (hadd_mod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_p))
