import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3.H1 := by
  intro p a hp hodd hdvd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have ha0 : a ≠ 0 := by
    intro h0
    subst h0
    simp only [pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd
    omega
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  refine ⟨Nat.pos_of_ne_zero ha0, ?_, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hzero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
    have hx_neg : (2 : ZMod p) ^ a = -1 := by
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have h2a : (2 : ZMod p) ^ (2 * a) = 1 := by
      rw [mul_comm, pow_mul, hx_neg]
      norm_num
    have hne1 : (2 : ZMod p) ^ a ≠ 1 := by
      intro h1
      rw [hx_neg] at h1
      have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
        have : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) h1
        simpa [one_add_one_eq_two] using this.symm
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    have hx_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    set d : ℕ := orderOf (2 : ZMod p)
    have hd_dvd_2a : d ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr h2a
    have hd_ndvd_a : ¬ d ∣ a := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact hne1
    have hd_ne0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hd_dvd_2a
      omega
    have hd_dvd_p1 : d ∣ p - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx_ne0)
    have hval_gt : padicValNat 2 a < padicValNat 2 d := by
      by_contra hle
      push Not at hle
      have hfac_le : d.factorization ≤ a.factorization := by
        intro s
        by_cases hs : s = 2
        · subst hs
          simpa [Nat.factorization_def _ Nat.prime_two] using hle
        · have hle2a : d.factorization s ≤ (2 * a).factorization s :=
            (Nat.factorization_le_iff_dvd hd_ne0 (by omega)).mpr hd_dvd_2a s
          rw [Nat.factorization_mul (by decide : 2 ≠ 0) ha0, Finsupp.add_apply,
            Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hs), zero_add] at hle2a
          exact hle2a
      exact hd_ndvd_a ((Nat.factorization_le_iff_dvd hd_ne0 ha0).mp hfac_le)
    have hpow_dvd_d : 2 ^ (padicValNat 2 a + 1) ∣ d :=
      (Nat.pow_dvd_pow 2 hval_gt).trans pow_padicValNat_dvd
    exact hpow_dvd_d.trans hd_dvd_p1
  · have htot : p.totient = p - 1 := Nat.totient_prime hp
    have hpow_mod : 2 ^ a ≡ 2 ^ (a % (p - 1)) [MOD p] := by
      have ha_eq : a = a % (p - 1) + (p - 1) * (a / (p - 1)) :=
        (Nat.mod_add_div a (p - 1)).symm
      conv_lhs => rw [ha_eq, pow_add, pow_mul]
      have h1 : (2 ^ (p - 1)) ^ (a / (p - 1)) ≡ 1 ^ (a / (p - 1)) [MOD p] := by
        rw [← htot]
        exact (Nat.ModEq.pow_totient hcop).pow _
      simpa using h1.mul_left (2 ^ (a % (p - 1)))
    have hadd_mod : 2 ^ (a % (p - 1)) + 1 ≡ 2 ^ a + 1 [MOD p] :=
      hpow_mod.symm.add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hadd_mod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
