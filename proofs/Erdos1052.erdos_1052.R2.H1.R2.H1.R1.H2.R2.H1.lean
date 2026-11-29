import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H1 := by
  intro p q e hp hodd
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  haveI : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hdvd
    have he0 : e ≠ 0 := by
      intro h0
      subst h0
      simp only [pow_zero] at hdvd
      have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd
      omega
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
    have hdvd2 : orderOf (q : ZMod p) ∣ 2 * e :=
      orderOf_dvd_iff_pow_eq_one.mpr h2e
    have hndvd : ¬ orderOf (q : ZMod p) ∣ e := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact hne1
    have hne0 : orderOf (q : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd2
      omega
    exact ⟨hne0, hdvd2, hndvd⟩
  · rintro ⟨_, hdvd2, hndvd⟩
    have h2e : (q : ZMod p) ^ (2 * e) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd2
    have hne1 : (q : ZMod p) ^ e ≠ 1 := by
      intro h1
      exact hndvd (orderOf_dvd_iff_pow_eq_one.mpr h1)
    set m : ℕ := q ^ e
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have h2m : (q : ZMod p) ^ (2 * e) = 0 := by
        rw [mul_comm, pow_mul]
        have : ((q ^ e : ℕ) : ZMod p) = 0 := by
          change ((m : ℕ) : ZMod p) = 0
          simp [hm0]
        push_cast at this
        rw [this]
        simp
      rw [h2m] at h2e
      have h10 : ((1 : ℕ) : ZMod p) = 0 := by simpa using h2e.symm
      have hd1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h10
      exact hp.not_dvd_one hd1
    have hsq : ((m ^ 2 : ℕ) : ZMod p) = 1 := by
      have : (q : ZMod p) ^ (2 * e) = ((m ^ 2 : ℕ) : ZMod p) := by
        change (q : ZMod p) ^ (2 * e) = (((q ^ e) ^ 2 : ℕ) : ZMod p)
        push_cast
        rw [← pow_mul, mul_comm]
      rw [← this]
      exact h2e
    have hprod_eq : (m - 1) * (m + 1) + 1 = m ^ 2 := by
      zify [hm_pos]
      ring
    have hprod_zero : (((m - 1) * (m + 1) : ℕ) : ZMod p) = 0 := by
      have hcast : (((m - 1) * (m + 1) : ℕ) : ZMod p) + 1 = ((m ^ 2 : ℕ) : ZMod p) := by
        simpa using congrArg (fun k : ℕ => (k : ZMod p)) hprod_eq
      rw [hsq] at hcast
      exact add_right_cancel (hcast.trans (zero_add 1).symm)
    have hprod_dvd : p ∣ (m - 1) * (m + 1) :=
      (ZMod.natCast_eq_zero_iff _ p).mp hprod_zero
    rcases hp.dvd_mul.mp hprod_dvd with hdm1 | hdm2
    · have hm1_zero : ((m - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (m - 1) p).mpr hdm1
      have hm_eq1 : (q : ZMod p) ^ e = 1 := by
        have hadd : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
        have hc : ((m - 1 : ℕ) : ZMod p) + 1 = ((m : ℕ) : ZMod p) := by
          simpa using congrArg (fun k : ℕ => (k : ZMod p)) hadd
        rw [hm1_zero, zero_add] at hc
        simpa [m] using hc.symm
      exact absurd hm_eq1 hne1
    · simpa [m, add_comm] using hdm2
