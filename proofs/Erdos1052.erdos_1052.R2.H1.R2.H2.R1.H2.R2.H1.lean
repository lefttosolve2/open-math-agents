import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro p k q r hp hodd hk
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpk_ge3 : 3 ≤ p ^ k := by
    calc
      3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  constructor
  · intro hdvd
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      simp only [pow_zero] at hdvd
      have hle := Nat.le_of_dvd (by decide : 0 < 1 + 1) hdvd
      omega
    have hzero : ((1 + q ^ r : ℕ) : ZMod (p ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + q ^ r) (p ^ k)).mpr hdvd
    have hx_neg : (q : ZMod (p ^ k)) ^ r = -1 := by
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_right hzero
    have h2r : (q : ZMod (p ^ k)) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hx_neg]
      norm_num
    have hne1 : (q : ZMod (p ^ k)) ^ r ≠ 1 := by
      intro h1
      rw [hx_neg] at h1
      have h2zero : ((2 : ℕ) : ZMod (p ^ k)) = 0 := by
        have : (-1 : ZMod (p ^ k)) + 1 = 1 + 1 := congrArg (· + 1) h1
        simpa [one_add_one_eq_two] using this.symm
      have hd2 : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp h2zero
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    have hdvd2 : orderOf (q : ZMod (p ^ k)) ∣ 2 * r :=
      orderOf_dvd_iff_pow_eq_one.mpr h2r
    have hndvd : ¬ orderOf (q : ZMod (p ^ k)) ∣ r := by
      rw [orderOf_dvd_iff_pow_eq_one]
      exact hne1
    have hne0 : orderOf (q : ZMod (p ^ k)) ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd2
      omega
    exact ⟨hne0, hdvd2, hndvd⟩
  · rintro ⟨_, hdvd2, hndvd⟩
    have h2r : (q : ZMod (p ^ k)) ^ (2 * r) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdvd2
    have hne1 : (q : ZMod (p ^ k)) ^ r ≠ 1 := by
      intro h1
      exact hndvd (orderOf_dvd_iff_pow_eq_one.mpr h1)
    set m : ℕ := q ^ r
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have h2m : (q : ZMod (p ^ k)) ^ (2 * r) = 0 := by
        rw [mul_comm, pow_mul]
        have : ((q ^ r : ℕ) : ZMod (p ^ k)) = 0 := by
          change ((m : ℕ) : ZMod (p ^ k)) = 0
          simp [hm0]
        push_cast at this
        rw [this]
        simp
      rw [h2m] at h2r
      have h10 : ((1 : ℕ) : ZMod (p ^ k)) = 0 := by simpa using h2r.symm
      have hd1 : p ^ k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p ^ k)).mp h10
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hd1
      omega
    have hsq : ((m ^ 2 : ℕ) : ZMod (p ^ k)) = 1 := by
      have : (q : ZMod (p ^ k)) ^ (2 * r) = ((m ^ 2 : ℕ) : ZMod (p ^ k)) := by
        change (q : ZMod (p ^ k)) ^ (2 * r) = (((q ^ r) ^ 2 : ℕ) : ZMod (p ^ k))
        push_cast
        rw [← pow_mul, mul_comm]
      rw [← this]
      exact h2r
    have hprod_eq : (m - 1) * (m + 1) + 1 = m ^ 2 := by
      zify [hm_pos]
      ring
    have hprod_zero : (((m - 1) * (m + 1) : ℕ) : ZMod (p ^ k)) = 0 := by
      have hcast : (((m - 1) * (m + 1) : ℕ) : ZMod (p ^ k)) + 1 = ((m ^ 2 : ℕ) : ZMod (p ^ k)) := by
        simpa using congrArg (fun t : ℕ => (t : ZMod (p ^ k))) hprod_eq
      rw [hsq] at hcast
      exact add_right_cancel (hcast.trans (zero_add 1).symm)
    have hprod_dvd : p ^ k ∣ (m - 1) * (m + 1) :=
      (ZMod.natCast_eq_zero_iff _ (p ^ k)).mp hprod_zero
    have hnotboth : ¬ (p ∣ m - 1 ∧ p ∣ m + 1) := by
      rintro ⟨hd1, hd2⟩
      have hsub : (m + 1) - (m - 1) = 2 := by omega
      have hd2' : p ∣ 2 := by
        rw [← hsub]
        exact Nat.dvd_sub hd2 hd1
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2'
      omega
    by_cases hpm1 : p ∣ m - 1
    · have hnp : ¬ p ∣ m + 1 := fun h => hnotboth ⟨hpm1, h⟩
      have hcop : (p ^ k).Coprime (m + 1) :=
        (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
      have hdm1 : p ^ k ∣ m - 1 := hcop.dvd_of_dvd_mul_right hprod_dvd
      have hm1_zero : ((m - 1 : ℕ) : ZMod (p ^ k)) = 0 :=
        (ZMod.natCast_eq_zero_iff (m - 1) (p ^ k)).mpr hdm1
      have hm_eq1 : (q : ZMod (p ^ k)) ^ r = 1 := by
        have hadd : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
        have hc : ((m - 1 : ℕ) : ZMod (p ^ k)) + 1 = ((m : ℕ) : ZMod (p ^ k)) := by
          simpa using congrArg (fun t : ℕ => (t : ZMod (p ^ k))) hadd
        rw [hm1_zero, zero_add] at hc
        simpa [m] using hc.symm
      exact absurd hm_eq1 hne1
    · have hcop : (p ^ k).Coprime (m - 1) :=
        (hp.coprime_iff_not_dvd.mpr hpm1).pow_left k
      have hdm2 : p ^ k ∣ m + 1 := hcop.dvd_of_dvd_mul_left hprod_dvd
      simpa [m, add_comm] using hdm2
