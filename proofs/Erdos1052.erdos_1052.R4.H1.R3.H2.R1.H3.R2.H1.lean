import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2

-- Step Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R1.H3.R2
-- Credit: @josusanmartin
-- With x = p ^ (3 ^ (v - 1)), x ^ 2 - x + 1 is above 3 and not divisible by 9, so it has a prime factor q other than 3, and p has order exactly 2 * 3 ^ v modulo q.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2.H1 := by
  intro p e hp he hv
  set v := padicValNat 3 e with hvdef
  obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have hw1 : 1 ≤ w := by omega
  obtain ⟨m, hm⟩ : 3 ^ v ∣ e := pow_padicValNat_dvd
  have hmodd : Odd m := (Nat.odd_mul.mp (hm ▸ he)).2
  set x := p ^ (3 ^ w) with hxdef
  have h3w : 3 ≤ 3 ^ w := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
  have hx8 : 8 ≤ x := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
      _ ≤ p ^ (3 ^ w) := Nat.pow_le_pow_right hp.pos h3w
  set y := x * (x - 1) + 1 with hydef
  have hy57 : 57 ≤ y := by
    have : 7 ≤ x - 1 := by omega
    have := Nat.mul_le_mul hx8 this
    omega
  have h9 : ¬ 3 * 3 ∣ y := by
    intro h
    have h0 : ((y : ℕ) : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff y 9).mpr (by simpa using h)
    rw [hydef] at h0
    push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at h0
    have key : ∀ a : ZMod 9, a * (a - 1) + 1 ≠ 0 := by decide
    exact key _ h0
  obtain ⟨z, hz1, hz3, hzy⟩ : ∃ z, 1 < z ∧ ¬ 3 ∣ z ∧ z ∣ y := by
    by_cases h3 : 3 ∣ y
    · obtain ⟨c, hc⟩ := h3
      refine ⟨c, by omega, ?_, ⟨3, by rw [hc]; ring⟩⟩
      intro hc3
      apply h9
      rw [hc]
      exact Nat.mul_dvd_mul_left 3 hc3
    · exact ⟨y, by omega, h3, dvd_rfl⟩
  set q := z.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqy : q ∣ y := (Nat.minFac_dvd z).trans hzy
  have hq3 : q ≠ 3 := by
    intro h
    apply hz3
    rw [← h]
    exact Nat.minFac_dvd z
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqy
    obtain ⟨r, hr⟩ := Nat.even_mul_pred_self x
    omega
  set g : ZMod q := (p : ZMod q) with hg
  have hX : ((x : ℕ) : ZMod q) = g ^ (3 ^ w) := by
    rw [hxdef]; push_cast; rfl
  have hy0 : g ^ (3 ^ w) * (g ^ (3 ^ w) - 1) + 1 = 0 := by
    have h0 : ((y : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff y q).mpr hqy
    rw [hydef] at h0
    push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at h0
    rw [hX] at h0
    exact h0
  have hg3v : g ^ (3 ^ v) = -1 := by
    rw [hw, pow_succ, pow_mul]
    linear_combination (g ^ (3 ^ w) + 1) * hy0
  have hge : g ^ e = -1 := by
    rw [hm, pow_mul, hg3v]
    exact hmodd.neg_one_pow
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    have := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  refine ⟨q, hq, ?_, ?_⟩
  · apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast
    rw [← hg, hge]
    ring
  · have hodvd : orderOf g ∣ 2 * 3 ^ v := by
      apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, hg3v]
      norm_num
    obtain ⟨k1, k2, hk1, hk2, hk⟩ := Nat.dvd_mul.mp hodvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hk1 with h1 | h1
    · exfalso
      apply hne
      rw [← hg3v]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [← hk, h1, one_mul]
      exact hk2
    · obtain ⟨i, hi, hi2⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hk2
      by_cases hiw : i ≤ w
      · exfalso
        have hsq : (g ^ (3 ^ w)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm]
          apply orderOf_dvd_iff_pow_eq_one.mp
          rw [← hk, h1, hi2]
          exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hiw)
        have h3 : ((3 : ℕ) : ZMod q) = 0 := by
          push_cast
          linear_combination (g ^ (3 ^ w) + 2) * hy0 - (g ^ (3 ^ w) + 1) * hsq
        have := (ZMod.natCast_eq_zero_iff 3 q).mp h3
        exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this)
      · have hiv : i = v := by omega
        rw [← hk, h1, hi2, hiv]
