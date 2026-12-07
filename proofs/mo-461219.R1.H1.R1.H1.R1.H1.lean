import OMAReductions.R_mo_461219_R1_H1_R1_H1_R1

-- Step mo-461219.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-461219.R1.H1.R1.H1.R1
-- Credit: @aren209
-- H1 := ∀ p N k : ℕ, p.Prime → 8 * k + 4 ≤ p → N + 1 = 2 * k * p →     (p ∣ ∑ d ∈ N.divisors, d) → N ≠ 0 → N.Prime ∧ N + 1 = 2 * k * p

private lemma exists_prime_pow_dvd_sigma {p N : ℕ} (hp : p.Prime)
    (hN2 : 2 ≤ N) (hdvd : p ∣ ∑ d ∈ N.divisors, d) :
    ∃ q a : ℕ, q.Prime ∧ 1 ≤ a ∧ q ^ a ∣ N ∧ p ∣ ∑ d ∈ (q ^ a).divisors, d := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    let a := N.factorization q
    have hN0 : N ≠ 0 := by omega
    have ha : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hq hN0 (Nat.minFac_dvd N)
    have hqa_dvd : q ^ a ∣ N := Nat.ordProj_dvd N q
    let m := N / q ^ a
    have hN_eq : N = q ^ a * m := (Nat.mul_div_cancel' hqa_dvd).symm
    have hcop : (q ^ a).Coprime m :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hN0)).pow_left a
    have hmpos : 0 < m :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hqa_dvd) (pow_pos hq.pos a)
    have hsig : ∑ d ∈ N.divisors, d =
        (∑ d ∈ (q ^ a).divisors, d) * ∑ d ∈ m.divisors, d := by
      rw [hN_eq]
      have hmul := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      simpa [ArithmeticFunction.sigma_apply] using hmul
    rw [hsig] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨q, a, hq, ha, hqa_dvd, h1⟩
    · have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm1 : m = 1 := by omega
        rw [hm1] at h2
        simp at h2
        exact hp.ne_one h2
      have hmlt : m < N := by
        have hqa2 : 2 ≤ q ^ a := by
          calc 2 ≤ q := hq.two_le
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ a := Nat.pow_le_pow_right hq.pos ha
        calc m = 1 * m := (one_mul m).symm
          _ < 2 * m := Nat.mul_lt_mul_of_pos_right (by omega) hmpos
          _ ≤ q ^ a * m := Nat.mul_le_mul_right m hqa2
          _ = N := hN_eq.symm
      obtain ⟨q', a', hq', ha', hq'dvd, hq'sig⟩ := ih m hmlt hm2 h2
      exact ⟨q', a', hq', ha', dvd_trans hq'dvd (hN_eq ▸ dvd_mul_left m (q ^ a)), hq'sig⟩

theorem OMA.solution : OMA.R_mo_461219_R1_H1_R1_H1_R1.H1 := by
  intro p N k hp hle hNp hdvd hN0
  refine ⟨?_, hNp⟩
  have hkpos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero, zero_mul] at hNp
    omega
  have hp12 : 12 ≤ p := by omega
  have h4N : 4 * N + 4 * p + 4 ≤ p ^ 2 := by
    have h8k : 8 * k ≤ p - 4 := by omega
    have h8kp : 8 * k * p ≤ (p - 4) * p := Nat.mul_le_mul_right p h8k
    have hp4 : (p - 4) * p + 4 * p = p ^ 2 := by
      zify [show 4 ≤ p by omega]
      ring
    nlinarith
  have h4N_lt : 4 * N < p ^ 2 := by omega
  have hN2 : 2 ≤ N := by
    by_contra hN_lt
    have hN1 : N = 1 := by omega
    rw [hN1] at hdvd
    simp at hdvd
    exact hp.ne_one hdvd
  by_contra hN_not_prime
  obtain ⟨q, a, hq, ha, hqa_dvd, hq_sig⟩ := exists_prime_pow_dvd_sigma hp hN2 hdvd
  let m := N / q ^ a
  have hN_eq : N = q ^ a * m := (Nat.mul_div_cancel' hqa_dvd).symm
  have hmpos : 1 ≤ m :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hqa_dvd) (pow_pos hq.pos a)
  have hN_odd : ¬ 2 ∣ N := by
    have hkp : N + 1 = 2 * (k * p) := by rw [hNp]; ring
    intro ⟨r, hr⟩
    omega
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    subst hq2
    have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact hN_odd (dvd_trans h2dvd hqa_dvd)
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    omega
  have hq_ne_p : q ≠ p := by
    intro hqp
    have hpN : p ∣ N := dvd_trans (hqp ▸ dvd_pow_self q (by omega)) hqa_dvd
    have hpN1 : p ∣ N + 1 := ⟨2 * k, by rw [hNp]; ring⟩
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpN).mp hpN1
    exact hp.not_dvd_one hp1
  have hsum : ∑ d ∈ (q ^ a).divisors, d = ∑ i ∈ Finset.range (a + 1), q ^ i :=
    Nat.sum_divisors_prime_pow hq
  rw [hsum] at hq_sig
  by_cases ha1 : a = 1
  · subst ha1
    simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero] at hq_sig hN_eq
    have h2q1 : 2 ∣ 1 + q := by
      have hmod := hq.eq_two_or_odd.resolve_left hq_ne_two
      exact ⟨(1 + q) / 2, by omega⟩
    have hcop2p : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2p => by
        rcases (Nat.dvd_prime hp).mp h2p with h1 | h2 <;> omega)
    have h2p_dvd : 2 * p ∣ 1 + q := hcop2p.mul_dvd_of_dvd_of_dvd h2q1 hq_sig
    have h2p_le : 2 * p ≤ 1 + q := Nat.le_of_dvd (by omega) h2p_dvd
    have hq_ge : p + 1 ≤ q := by omega
    have hm_ne_one : m ≠ 1 := by
      intro hm1
      rw [hm1, mul_one] at hN_eq
      exact hN_not_prime (hN_eq ▸ hq)
    have hpm1 : p ∣ m - 1 := by
      have h1 : p ∣ (1 + q) * m := dvd_mul_of_dvd_left hq_sig m
      have h2 : p ∣ N + 1 := ⟨2 * k, by rw [hNp]; ring⟩
      have heq : (1 + q) * m = (N + 1) + (m - 1) := by
        rw [hN_eq]
        zify [hmpos]
        ring
      rw [heq] at h1
      exact (Nat.dvd_add_right h2).mp h1
    have hp_le_m1 : p ≤ m - 1 := Nat.le_of_dvd (by omega) hpm1
    have hm_ge : p + 1 ≤ m := by omega
    have hN_big : p ^ 2 < N := by
      rw [hN_eq]
      have hmul := Nat.mul_le_mul hq_ge hm_ge
      calc p ^ 2 < (p + 1) * (p + 1) := by nlinarith
        _ ≤ q * m := hmul
    omega
  · have ha2 : 2 ≤ a := by omega
    by_cases hpq : p ≤ q
    · have hp1q : p + 1 ≤ q := by omega
      have hq2_le : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right hq.pos ha2
      have hN_big : p ^ 2 < N := by
        rw [hN_eq]
        have hsq : (p + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp1q 2
        calc p ^ 2 < (p + 1) ^ 2 := by nlinarith
          _ ≤ q ^ 2 := hsq
          _ ≤ q ^ a := hq2_le
          _ ≤ q ^ a * m := Nat.le_mul_of_pos_right _ hmpos
      omega
    · have hqp : q < p := by omega
      let S := ∑ i ∈ Finset.range (a + 1), q ^ i
      have hS_pos : 1 ≤ S := by
        have hmem : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
        have h0 : q ^ 0 ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        simpa using h0
      have hpS : p ≤ S := Nat.le_of_dvd hS_pos hq_sig
      have hgeom : S * (q - 1) + 1 = q ^ (a + 1) := by
        have hg := geom_sum_mul_add (q - 1) (a + 1)
        have hqsub : q - 1 + 1 = q := by omega
        simpa [S, hqsub] using hg
      have hpmq : p ∣ m + q := by
        obtain ⟨c, hc⟩ := hq_sig
        have hc' : S = p * c := hc
        have hqa1 : q ^ (a + 1) = p * (c * (q - 1)) + 1 := by
          rw [← hgeom, hc']
          ring
        have hmul_q : p * (c * (q - 1) * m) + (m + q) = p * (2 * k * q) := by
          have h1 : q ^ (a + 1) * m + q = q * (N + 1) := by
            rw [hN_eq, pow_succ']
            ring
          rw [hqa1, hNp] at h1
          linarith
        exact (Nat.dvd_add_right ⟨c * (q - 1) * m, rfl⟩).mp ⟨2 * k * q, hmul_q⟩
      have hpmq_le : p ≤ m + q := Nat.le_of_dvd (by omega) hpmq
      by_cases ha2_eq : a = 2
      · subst ha2_eq
        have hS_eq : S = 1 + q + q ^ 2 := by
          dsimp [S]
          simp [Finset.sum_range_succ, pow_zero, pow_one]
        rw [hS_eq] at hpS
        by_cases h2q : p ≤ 2 * q
        · have hN_big : p ^ 2 ≤ 4 * N := by
            rw [hN_eq]
            have hsq : p ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left h2q 2
            calc p ^ 2 ≤ (2 * q) ^ 2 := hsq
              _ = 4 * q ^ 2 := by ring
              _ ≤ 4 * (q ^ 2 * m) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ hmpos)
          omega
        · have h2q_lt : 2 * q < p := by omega
          have h2m : p + 1 ≤ 2 * m := by omega
          have h2q2 : p - 1 ≤ 2 * q ^ 2 := by omega
          have hmul : (p - 1) * (p + 1) ≤ (2 * q ^ 2) * (2 * m) :=
            Nat.mul_le_mul h2q2 h2m
          have hdiff : (p - 1) * (p + 1) + 1 = p ^ 2 := by
            zify [show 1 ≤ p by omega]
            ring
          have h4N_ge : p ^ 2 ≤ 4 * N + 1 := by
            rw [hN_eq]
            linarith
          omega
      · have ha3 : 3 ≤ a := by omega
        have h2S : 2 * S < 3 * q ^ a := by
          have h2q : 2 * q ≤ 3 * (q - 1) := by omega
          have hpow : q ^ (a + 1) = q * q ^ a := pow_succ' q a
          have hlt1 : 2 * (S * (q - 1)) < 2 * (q * q ^ a) := by
            rw [← hpow, ← hgeom]
            omega
          have hle2 : 2 * (q * q ^ a) ≤ 3 * q ^ a * (q - 1) := by
            calc 2 * (q * q ^ a) = (2 * q) * q ^ a := by ring
              _ ≤ (3 * (q - 1)) * q ^ a := Nat.mul_le_mul_right _ h2q
              _ = 3 * q ^ a * (q - 1) := by ring
          have hlt3 : 2 * S * (q - 1) < 3 * q ^ a * (q - 1) := by linarith
          exact Nat.lt_of_mul_lt_mul_right hlt3
        have h2p_lt : 2 * p < 3 * q ^ a := by omega
        by_cases h8q : 8 * q ≤ 5 * p
        · have h3p_le : 3 * p ≤ 8 * m := by omega
          have h24N : 6 * p ^ 2 < 24 * N := by
            rw [hN_eq]
            calc 6 * p ^ 2 = (2 * p) * (3 * p) := by ring
              _ ≤ (2 * p) * (8 * m) := Nat.mul_le_mul_left _ h3p_le
              _ < (3 * q ^ a) * (8 * m) := Nat.mul_lt_mul_of_pos_right h2p_lt (by omega)
              _ = 24 * (q ^ a * m) := by ring
          omega
        · have h5p_lt : 5 * p < 8 * q := by omega
          have hq3_le : q ^ 3 ≤ q ^ a := Nat.pow_le_pow_right hq.pos ha3
          have hcube : (5 * p) ^ 3 < (8 * q) ^ 3 := Nat.pow_lt_pow_left h5p_lt (by omega)
          have hp2_pos : 0 < p ^ 2 := pow_pos (by omega) 2
          have h125 : 128 * p ^ 2 < 125 * p ^ 3 := by
            calc 128 * p ^ 2 < 1500 * p ^ 2 := Nat.mul_lt_mul_of_pos_right (by decide) hp2_pos
              _ = (125 * 12) * p ^ 2 := by ring
              _ ≤ (125 * p) * p ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 125 hp12)
              _ = 125 * p ^ 3 := by ring
          have h512_q : (8 * q) ^ 3 ≤ 512 * q ^ a := by
            calc (8 * q) ^ 3 = 512 * q ^ 3 := by ring
              _ ≤ 512 * q ^ a := Nat.mul_le_mul_left 512 hq3_le
          have h125_eq : (5 * p) ^ 3 = 125 * p ^ 3 := by ring
          have h512 : 128 * p ^ 2 < 512 * q ^ a := by linarith
          have h4qa : p ^ 2 < 4 * q ^ a := by omega
          have h4N_gt : p ^ 2 < 4 * N := by
            rw [hN_eq]
            exact lt_of_lt_of_le h4qa
              (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ hmpos))
          omega
