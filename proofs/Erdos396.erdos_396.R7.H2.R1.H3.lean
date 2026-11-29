import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1

-- Step Erdos396.erdos_396.R7.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R7.H2.R1
-- Credit: @josusanmartin
-- Among k + 1 consecutive integers with k + 1 < p at most one is divisible by p, so the sum of valuations has at most one nonzero term.

lemma oma_digit_sum_double (p n : ℕ) [Fact p.Prime] :
    (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum := by
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (2 * n)
  have h2 := sub_one_mul_padicValNat_factorial (p := p) n
  have hs1 := Nat.digit_sum_le p (2 * n)
  have hs2 := Nat.digit_sum_le p n
  have hd : Nat.factorial n * Nat.factorial n ∣ Nat.factorial (2 * n) := by
    have h := Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_left n n)
    simpa [two_mul] using h
  have hv : 2 * padicValNat p (Nat.factorial n) ≤ padicValNat p (Nat.factorial (2 * n)) := by
    have h3 := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero (2 * n))).mpr hd p
    rw [Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n), Finsupp.add_apply,
      Nat.factorization_def _ Fact.out, Nat.factorization_def _ Fact.out] at h3
    omega
  have hm := Nat.mul_le_mul_left (p - 1) hv
  have hm' : 2 * ((p - 1) * padicValNat p (Nat.factorial n)) ≤
      (p - 1) * padicValNat p (Nat.factorial (2 * n)) := by nlinarith [hm]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H3 := by
  intro k n p hp hkn hkp h
  haveI : Fact p.Prime := ⟨hp⟩
  have hdd := oma_digit_sum_double p n
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (n - i0) := by
      apply Finset.sum_eq_single i0
      · intro j hj hne
        have hjk : j < k + 1 := Finset.mem_range.mp hj
        apply padicValNat.eq_zero_of_not_dvd
        intro hdj
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hd : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hd0
          have hle := Nat.le_of_dvd (by omega) hd
          omega
        · have hd : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hd0 hdj
          have hle := Nat.le_of_dvd (by omega) hd
          omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum]
    exact h i0 hi0 hd0
  · have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      exact hex ⟨j, by omega, hdj⟩
    rw [hsum]
    omega
