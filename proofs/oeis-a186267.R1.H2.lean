import OMAReductions.R_oeis_a186267_R1

-- Step oeis-a186267.R1.H2: hypothesis H2 of reduction oeis-a186267.R1
-- Credit: @pankajarm (maha1); three-phase test noted by @shingokmg and @XSY-28.

private lemma f_mod_zero {k : ℕ} (hk : k % 3 = 0) :
    OMA.S_oeis_a186267.f k = 5 := by
  unfold OMA.S_oeis_a186267.f
  have h : (k + 2) % 3 = 2 := by omega
  simp [h]

private lemma f_mod_one {k : ℕ} (hk : k % 3 = 1) :
    OMA.S_oeis_a186267.f k = -1 := by
  unfold OMA.S_oeis_a186267.f
  have h : (k + 2) % 3 = 0 := by omega
  simp [h]

private lemma f_mod_two {k : ℕ} (hk : k % 3 = 2) :
    OMA.S_oeis_a186267.f k = 1 := by
  unfold OMA.S_oeis_a186267.f
  have h : (k + 2) % 3 = 1 := by omega
  simp [h]

private lemma exists_mult_mod_three {t p r : ℕ} (hp3 : p % 3 ≠ 0) (hr : r < 3) (h3p : 3 * p ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ (t - c * p + 1) % 3 = r := by
  have hp12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp12 with hp1 | hp2
  · have h1 : (t - 1 * p + 1) % 3 = r ∨ (t - 2 * p + 1) % 3 = r ∨ (t - 3 * p + 1) % 3 = r := by
      omega
    rcases h1 with h | h | h
    · exact ⟨1, by omega, by omega, h⟩
    · exact ⟨2, by omega, by omega, h⟩
    · exact ⟨3, by omega, by omega, h⟩
  · have h1 : (t - 1 * p + 1) % 3 = r ∨ (t - 2 * p + 1) % 3 = r ∨ (t - 3 * p + 1) % 3 = r := by
      omega
    rcases h1 with h | h | h
    · exact ⟨1, by omega, by omega, h⟩
    · exact ⟨2, by omega, by omega, h⟩
    · exact ⟨3, by omega, by omega, h⟩

private lemma prime_of_phase_coprime {t m r : ℕ} (hm2 : 2 ≤ m) (hmt : t ≤ m) (hm6 : m ≤ t + 6)
    (hsqrt : 3 * Nat.sqrt (t + 6) < t) (hr : r < 3) (hm3 : m % 3 ≠ 0)
    (hcop : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * Nat.sqrt (t + 6) → (t - j + 1) % 3 = r → j.Coprime (m - j)) :
    m.Prime := by
  by_contra hnp
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hp_le : p ≤ Nat.sqrt (t + 6) := Nat.le_sqrt.mpr (by rw [← sq]; omega)
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h3m : 3 ∣ m := dvd_trans h3p hpm
    omega
  have h3p_le : 3 * p ≤ t := by omega
  obtain ⟨c, hc1, hc3, hmod⟩ := exists_mult_mod_three hp3 hr h3p_le
  have hj_pos : 1 ≤ c * p := by
    have := hp.two_le
    nlinarith
  have hj_le : c * p ≤ 3 * Nat.sqrt (t + 6) := by nlinarith
  have hcp := hcop (c * p) hj_pos hj_le hmod
  have hpdvd_j : p ∣ c * p := dvd_mul_left p c
  have hpdvd_sub : p ∣ m - c * p := Nat.dvd_sub hpm hpdvd_j
  have hpdvd_one : p ∣ 1 := by
    have := Nat.dvd_gcd hpdvd_j hpdvd_sub
    rwa [hcp.gcd_eq_one] at this
  exact hp.not_dvd_one hpdvd_one

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht7 hsqrt hcop
  have hsq3 : 3 ≤ Nat.sqrt (t + 6) := Nat.le_sqrt.mpr (by omega)
  have h3_le : 3 ≤ 3 * Nat.sqrt (t + 6) := by omega
  have ht_mod : t % 3 = 2 := by
    have h3 := hcop 3 (by decide) h3_le
    by_contra hne
    have hcases : t % 3 = 0 ∨ t % 3 = 1 := by omega
    rcases hcases with h0 | h1
    · have hk : (t - 3 + 1) % 3 = 1 := by omega
      rw [f_mod_one hk] at h3
      have hval : (((t - 3 + 1 : ℕ) : ℤ) + -1).natAbs = t - 3 := by omega
      rw [hval] at h3
      have hd : 3 ∣ Nat.gcd 3 (t - 3) := Nat.dvd_gcd dvd_rfl (by omega)
      rw [h3.gcd_eq_one] at hd
      omega
    · have hk : (t - 3 + 1) % 3 = 2 := by omega
      rw [f_mod_two hk] at h3
      have hval : (((t - 3 + 1 : ℕ) : ℤ) + 1).natAbs = t - 1 := by omega
      rw [hval] at h3
      have hd : 3 ∣ Nat.gcd 3 (t - 1) := Nat.dvd_gcd dvd_rfl (by omega)
      rw [h3.gcd_eq_one] at hd
      omega
  refine ⟨?_, ?_, ?_⟩
  · apply prime_of_phase_coprime (t := t) (m := t) (r := 1) (by omega) le_rfl (by omega)
      hsqrt (by decide) (by omega)
    intro j hj1 hjle hmod
    have h := hcop j hj1 hjle
    rw [f_mod_one hmod] at h
    have hval : (((t - j + 1 : ℕ) : ℤ) + -1).natAbs = t - j := by omega
    rwa [hval] at h
  · apply prime_of_phase_coprime (t := t) (m := t + 2) (r := 2) (by omega) (by omega) (by omega)
      hsqrt (by decide) (by omega)
    intro j hj1 hjle hmod
    have h := hcop j hj1 hjle
    rw [f_mod_two hmod] at h
    have hval : (((t - j + 1 : ℕ) : ℤ) + 1).natAbs = t + 2 - j := by omega
    rwa [hval] at h
  · apply prime_of_phase_coprime (t := t) (m := t + 6) (r := 0) (by omega) (by omega) le_rfl
      hsqrt (by decide) (by omega)
    intro j hj1 hjle hmod
    have h := hcop j hj1 hjle
    rw [f_mod_zero hmod] at h
    have hval : (((t - j + 1 : ℕ) : ℤ) + 5).natAbs = t + 6 - j := by omega
    rwa [hval] at h
