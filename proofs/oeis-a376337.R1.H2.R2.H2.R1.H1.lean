import OMAReductions.R_oeis_a376337_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H2_R1.H1 := by
  intro p q hp _ hq hsq _ h11 heq
  have h11' : (q : ℤ) ∣ 11 := by simpa using h11
  have hq11 : q ∣ 11 := Int.ofNat_dvd.mp h11'
  have hq_eq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq11
  subst hq_eq
  have hdvd11 : 11 ∣ 2 * p ^ 2 + 1 := dvd_trans (dvd_pow_self 11 (by decide)) hsq
  have htot : Nat.totient 11 ∣ (2 * p ^ 2 + 1).totient := Nat.totient_dvd_of_dvd hdvd11
  have h10 : Nat.totient 11 = 10 := by decide
  rw [h10] at htot
  have h5 : 5 ∣ 2 * (2 * p ^ 2 + 1).totient := by
    obtain ⟨k, hk⟩ := htot
    exact ⟨4 * k, by omega⟩
  rw [← heq] at h5
  have hmod : (p ^ (2 - 1) * (p - 1) + 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  have hp1 : 1 ≤ p := hp.one_le
  have hpow : p ^ (2 - 1) = p := by simp
  rw [hpow] at hmod
  have hr : p % 5 < 5 := Nat.mod_lt p (by decide)
  have h5m : (p * (p - 1) + 2) % 5 = ((p % 5) * ((p - 1) % 5) + 2) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have hsub : (p - 1) % 5 = (p % 5 + 4) % 5 := by omega
  rw [h5m, hsub] at hmod
  generalize p % 5 = r at hr hmod
  interval_cases r <;> omega
