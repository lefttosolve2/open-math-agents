import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2.H3 := by
  intro n k q hn S hcard
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
  simp only [S, Finset.mem_filter] at ha hb
  have unique_one (p : ℕ) (hk : (1 + p).factorization 2 = k)
      (h : ((1 + p) / 2 ^ k).minFac = 1) : 2 ^ k = 1 + p := by
    have he := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    simp only [hk, Nat.minFac_eq_one_iff.mp h, mul_one] at he
    exact he
  have hq : q ≠ 1 := by
    intro h
    have A := unique_one a ha.1.2 (ha.2.trans h)
    have B := unique_one b hb.1.2 (hb.2.trans h)
    omega
  have hprime : q.Prime := by
    rw [← ha.2]
    apply Nat.minFac_prime
    intro h
    exact hq (by simp [← ha.2, h])
  have hodd : q ≠ 2 := by
    intro h
    apply Nat.not_dvd_ordCompl Nat.prime_two (show 1 + a ≠ 0 by omega)
    have hd := Nat.minFac_dvd ((1 + a) / 2 ^ k)
    simpa only [ha.1.2, ha.2, h] using hd
  let F := fun p : ℕ => 1 + p ^ n.factorization p
  have divides (p : ℕ) (hk : (1 + p).factorization 2 = k) (he : n.factorization p = 1)
      (hl : ((1 + p) / 2 ^ k).minFac = q) : q ∣ F p := by
    simp only [F, he, pow_one, ← hl]
    exact (Nat.minFac_dvd _).trans (by simpa only [← hk] using Nat.ordCompl_dvd (1 + p) 2)
  have hprod := R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change ∏ p ∈ n.primeFactors, F p = 2 * n at hprod
  have hbmem : b ∈ n.primeFactors.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb.1.1.1⟩
  have hsquare : q ^ 2 ∣ 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ F ha.1.1.1, pow_two]
    exact mul_dvd_mul (divides a ha.1.2 ha.1.1.2.2 ha.2)
      ((divides b hb.1.2 hb.1.1.2.2 hb.2).trans (Finset.dvd_prod_of_mem F hbmem))
  have hn0 := hn.2.ne'
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hprime.ne_zero)
    (mul_ne_zero (by decide : 2 ≠ 0) hn0)).mpr hsquare q
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn0, Nat.factorization_pow,
    hprime.factorization_self, Nat.prime_two.factorization, hodd, Ne.symm hodd] using hv
