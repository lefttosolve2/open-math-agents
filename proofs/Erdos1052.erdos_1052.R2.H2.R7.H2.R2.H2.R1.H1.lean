import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1

/-!
# Congruence sieve modulo 3 and 5 forcing t ≡ 1 (mod 4) (`Erdos1052.erdos_1052.R2.H2.R7.H2.R2.H2.R1.H1`)

Every prime factor of `(19^k * 181^h) * ∏ p ∈ T, p` is congruent to `1 (mod 3)`, so
`1 + 2 * 2^t * (2^t + 1) ≡ 1 (mod 3)`, ruling out `t ≡ 2 (mod 4)`. Meanwhile
`5 ∣ 1 + 2 * 2^t * (2^t - 1)` rules out `t ≡ 0, 3 (mod 4)`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1.H1 := by
  have hmod3_of_primes : ∀ m : ℕ, 0 < m →
      (∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1) → m % 3 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hq
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
      · rfl
      · let q := m.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqm : q ∣ m := Nat.minFac_dvd m
        have hq3 : q % 3 = 1 := hq q hqp hqm
        let r := m / q
        have hr_lt : r < m := Nat.div_lt_self (by omega) hqp.one_lt
        have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hqp.pos
        have hr3 : r % 3 = 1 := ih r hr_lt hr_pos (fun p hp hpr => hq p hp (dvd_trans hpr (Nat.div_dvd_of_dvd hqm)))
        have hmul : q * r = m := Nat.mul_div_cancel' hqm
        rw [← hmul, Nat.mul_mod, hq3, hr3]
  intro t k h T hT h5 hdvd
  let N := 19 ^ k * 181 ^ h * ∏ p ∈ T, p
  have hN_primes : ∀ q : ℕ, q.Prime → q ∣ N → q % 3 = 1 := by
    intro q hq hqN
    rcases hq.dvd_mul.mp hqN with hq1 | hqT
    · rcases hq.dvd_mul.mp hq1 with hq19 | hq181
      · have hq_eq : q = 19 :=
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq19)
        omega
      · have hq_eq : q = 181 :=
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq181)
        omega
    · obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqT
      have hp := (hT p hpT).1
      have hp3 := (hT p hpT).2
      have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      omega
  have hd_pos : 0 < 1 + 2 * 2 ^ t * (2 ^ t + 1) := by positivity
  have hd3 : (1 + 2 * 2 ^ t * (2 ^ t + 1)) % 3 = 1 :=
    hmod3_of_primes _ hd_pos (fun q hq hqd => hN_primes q hq (dvd_trans hqd hdvd))
  have ht : (2 : ℕ) ^ t = 16 ^ (t / 4) * 2 ^ (t % 4) := by
    have h4 : 4 * (t / 4) + t % 4 = t := Nat.div_add_mod t 4
    conv_lhs => rw [← h4, pow_add, pow_mul]
    rfl
  have h16_5 : 16 ^ (t / 4) % 5 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h16_3 : 16 ^ (t / 4) % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2t5 : (2 : ℕ) ^ t % 5 = 2 ^ (t % 4) % 5 := by
    rw [ht, Nat.mul_mod, h16_5, one_mul, Nat.mod_mod]
  have h2t3 : (2 : ℕ) ^ t % 3 = 2 ^ (t % 4) % 3 := by
    rw [ht, Nat.mul_mod, h16_3, one_mul, Nat.mod_mod]
  have h5_mod : (1 + 2 * 2 ^ t * (2 ^ t - 1)) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  have h2t_pos : 1 ≤ (2 : ℕ) ^ t := Nat.one_le_two_pow
  have hmod_lt : t % 4 < 4 := Nat.mod_lt t (by decide)
  interval_cases hrem : t % 4
  · norm_num at h2t5
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (show (2 ^ t - 1) % 5 = 0 by omega)
    have hsub : 2 ^ t - 1 = 5 * m := by
      have := Nat.div_add_mod (2 ^ t) 5
      omega
    rw [hsub] at h5_mod
    have hdiv5 : 5 ∣ 1 + 2 * 2 ^ t * (5 * m) := Nat.dvd_of_mod_eq_zero h5_mod
    have h51 : 5 ∣ 1 := (Nat.dvd_add_left (by refine ⟨2 * 2 ^ t * m, by ring⟩)).mp hdiv5
    omega
  · rfl
  · norm_num at h2t3
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ^ t = 3 * q + 1 :=
      ⟨2 ^ t / 3, by have := Nat.div_add_mod (2 ^ t) 3; omega⟩
    have hid : 1 + 2 * 2 ^ t * (2 ^ t + 1) =
        3 * (6 * q ^ 2 + 6 * q + 1) + 2 := by
      rw [hq]
      ring
    rw [hid] at hd3
    omega
  · norm_num at h2t5
    obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ^ t = 5 * q + 3 :=
      ⟨2 ^ t / 5, by have := Nat.div_add_mod (2 ^ t) 5; omega⟩
    have hsub : 2 ^ t - 1 = 5 * q + 2 := by omega
    have hid : 1 + 2 * 2 ^ t * (2 ^ t - 1) =
        5 * (10 * q ^ 2 + 10 * q + 2) + 3 := by
      rw [hsub, hq]
      ring
    rw [hid] at h5_mod
    omega
