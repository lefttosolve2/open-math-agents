import OMAStatements.S_mse_245702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_245702.main := by
  intro n hn
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ n := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show n + 1 ≠ 1 by omega)
    refine ⟨p, hp, fun h => ?_⟩
    have := (Nat.dvd_add_right h).mp hpd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  classical
  let p := Nat.find hex
  have hp : p.Prime := (Nat.find_spec hex).1
  have hpn : ¬ p ∣ n := (Nat.find_spec hex).2
  have hmin : ∀ q, q < p → q.Prime → q ∣ n := by
    intro q hq hqp
    by_contra h
    exact Nat.find_min hex hq ⟨hqp, h⟩
  clear_value p
  refine ⟨p ^ 2, ?_, ?_, ?_, Nat.Prime.not_prime_pow (le_refl 2)⟩
  · have := hp.two_le; nlinarith
  · have h2 := hp.two_le
    have pdiv : ∀ q, q < p → q.Prime → q ∣ n := hmin
    by_cases p2 : p = 2
    · rw [p2]; omega
    by_cases p3 : p = 3
    · rw [p3]; omega
    have d2 : 2 ∣ n := pdiv 2 (by omega) Nat.prime_two
    have p4 : p ≠ 4 := by intro h; rw [h] at hp; norm_num at hp
    by_cases p5 : p = 5
    · rw [p5]; omega
    have d3 : 3 ∣ n := pdiv 3 (by omega) Nat.prime_three
    have p6 : p ≠ 6 := by intro h; rw [h] at hp; norm_num at hp
    have d5 : 5 ∣ n := pdiv 5 (by omega) (by norm_num)
    have d30 : 30 ∣ n := by omega
    by_cases p7 : p = 7
    · rw [p7]; omega
    have p8 : p ≠ 8 := by intro h; rw [h] at hp; norm_num at hp
    have p9 : p ≠ 9 := by intro h; rw [h] at hp; norm_num at hp
    have p10 : p ≠ 10 := by intro h; rw [h] at hp; norm_num at hp
    have d7 : 7 ∣ n := pdiv 7 (by omega) (by norm_num)
    have d210 : 210 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d30 d7
    by_cases p1113 : p ≤ 13
    · have := Nat.le_of_dvd (Nat.zero_lt_of_lt hn) d210
      calc p ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left p1113 2
        _ ≤ n := le_trans (by norm_num) this
    have p14 : p ≠ 14 := by intro h; rw [h] at hp; norm_num at hp
    have p15 : p ≠ 15 := by intro h; rw [h] at hp; norm_num at hp
    have p16 : p ≠ 16 := by intro h; rw [h] at hp; norm_num at hp
    have d11 : 11 ∣ n := pdiv 11 (by omega) (by norm_num)
    have d2310 : 2310 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d210 d11
    have n2310 : 2310 ≤ n := Nat.le_of_dvd (Nat.zero_lt_of_lt hn) d2310
    clear d2 d3 d5 d7 d11 d210 d2310 p4 p6 p8 p9 p10 p14 p15 p16
    by_cases p24 : p ≤ 24
    · calc p ^ 2 ≤ 24 ^ 2 := Nat.pow_le_pow_left p24 2
        _ ≤ n := le_trans (by norm_num) n2310
    -- p ≥ 25: two Bertrand primes below p
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
    obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 4) (by omega)
    have hqd : q ∣ n := pdiv q (by omega) hq
    have hrd : r ∣ n := pdiv r (by omega) hr
    have hr7 : 7 ≤ r := by omega
    have hrq : r < q := by omega
    have nd30 : ∀ s, s.Prime → 7 ≤ s → Nat.Coprime 30 s := by
      intro s hs h7
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hs]
      intro h
      have h' : s ∣ 2 * 15 := by simpa using h
      rcases (Nat.Prime.dvd_mul hs).mp h' with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have h'' : s ∣ 3 * 5 := by simpa using h
        rcases (Nat.Prime.dvd_mul hs).mp h'' with h | h
        · have := Nat.le_of_dvd (by norm_num) h; omega
        · have := Nat.le_of_dvd (by norm_num) h; omega
    have c1 : Nat.Coprime 30 q := nd30 q hq (by omega)
    have c2 : Nat.Coprime 30 r := nd30 r hr hr7
    have c3 : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (by omega)
    have h1 : 30 * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd c1 d30 hqd
    have c4 : Nat.Coprime (30 * q) r := Nat.Coprime.mul c2 c3
    have h2 : 30 * q * r ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd c4 h1 hrd
    have hle := Nat.le_of_dvd (Nat.zero_lt_of_lt hn) h2
    clear h1 h2 hqd hrd d30 c1 c2 c3 c4 nd30 pdiv hmin
    have e1 : p ≤ 2 * q := by omega
    have e2 : p ≤ 4 * r + 3 := by omega
    have e3 : p * p ≤ (2 * q) * (4 * r + 3) := Nat.mul_le_mul e1 e2
    have e4 : (2 * q) * (4 * r + 3) ≤ 30 * q * r := by nlinarith
    calc p ^ 2 = p * p := by ring
      _ ≤ n := by omega
  · have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
    exact (Nat.Coprime.pow_left 2 hc).symm
