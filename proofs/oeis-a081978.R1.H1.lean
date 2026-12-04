import OMAReductions.R_oeis_a081978_R1

open OMA.S_oeis_a081978

private lemma card_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_iff.mpr (by
    intro x hx y hy hxy
    have ha : x.1 ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hx.1)
    have hb : x.2 ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hx.2)
    have ha' : y.1 ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hy.1)
    have hb' : y.2 ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_coe.mp hy.2)
    have hcop1 : Nat.Coprime x.1 y.2 := (h.coprime_dvd_left ha).coprime_dvd_right hb'
    have hcop2 : Nat.Coprime y.1 x.2 := (h.coprime_dvd_left ha').coprime_dvd_right hb
    have hd1 : x.1 ∣ y.1 := hcop1.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩
    have hd2 : y.1 ∣ x.1 := hcop2.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩
    have h1 : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    have hx1pos : 0 < x.1 := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors (Finset.mem_coe.mp hx.1)))
    have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1pos (by dsimp at hxy; rwa [← h1] at hxy)
    exact Prod.ext h1 h2)

private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j hlo hhi
  interval_cases j
  · refine ⟨3, by norm_num, ?_⟩
    rw [show tri 3 = 2 ^ 1 * 3 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨7, by norm_num, ?_⟩
    rw [show tri 7 = 2 ^ 2 * 7 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨11, by norm_num, ?_⟩
    rw [show tri 11 = (2 ^ 1 * 3 ^ 1) * 11 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_mul_coprime (by decide),
      card_divisors_prime_pow (by norm_num), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨31, by norm_num, ?_⟩
    rw [show tri 31 = 2 ^ 4 * 31 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨23, by norm_num, ?_⟩
    rw [show tri 23 = (2 ^ 2 * 3 ^ 1) * 23 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_mul_coprime (by decide),
      card_divisors_prime_pow (by norm_num), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨127, by norm_num, ?_⟩
    rw [show tri 127 = 2 ^ 6 * 127 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨15, by norm_num, ?_⟩
    rw [show tri 15 = (2 ^ 3 * 3 ^ 1) * 5 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_mul_coprime (by decide),
      card_divisors_prime_pow (by norm_num), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨24, by norm_num, ?_⟩
    rw [show tri 24 = (2 ^ 2 * 3 ^ 1) * 5 ^ 2 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_mul_coprime (by decide),
      card_divisors_prime_pow (by norm_num), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
  · refine ⟨32, by norm_num, ?_⟩
    rw [show tri 32 = (2 ^ 4 * 3 ^ 1) * 11 ^ 1 by decide]
    rw [card_divisors_mul_coprime (by decide), card_divisors_mul_coprime (by decide),
      card_divisors_prime_pow (by norm_num), card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]
