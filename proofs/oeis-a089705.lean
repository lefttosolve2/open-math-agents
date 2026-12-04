import OMAStatements.S_oeis_a089705

open OMA.S_oeis_a089705

private def power {R : Type} [Monoid R] (a : R) (n : ℕ) : ℕ → R
  | 0 => 1
  | fuel + 1 =>
    let b := power a (n / 2) fuel
    if n % 2 = 0 then b * b else b * b * a

private theorem power_eq {R : Type} [Monoid R] (a : R) (n fuel : ℕ)
    (h : n < 2^fuel) : power a n fuel = a^n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, power]
  | succ fuel ih =>
    rw [pow_succ] at h
    have hh : n / 2 < 2 ^ fuel := by omega
    rw [power, ih _ hh, ← pow_add]
    split <;> rename_i hpar
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_4986181921411 : Nat.Prime 4986181921411 := by
  apply lucas_primality 4986181921411 (10 : ZMod 4986181921411)
  · rw [← power_eq _ _ 64 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 4986181921410 at hd
    rw [show (4986181921410 : ℕ) = 2 * (3^2 * (5 * (31 * (59 * (191 * 158591))))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 191 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 158591 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_2020002020002024321 : Nat.Prime 2020002020002024321 := by
  apply lucas_primality 2020002020002024321 (19 : ZMod 2020002020002024321)
  · rw [← power_eq _ _ 64 (by decide)]
    decide +kernel
  · intro q hq hd
    change q ∣ 2020002020002024320 at hd
    rw [show (2020002020002024320 : ℕ) = 2^7 * (3 * (5 * (211 * 4986181921411))) by decide] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have he : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq (by norm_num) hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 211 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel
    · have he : q = 4986181921411 := (Nat.prime_dvd_prime_iff_eq hq prime_4986181921411).1 hd
      subst q
      rw [← power_eq _ _ 64 (by decide)]
      decide +kernel

private theorem witness : admissible 19 2020002020002024321 := by
  refine ⟨by decide, by decide, prime_2020002020002024321, by decide +kernel, ?_⟩
  intro k hk hk'
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089705.main) := by
  classical
  intro h
  have hex : ∃ m, admissible 19 m := ⟨2020002020002024321, witness⟩
  let m := Nat.find hex
  have hLeast : IsLeast {x | admissible 19 x} m :=
    ⟨Nat.find_spec hex, fun _ hx => Nat.find_min' hex hx⟩
  have hb : m ≤ 2020002020002024321 := hLeast.2 witness
  have hz := h 19 m (by decide) hLeast
  obtain ⟨hL, hU, hp, h1, hDigits⟩ := hLeast.1
  clear hLeast h
  have hd19 := hDigits 19 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 19), Finset.mem_insert, Finset.mem_singleton] at hd19
  have hd18 := hz 18 (by decide) (by decide) (by decide)
  have hd17 := hDigits 17 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 17), Finset.mem_insert, Finset.mem_singleton] at hd17
  have hd16 := hz 16 (by decide) (by decide) (by decide)
  have hd15 := hz 15 (by decide) (by decide) (by decide)
  have hd14 := hz 14 (by decide) (by decide) (by decide)
  have hd13 := hDigits 13 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 13), Finset.mem_insert, Finset.mem_singleton] at hd13
  have hd12 := hz 12 (by decide) (by decide) (by decide)
  have hd11 := hDigits 11 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 11), Finset.mem_insert, Finset.mem_singleton] at hd11
  have hd10 := hz 10 (by decide) (by decide) (by decide)
  have hd9 := hz 9 (by decide) (by decide) (by decide)
  have hd8 := hz 8 (by decide) (by decide) (by decide)
  have hd7 := hDigits 7 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 7), Finset.mem_insert, Finset.mem_singleton] at hd7
  have hd6 := hz 6 (by decide) (by decide) (by decide)
  have hd5 := hDigits 5 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 5), Finset.mem_insert, Finset.mem_singleton] at hd5
  have hd4 := hz 4 (by decide) (by decide) (by decide)
  have hd3 := hDigits 3 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 3), Finset.mem_insert, Finset.mem_singleton] at hd3
  have hd2 := hDigits 2 (by decide) (by decide)
  simp only [if_pos (by decide : Nat.Prime 2), Finset.mem_insert, Finset.mem_singleton] at hd2
  clear hDigits hz
  have hp19 : 2 ≤ m / 1000000000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd19
    rcases hd19 with h | h | h | h <;> omega
  clear hd19 hL
  have hp18 : 20 ≤ m / 100000000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd18
    omega
  clear hd18 hp19
  have hp17 : 202 ≤ m / 10000000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd17
    rcases hd17 with h | h | h | h <;> omega
  clear hd17 hp18
  have hp16 : 2020 ≤ m / 1000000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd16
    omega
  clear hd16 hp17
  have hp15 : 20200 ≤ m / 100000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd15
    omega
  clear hd15 hp16
  have hp14 : 202000 ≤ m / 10000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd14
    omega
  clear hd14 hp15
  have hp13 : 2020002 ≤ m / 1000000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd13
    rcases hd13 with h | h | h | h <;> omega
  clear hd13 hp14
  have hp12 : 20200020 ≤ m / 100000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd12
    omega
  clear hd12 hp13
  have hp11 : 202000202 ≤ m / 10000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd11
    rcases hd11 with h | h | h | h <;> omega
  clear hd11 hp12
  have hp10 : 2020002020 ≤ m / 1000000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd10
    omega
  clear hd10 hp11
  have hp9 : 20200020200 ≤ m / 100000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd9
    omega
  clear hd9 hp10
  have hp8 : 202000202000 ≤ m / 10000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd8
    omega
  clear hd8 hp9
  have hp7 : 2020002020002 ≤ m / 1000000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd7
    rcases hd7 with h | h | h | h <;> omega
  clear hd7 hp8
  have hp6 : 20200020200020 ≤ m / 100000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd6
    omega
  clear hd6 hp7
  have hp5 : 202000202000202 ≤ m / 10000 := by
    simp only [digit, Nat.reduceSub, Nat.reducePow] at hd5
    rcases hd5 with h | h | h | h <;> omega
  clear hd5 hp6
  simp only [digit, Nat.reduceSub, Nat.reducePow] at h1 hd2 hd3 hd4
  rcases hd3 with hd3 | hd3 | hd3 | hd3 <;>
    rcases hd2 with hd2 | hd2 | hd2 | hd2
  · have he : m = 2020002020002020221 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3930613) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020231 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020251 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 89) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020271 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020321 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020331 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 59584003) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020351 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020371 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020521 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 695888059) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020531 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020551 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020571 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020721 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 20228267) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020731 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 79) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020751 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 73) (by decide) (by decide) (by decide) hp
  · have he : m = 2020002020002020771 := by omega
    rw [he] at hp
    exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
