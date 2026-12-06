import OMAReductions.R_oeis_a275598_R1

namespace OMA.K1_oeis_a275598_H3

theorem pmod {a m d : ℕ} (h : a ^ d % m = 1) (n : ℕ) : a ^ n % m = a ^ (n % d) % m := by
  have hm : 1 % m = 1 := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> omega
    · exact Nat.mod_eq_of_lt hm
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ d), h,
    one_pow, hm, one_mul, Nat.mod_mod]

theorem nine_pow_mod24 (m : ℕ) : 9 ^ (m + 1) % 24 = 9 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem two_pow_mod24 (b : ℕ) (hb : 1 ≤ b) :
    2 ^ b % 24 = 2 ∨ 2 ^ b % 24 = 4 ∨ 2 ^ b % 24 = 8 ∨ 2 ^ b % 24 = 16 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  induction c with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    rcases ih (by omega) with h | h | h | h <;> omega

theorem two_pow_mod16 (j : ℕ) (h : 2 ^ j % 16 = 8) : j = 3 := by
  rcases j with _ | _ | _ | _ | j
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · rfl
  · have e : 2 ^ (j + 1 + 1 + 1 + 1) = 16 * 2 ^ j := by ring
    rw [e] at h
    omega

theorem pow_split (n k : ℕ) (h : k ≤ n) : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
  rw [← pow_add, Nat.add_sub_cancel' h]

theorem core (a b m X : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hXodd : X % 2 = 1) (hX3 : 3 ≤ X)
    (heq : 2 ^ a * 9 ^ (m + 1) + 2 = 2 ^ b * X ^ 2) : 2 ^ a * 9 ^ (m + 1) = 576 := by
  have hQ8 : 9 ^ (m + 1) % 8 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hQ24 : 9 ^ (m + 1) % 24 = 9 := nine_pow_mod24 m
  have hQ9 : 9 ≤ 9 ^ (m + 1) := Nat.le_self_pow (by omega) 9
  have hQ5 : 9 ^ (m + 1) % 5 = 1 ∨ (9 ^ (m + 1) % 5 = 4 ∧ 9 ^ (m + 1) % 16 = 9) := by
    rw [pmod (show 9 ^ 2 % 5 = 1 by norm_num) (m + 1),
      pmod (show 9 ^ 2 % 16 = 1 by norm_num) (m + 1)]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> rw [h] <;> norm_num
  have hX8 : X ^ 2 % 8 = 1 := by
    have t : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
    rw [Nat.pow_mod]
    exact t ⟨X % 8, Nat.mod_lt _ (by norm_num)⟩ (by show X % 8 % 2 = 1; omega)
  have hX24 : X ^ 2 % 24 = 1 ∨ X ^ 2 % 24 = 9 := by
    have t : ∀ r : Fin 24, r.val % 2 = 1 → r.val ^ 2 % 24 = 1 ∨ r.val ^ 2 % 24 = 9 := by decide
    rw [Nat.pow_mod]
    exact t ⟨X % 24, Nat.mod_lt _ (by norm_num)⟩ (by show X % 24 % 2 = 1; omega)
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · -- a = 1: impossible modulo 24
    obtain rfl : a = 1 := by omega
    exfalso
    rw [pow_one] at heq
    have e := Nat.mul_mod (2 ^ b) (X ^ 2) 24
    rcases two_pow_mod24 b hb with h1 | h1 | h1 | h1 <;> rcases hX24 with h2 | h2 <;>
      rw [h1, h2] at e <;> omega
  -- a ≥ 2 forces b = 1
  have hb1 : b = 1 := by
    by_contra hbne
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have e1 : 2 ^ a * 9 ^ (m + 1) = 4 * (2 ^ (a - 2) * 9 ^ (m + 1)) := by
      rw [pow_split a 2 ha2]
      ring
    have e2 : 2 ^ (b' + 2) * X ^ 2 = 4 * (2 ^ b' * X ^ 2) := by ring
    rw [e1, e2] at heq
    omega
  subst hb1
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [pow_split a 1 (by omega), pow_one]
  have hX2 : X ^ 2 = 2 ^ (a - 1) * 9 ^ (m + 1) + 1 := by
    have e1 : 2 ^ a * 9 ^ (m + 1) = 2 * (2 ^ (a - 1) * 9 ^ (m + 1)) := by
      rw [h2a]
      ring
    rw [e1, pow_one] at heq
    omega
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · -- a = 2: impossible modulo 8
    obtain rfl : a = 2 := by omega
    exfalso
    norm_num at hX2
    omega
  -- a ≥ 3: factor X ^ 2 - 1
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  have hYeven : Y % 2 = 0 := by omega
  have hY2 : 2 ≤ Y := by omega
  have hprod : Y * (Y + 2) = 2 ^ (a - 1) * 9 ^ (m + 1) := by
    have h := hX2
    ring_nf at h ⊢
    omega
  have hQpos : 0 < 9 ^ (m + 1) := by positivity
  have hQdvd : 9 ^ (m + 1) ∣ Y * (Y + 2) := ⟨2 ^ (a - 1), by rw [hprod, mul_comm]⟩
  have h3 : 3 ∣ Y * (Y + 2) := by
    rw [hprod]
    exact Dvd.dvd.mul_left (by omega : 3 ∣ 9 ^ (m + 1)) _
  have hQcop : ∀ n : ℕ, ¬ 3 ∣ n → Nat.Coprime (9 ^ (m + 1)) n := by
    intro n hn
    have c3 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn
    have c9 : Nat.Coprime 9 n := by simpa using Nat.Coprime.pow_left 2 c3
    exact Nat.Coprime.pow_left (m + 1) c9
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h3Y | h3Y
  · -- 3 ∣ Y, so 9^(m+1) ∣ Y and Y + 2 is a power of two
    have hc : Nat.Coprime (9 ^ (m + 1)) (Y + 2) := hQcop (Y + 2) (by omega)
    obtain ⟨Z, hZ⟩ := Nat.Coprime.dvd_of_dvd_mul_right hc hQdvd
    have hZ2 : Z * (Y + 2) = 2 ^ (a - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hQpos
      rw [mul_comm (9 ^ (m + 1)) (2 ^ (a - 1)), ← hprod, hZ]
      ring
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hZ2)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hZ2)
    exfalso
    rw [hi] at hZ
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · norm_num at hZ
        omega
      · norm_num at hZ
        rcases Nat.lt_or_ge k 3 with hk3 | hk3
        · interval_cases k <;> norm_num at hk <;> omega
        · rw [pow_split k 3 hk3] at hk
          norm_num at hk
          omega
    · have hZ' : Y = 4 * (9 ^ (m + 1) * 2 ^ (i - 2)) := by
        rw [hZ, pow_split i 2 hi2]
        ring
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases k <;> norm_num at hk <;> omega
      · have hk' : Y + 2 = 4 * 2 ^ (k - 2) := by
          rw [hk, pow_split k 2 hk2]
          ring
        omega
  · -- 3 ∣ Y + 2, so 9^(m+1) ∣ Y + 2 and Y is a power of two
    have hc : Nat.Coprime (9 ^ (m + 1)) Y := hQcop Y (by omega)
    obtain ⟨Z, hZ⟩ := Nat.Coprime.dvd_of_dvd_mul_left hc hQdvd
    have hZ2 : Y * Z = 2 ^ (a - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hQpos
      rw [mul_comm (9 ^ (m + 1)) (2 ^ (a - 1)), ← hprod, hZ]
      ring
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hZ2)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ hZ2)
    rw [hk] at hZ
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · exfalso
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · norm_num at hi
        omega
      · norm_num at hi
        subst hi
        have : 9 ≤ 9 ^ (m + 1) * 2 ^ k :=
          le_trans hQ9 (Nat.le_mul_of_pos_right _ (by positivity))
        omega
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · exfalso
        norm_num at hZ
        omega
      · -- the main case: Y = 2^i, Y + 2 = 2 * 9^(m+1)
        norm_num at hZ
        have hY : Y = 2 * 2 ^ (i - 1) := by
          rw [hi, pow_split i 1 (by omega), pow_one]
        have hj : 2 ^ (i - 1) + 1 = 9 ^ (m + 1) := by omega
        rcases hQ5 with h5 | ⟨h5, h16⟩
        · exfalso
          have h5d : 5 ∣ 2 ^ (i - 1) := by omega
          have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5d
          omega
        · have hj3 : i - 1 = 3 := two_pow_mod16 (i - 1) (by omega)
          have hQ : 9 ^ (m + 1) = 9 := by
            rw [← hj, hj3] <;> norm_num
          have hYv : Y = 16 := by
            rw [hY, hj3] <;> norm_num
          have hZv : Z = 2 := by
            rw [hk] <;> norm_num
          have hP : 2 ^ (a - 1) = 32 := by
            rw [← hZ2, hYv, hZv] <;> norm_num
          rw [h2a, hP, hQ] <;> norm_num
    · exfalso
      have hZ' : Y + 2 = 4 * (9 ^ (m + 1) * 2 ^ (k - 2)) := by
        rw [hZ, pow_split k 2 hk2]
        ring
      have hi' : Y = 4 * 2 ^ (i - 2) := by
        rw [hi, pow_split i 2 hi2]
        ring
      omega

end OMA.K1_oeis_a275598_H3

theorem OMA.solution : OMA.R_oeis_a275598_R1.H3 := by
  intro q a b u hq hq3 hu hu2 ha hb heq
  obtain ⟨m, hm⟩ : ∃ m, q - 1 = 2 * (m + 1) := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact ⟨(q - 1) / 2 - 1, by omega⟩
  have h9 : 3 ^ (q - 1) = 9 ^ (m + 1) := by
    rw [hm, pow_mul]
    norm_num
  have huodd : u % 2 = 1 := by
    rcases hu.eq_two_or_odd with h | h
    · exact absurd h hu2
    · exact h
  have hu3 : 3 ≤ u := by
    have := hu.two_le
    omega
  have hXsq : u ^ (q - 1) = (u ^ (m + 1)) ^ 2 := by
    rw [hm, ← pow_mul, mul_comm]
  have hXodd : u ^ (m + 1) % 2 = 1 := by
    rw [Nat.pow_mod, huodd]
    simp
  have hX3 : 3 ≤ u ^ (m + 1) := le_trans hu3 (Nat.le_self_pow (by omega) u)
  rw [h9, hXsq] at heq
  rw [h9]
  exact OMA.K1_oeis_a275598_H3.core a b m (u ^ (m + 1)) ha hb hXodd hX3 heq
