import OMAReductions.R_oeis_a192993_R1_H2_R1

namespace OMA.Proof_oeis_a192993_R1_H2_R1_H1

private lemma no_sol :
    ∀ L : Fin 14, 1 ≤ L.1 → ∀ i : Fin (L.1 + 1), ∀ j : Fin 3, ∀ m : Fin (L.1 + 1),
    let d := 2 ^ i.1 * 3 ^ j.1 * 5 ^ m.1
    let e := 2 ^ (L.1 - i.1) * 3 ^ (2 - j.1) * 5 ^ (L.1 - m.1)
    let x := (e - d) / 2
    ¬(d < e ∧ (e - d) % 2 = 0 ∧ x % 10 ≠ 0 ∧ 10 ^ (L.1 - 1) ≤ x ^ 2 ∧ x ^ 2 < 10 ^ L.1 ∧
      (x ^ 2 + 69 * 10 ^ L.1) % 13 ∈ [0, 1, 3, 4, 9, 10, 12] ∧
      (x ^ 2 + 69 * 10 ^ L.1) % 29 ∈ [0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]) := by
  decide

private lemma dlen {n : ℕ} (h : 0 < n) :
    1 ≤ (Nat.digits 10 n).length ∧ 10 ^ ((Nat.digits 10 n).length - 1) ≤ n ∧ n < 10 ^ (Nat.digits 10 n).length := by
  rw [Nat.length_digits 10 n (by decide) h.ne']
  exact ⟨by omega, by simpa using Nat.pow_log_le_self 10 h.ne', Nat.lt_pow_succ_log_self (by decide) n⟩

private lemma pstep {a b x y L : ℕ} (hx : x < 10 ^ L) (hy1 : 10 ^ L ≤ y) (hy2 : y < 10 ^ (L + 1))
    (hN : a ^ 2 * 10 ^ L + x = b ^ 2 * 10 ^ (L + 1) + y) :
    10 * b ^ 2 + 1 ≤ a ^ 2 ∧ a ^ 2 ≤ 10 * b ^ 2 + 9 := by
  rw [show 10 ^ (L + 1) = 10 * 10 ^ L by ring] at hy2 hN
  have : 0 < 10 ^ L := by positivity
  constructor <;> (by_contra!; nlinarith)

private lemma puniq {a b c : ℕ} (hc : 0 < c)
    (hab1 : 10 * b ^ 2 + 1 ≤ a ^ 2) (hab2 : a ^ 2 ≤ 10 * b ^ 2 + 9)
    (hbc1 : 10 * c ^ 2 + 1 ≤ b ^ 2) (hbc2 : b ^ 2 ≤ 10 * c ^ 2 + 9) :
    a = 13 ∧ b = 4 ∧ c = 1 := by
  have : 10 * c + 1 ≤ a := by nlinarith
  have : c ≤ 4 := by nlinarith
  interval_cases c
  · have : b = 4 := by nlinarith
    subst this; exact ⟨by nlinarith, rfl, rfl⟩
  · have : b = 7 := by nlinarith
    subst this; rcases (by omega : a ≤ 22 ∨ 23 ≤ a) with h | h <;> nlinarith
  · rcases (by omega : b ≤ 9 ∨ 10 ≤ b) with h | h <;> nlinarith
  · have : b = 13 := by nlinarith
    subst this; rcases (by omega : a ≤ 41 ∨ 42 ≤ a) with h | h <;> nlinarith

end OMA.Proof_oeis_a192993_R1_H2_R1_H1

open OMA.Proof_oeis_a192993_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a192993_R1_H2_R1.H1 := by
  intro N x y z ⟨hx, a, ha, hNa⟩ ⟨hy, b, hb, hNb⟩ ⟨hz, c, hc, hNc⟩ hxy hyz hx10 hbound hLy hLz
  set L := (Nat.digits 10 (x ^ 2)).length
  obtain ⟨hL1, hx_lo, hx_hi⟩ := dlen (by positivity : 0 < x ^ 2)
  obtain ⟨_, hy_lo, hy_hi⟩ := dlen (by positivity : 0 < y ^ 2)
  obtain ⟨_, hz_lo, hz_hi⟩ := dlen (by positivity : 0 < z ^ 2)
  rw [hLy] at hy_lo hy_hi hNb
  rw [hLz] at hz_lo hz_hi hNc
  have hNab : a ^ 2 * 10 ^ L + x ^ 2 = b ^ 2 * 10 ^ (L + 1) + y ^ 2 := hNa.trans hNb.symm
  have hNbc : b ^ 2 * 10 ^ (L + 1) + y ^ 2 = c ^ 2 * 10 ^ (L + 2) + z ^ 2 := hNb.trans hNc.symm
  obtain ⟨hab1, hab2⟩ := pstep hx_hi (by simpa using hy_lo) hy_hi hNab
  obtain ⟨hbc1, hbc2⟩ := pstep hy_hi (by simpa using hz_lo) hz_hi hNbc
  obtain ⟨rfl, rfl, rfl⟩ := puniq hc hab1 hab2 hbc1 hbc2
  have hL13 : L ≤ 13 := by
    by_contra! hgt
    set k := (L - 2) / 2
    have h4k : 4096 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 6 ≤ k)
    have h4z : 4 * z ^ 2 < 400000 * 100 ^ k := by
      have : 10 ^ (L + 2) ≤ 10 ^ (2 * k + 5) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 4 * 10 ^ (2 * k + 5) = 400000 * 100 ^ k := by rw [pow_add, pow_mul]; norm_num; ring
      omega
    have h2z : 2 ^ (2 * k + 1) * 5 ^ (k + 1) ≤ 2 * z := by
      have hs := hbound k (by omega)
      split_ifs at hs with h5
      · exact hs
      · refine le_trans ?_ hs
        have : 2 ^ (2 * k + 1) ≤ 5 ^ (k + 1) := by
          rw [pow_succ, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) (by decide)
        rw [show 5 ^ (2 * k + 2) = 5 ^ (k + 1) * 5 ^ (k + 1) by rw [← pow_add]; congr 1; omega]
        exact Nat.mul_le_mul_right _ this
    have hsq := Nat.pow_le_pow_left h2z 2
    have hLHS : (2 ^ (2 * k + 1) * 5 ^ (k + 1)) ^ 2 = 100 * 4 ^ k * 100 ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul,
        show (2 * k + 1) * 2 = 2 + 4 * k by ring, show (k + 1) * 2 = 2 + 2 * k by ring,
        pow_add, pow_add, pow_mul, pow_mul]
      have : (4 : ℕ) ^ k * 100 ^ k = (2 ^ 4) ^ k * (5 ^ 2) ^ k := by
        rw [← mul_pow, ← mul_pow]; norm_num
      linarith
    have : 1 ≤ 100 ^ k := Nat.one_le_pow k 100 (by decide)
    nlinarith
  have hde : (y - x) * (y + x) = 2 ^ L * 3 ^ 2 * 5 ^ L := by
    have h1 : (y - x) * (y + x) + x ^ 2 = y ^ 2 := by zify [hxy.le]; ring
    have h2 : y ^ 2 = x ^ 2 + 9 * 10 ^ L := by rw [show 10 ^ (L + 1) = 10 * 10 ^ L by ring] at hNab; omega
    rw [show (y - x) * (y + x) = 9 * 10 ^ L by omega, show (10 : ℕ) = 2 * 5 by decide, mul_pow]; ring
  obtain ⟨d12, d3, hd12, hd3, h1⟩ := Nat.dvd_mul.mp (⟨y + x, hde.symm⟩ : y - x ∣ _)
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd12
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd2
  obtain ⟨m, hm, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd3
  have he : y + x = 2 ^ (L - i) * 3 ^ (2 - j) * 5 ^ (L - m) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i * 3 ^ j * 5 ^ m)
    rw [show 2 ^ i * 3 ^ j * 5 ^ m * (y + x) = 2 ^ L * 3 ^ 2 * 5 ^ L by rw [h1, hde],
      show 2 ^ L = 2 ^ i * 2 ^ (L - i) by rw [← pow_add, Nat.add_sub_of_le hi],
      show 3 ^ 2 = 3 ^ j * 3 ^ (2 - j) by rw [← pow_add, Nat.add_sub_of_le hj],
      show 5 ^ L = 5 ^ m * 5 ^ (L - m) by rw [← pow_add, Nat.add_sub_of_le hm]]
    ring
  have hzx : x ^ 2 + 69 * 10 ^ L = z ^ 2 := by
    have := hNa.trans hNc.symm
    rw [show 10 ^ (L + 2) = 100 * 10 ^ L by ring] at this
    omega
  refine no_sol ⟨L, by omega⟩ hL1 ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨m, Nat.lt_succ_of_le hm⟩ ?_
  dsimp only
  rw [h1, ← he, show (y + x - (y - x)) / 2 = x by omega, hzx]
  exact ⟨by omega, by omega, fun h => hx10 (Nat.dvd_of_mod_eq_zero h), hx_lo, hx_hi,
    by rw [Nat.pow_mod]; exact (by decide : ∀ r : Fin 13, r.1 ^ 2 % 13 ∈ [0, 1, 3, 4, 9, 10, 12]) ⟨z % 13, Nat.mod_lt z (by decide)⟩,
    by rw [Nat.pow_mod]; exact (by decide : ∀ r : Fin 29, r.1 ^ 2 % 29 ∈ [0, 1, 4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25, 28]) ⟨z % 29, Nat.mod_lt z (by decide)⟩⟩
