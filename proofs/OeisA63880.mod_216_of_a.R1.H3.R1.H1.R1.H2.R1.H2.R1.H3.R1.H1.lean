import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! The three-prime powerful core. Write `ρ(x, e) = σ (x ^ e) / (x ^ e + 1)`. It increases with
`e` and stays below `x / (x - 1)`, and the equation says `ρ(p, 2a) * ρ(r, 2b) * ρ(q, n) = 10 / 7`.
Only sizes are used: `n ≥ 15`, and the exponents at `p` and `r` are even and at least two.

* The upper bounds force the smallest of the three primes to be `5`, and then the two others
  to be `7` and anything, or `11` and at most `23`, or `13` and at most `19`.
* For the prime `q` the exponent is at least `15`, so `ρ(q, n)` is within a factor
  `1 - 10 ^ (-10)` of `q / (q - 1)`; this makes every bound linear in the one prime that is
  still unknown, and `omega` finishes.
* The even exponents are split into the first few exact values and a tail, where the tail is
  squeezed between `ρ(x, k)` and `x / (x - 1)`. -/

namespace OMA
open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem t63880_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The ratio `ρ(p, a)` is at least `ρ(p, k)` when `k ≤ a`; here `T` stands for `σ (p ^ k)`. -/
private theorem t63880_lower {p : ℕ} (hp : p.Prime) {k a T : ℕ} (hk : k ≤ a)
    (hT : (p - 1) * T + 1 = p * p ^ k) : T * (p ^ a + 1) ≤ σ 1 (p ^ a) * (p ^ k + 1) := by
  have hS := t63880_geo hp a
  have htx : p ^ k ≤ p ^ a := Nat.pow_le_pow_right hp.pos hk
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at hS hT
  have hm : 0 < m := by
    have := hp.two_le
    omega
  generalize σ 1 ((m + 1) ^ a) = S at hS ⊢
  generalize (m + 1) ^ a = x at hS htx ⊢
  generalize (m + 1) ^ k = t at hT htx ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have e1 : m * (T * (x + 1)) + (x + 1) = (m + 1) * t * (x + 1) := by
    rw [← hT]
    ring
  have e2 : m * (S * (t + 1)) + (t + 1) = (m + 1) * x * (t + 1) := by
    rw [← hS]
    ring
  nlinarith [Nat.mul_le_mul_left m htx]

/-- The exact value of the ratio, as an upper bound. -/
private theorem t63880_exu {p : ℕ} (hp : p.Prime) (k : ℕ) {T : ℕ}
    (hT : (p - 1) * T + 1 = p * p ^ k) : (p ^ k + 1) * σ 1 (p ^ k) ≤ T * (p ^ k + 1) := by
  have h := t63880_geo hp k
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hST : σ 1 (p ^ k) = T :=
    Nat.eq_of_mul_eq_mul_left hp1 (Nat.add_right_cancel (h.trans hT.symm))
  exact le_of_eq (by rw [hST, Nat.mul_comm])

/-- The ratio `ρ(p, a)` is below `(c + 1) / c` as soon as `c + 1 ≤ p`. -/
private theorem t63880_upc {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : c + 1 ≤ p) :
    c * σ 1 (p ^ a) < (c + 1) * (p ^ a + 1) := by
  have h := t63880_geo hp a
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  have hcm : c ≤ m := by omega
  generalize σ 1 ((m + 1) ^ a) = S at h ⊢
  generalize (m + 1) ^ a = x at h ⊢
  refine Nat.lt_of_mul_lt_mul_left (a := m) ?_
  have e1 : m * (c * S) + c = c * ((m + 1) * x) := by
    rw [← h]
    ring
  nlinarith [Nat.mul_le_mul_right x hcm]

/-- The ratio `ρ(p, a)` is below `p / (p - 1)`. -/
private theorem t63880_upper {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) < p * (p ^ a + 1) := by
  have h := t63880_geo hp a
  have hpos := hp.pos
  rw [mul_add, mul_one]
  omega

/-- With an exponent at least `15` the ratio is within `10 ^ (-10)` of its limit. -/
private theorem t63880_big {q n : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (hn : 15 ≤ n) :
    9999999999 * q * (q ^ n + 1) ≤ σ 1 (q ^ n) * (10000000000 * (q - 1)) := by
  have h := t63880_geo hq n
  have hx : 20000000000 ≤ q ^ n :=
    calc 20000000000 ≤ 5 ^ 15 := by norm_num
      _ ≤ q ^ 15 := Nat.pow_le_pow_left h5 15
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  generalize σ 1 ((m + 1) ^ n) = S at h ⊢
  generalize (m + 1) ^ n = x at h hx ⊢
  nlinarith [Nat.mul_le_mul_left m hx]

/-- A lower bound for the ratio that is linear in the prime: `ρ(p, e) ≥ (p + 2) / (p + 1)`
once `e ≥ 2`. -/
private theorem t63880_low2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p + 2) * (p ^ e + 1) ≤ σ 1 (p ^ e) * (p + 1) := by
  have h := t63880_geo hp e
  have hx : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  generalize σ 1 ((m + 1) ^ e) = S at h ⊢
  generalize (m + 1) ^ e = x at h hx ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have e1 : m * (S * (m + 1 + 1)) + (m + 2) = (m + 1) * x * (m + 2) := by
    rw [← h]
    ring
  nlinarith [hx, Nat.zero_le (m * m)]

/-- Three lower bounds on the ratios multiply to at most `10 / 7`. -/
private theorem t63880_lo {A B C X Y Z T U V t u v : ℕ}
    (h : 7 * (A * B * C) = 10 * ((X + 1) * (Y + 1) * (Z + 1)))
    (h1 : T * (X + 1) ≤ A * t) (h2 : U * (Y + 1) ≤ B * u) (h3 : V * (Z + 1) ≤ C * v) :
    7 * (T * U * V) ≤ 10 * (t * u * v) := by
  have key : 7 * (T * U * V) * ((X + 1) * (Y + 1) * (Z + 1)) ≤
      10 * (t * u * v) * ((X + 1) * (Y + 1) * (Z + 1)) :=
    calc 7 * (T * U * V) * ((X + 1) * (Y + 1) * (Z + 1))
        = 7 * (T * (X + 1) * (U * (Y + 1)) * (V * (Z + 1))) := by ring
      _ ≤ 7 * (A * t * (B * u) * (C * v)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
      _ = 7 * (A * B * C) * (t * u * v) := by ring
      _ = 10 * (t * u * v) * ((X + 1) * (Y + 1) * (Z + 1)) := by
        rw [h]
        ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))

/-- Three upper bounds on the ratios, the last one strict, multiply to more than `10 / 7`. -/
private theorem t63880_up {A B C X Y Z m n k P Q R : ℕ}
    (h : 7 * (A * B * C) = 10 * ((X + 1) * (Y + 1) * (Z + 1)))
    (h1 : m * A ≤ P * (X + 1)) (h2 : n * B ≤ Q * (Y + 1)) (h3 : k * C < R * (Z + 1))
    (hP : 0 < P := by omega) (hQ : 0 < Q := by omega) :
    10 * (m * n * k) < 7 * (P * Q * R) := by
  have key : 10 * (m * n * k) * ((X + 1) * (Y + 1) * (Z + 1)) <
      7 * (P * Q * R) * ((X + 1) * (Y + 1) * (Z + 1)) :=
    calc 10 * (m * n * k) * ((X + 1) * (Y + 1) * (Z + 1))
        = m * n * k * (10 * ((X + 1) * (Y + 1) * (Z + 1))) := by ring
      _ = 7 * (m * A * (n * B) * (k * C)) := by
        rw [← h]
        ring
      _ < 7 * (P * (X + 1) * (Q * (Y + 1)) * (R * (Z + 1))) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul h1 h2) h3
            (Nat.mul_pos (Nat.mul_pos hP (Nat.succ_pos _)) (Nat.mul_pos hQ (Nat.succ_pos _))))
          (by norm_num)
      _ = 7 * (P * Q * R) * ((X + 1) * (Y + 1) * (Z + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right key

/-- Small composite numbers a prime avoids. -/
private theorem t63880_np {x : ℕ} (hx : x.Prime) :
    x ≠ 6 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 12 ∧ x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hx (by norm_num)

/-- The odd exponent sits at the prime `5`. -/
private theorem t63880_q5 {p r e f n : ℕ} (hp : p.Prime) (hr : r.Prime) (h7 : 7 ≤ p)
    (hpr : p < r) (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (p ^ e) * σ 1 (r ^ f) * σ 1 (5 ^ n)) =
      10 * ((p ^ e + 1) * (r ^ f + 1) * (5 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have U5 := t63880_upc p5 n (c := 4) (by norm_num)
  have L5 := t63880_big p5 (by norm_num) hn
  have hnp := t63880_np hp
  have hnr := t63880_np hr
  have hp16 : p ≤ 16 := by
    by_contra hc
    have h1 := t63880_up h (t63880_upc hp e (c := 16) (by omega)).le
      (t63880_upc hr f (c := 17) (by omega)).le U5
    omega
  rcases (show p = 7 ∨ p = 11 ∨ p = 13 by omega) with rfl | rfl | rfl
  · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
    · have h1 := t63880_up h (t63880_exu hp 2 (T := 57) (by norm_num)) (t63880_upper hr f).le U5
      have h2 := t63880_lo h (t63880_lower hp (le_refl 2) (T := 57) (by norm_num))
        (t63880_low2 hr hf) L5
      rcases (show r = 398 ∨ r = 399 by omega) with rfl | rfl <;>
        exact absurd hr (by norm_num)
    · have h2 := t63880_lo h (t63880_lower hp he4 (T := 2801) (by norm_num))
        (t63880_low2 hr hf) L5
      omega
  · have h1 := t63880_up h (t63880_upc hp e (c := 10) (by norm_num)).le
      (t63880_upper hr f).le U5
    have h2 := t63880_lo h (t63880_lower hp he (T := 133) (by norm_num)) (t63880_low2 hr hf) L5
    have hr23 : r = 23 := by
      obtain ⟨hlo, hhi⟩ : 20 ≤ r ∧ r ≤ 26 := by omega
      interval_cases r <;> first | rfl | exact absurd hr (by norm_num)
    subst hr23
    rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
    · have h3 := t63880_up h (t63880_exu hp 2 (T := 133) (by norm_num))
        (t63880_upc hr f (c := 22) (by norm_num)).le U5
      omega
    · have h3 := t63880_lo h (t63880_lower hp he4 (T := 16105) (by norm_num))
        (t63880_lower hr hf (T := 553) (by norm_num)) L5
      omega
  · have h1 := t63880_up h (t63880_upc hp e (c := 12) (by norm_num)).le
      (t63880_upper hr f).le U5
    rcases (show r = 17 ∨ r = 19 by omega) with rfl | rfl
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
        · have h3 := t63880_up h (t63880_exu hp 2 (T := 183) (by norm_num))
            (t63880_exu hr 2 (T := 307) (by norm_num)) U5
          omega
        · have h3 := t63880_lo h (t63880_lower hp (le_refl 2) (T := 183) (by norm_num))
            (t63880_lower hr hf4 (T := 88741) (by norm_num)) L5
          omega
      · have h3 := t63880_lo h (t63880_lower hp he4 (T := 30941) (by norm_num))
          (t63880_lower hr hf (T := 307) (by norm_num)) L5
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h3 := t63880_up h (t63880_exu hp 2 (T := 183) (by norm_num))
          (t63880_upc hr f (c := 18) (by norm_num)).le U5
        omega
      · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
        · have h3 := t63880_up h (t63880_upc hp e (c := 12) (by norm_num)).le
            (t63880_exu hr 2 (T := 381) (by norm_num)) U5
          omega
        · have h3 := t63880_lo h (t63880_lower hp he4 (T := 30941) (by norm_num))
            (t63880_lower hr hf4 (T := 137561) (by norm_num)) L5
          omega

/-- The even exponents sit at `5` and `7`. -/
private theorem t63880_r7 {q e f n : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (7 ^ f) * σ 1 (q ^ n)) =
      10 * ((5 ^ e + 1) * (7 ^ f + 1) * (q ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have Uq := t63880_upper hq n
  have Lq := t63880_big hq (by omega) hn
  rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
  · have B1 := t63880_exu p7 2 (T := 57) (by norm_num)
    have B2 := t63880_lower p7 (le_refl 2) (T := 57) (by norm_num)
    rcases (show e = 2 ∨ e = 4 ∨ e = 6 ∨ e = 8 ∨ 10 ≤ e by omega) with
      rfl | rfl | rfl | rfl | he10
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) B1 Uq
      have h2 := t63880_lo h (t63880_lower p5 (le_refl 2) (T := 31) (by norm_num)) B2 Lq
      omega
    · have h1 := t63880_up h (t63880_exu p5 4 (T := 781) (by norm_num)) B1 Uq
      have h2 := t63880_lo h (t63880_lower p5 (le_refl 4) (T := 781) (by norm_num)) B2 Lq
      omega
    · have h1 := t63880_up h (t63880_exu p5 6 (T := 19531) (by norm_num)) B1 Uq
      have h2 := t63880_lo h (t63880_lower p5 (le_refl 6) (T := 19531) (by norm_num)) B2 Lq
      omega
    · have h1 := t63880_up h (t63880_exu p5 8 (T := 488281) (by norm_num)) B1 Uq
      have h2 := t63880_lo h (t63880_lower p5 (le_refl 8) (T := 488281) (by norm_num)) B2 Lq
      omega
    · have h1 := t63880_up h (t63880_upc p5 e (c := 4) (by norm_num)).le B1 Uq
      have h2 := t63880_lo h (t63880_lower p5 he10 (T := 12207031) (by norm_num)) B2 Lq
      omega
  · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num))
        (t63880_upc p7 f (c := 6) (by norm_num)).le Uq
      have h2 := t63880_lo h (t63880_lower p5 (le_refl 2) (T := 31) (by norm_num))
        (t63880_lower p7 hf4 (T := 2801) (by norm_num)) Lq
      obtain rfl : q = 38 := by omega
      exact absurd hq (by norm_num)
    · have h2 := t63880_lo h (t63880_lower p5 he4 (T := 781) (by norm_num))
        (t63880_lower p7 hf4 (T := 2801) (by norm_num)) Lq
      omega

/-- The even exponents sit at `5` and `r`, the odd one at `7`. -/
private theorem t63880_q7 {r e f n : ℕ} (hr : r.Prime) (h11 : 11 ≤ r) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (r ^ f) * σ 1 (7 ^ n)) =
      10 * ((5 ^ e + 1) * (r ^ f + 1) * (7 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have U7 := t63880_upc p7 n (c := 6) (by norm_num)
  have L7 := t63880_big p7 (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) (t63880_upper hr f).le U7
    have A2 := t63880_lower p5 (le_refl 2) (T := 31) (by norm_num)
    have h2 := t63880_lo h A2 (t63880_low2 hr hf) L7
    rcases (show r = 37 ∨ r = 38 by omega) with rfl | rfl
    · have h3 := t63880_lo h A2 (t63880_lower hr hf (T := 1407) (by norm_num)) L7
      omega
    · exact absurd hr (by norm_num)
  · have h2 := t63880_lo h (t63880_lower p5 he4 (T := 781) (by norm_num)) (t63880_low2 hr hf) L7
    omega

/-- The even exponents sit at `5` and `11`. -/
private theorem t63880_r11 {q e f n : ℕ} (hq : q.Prime) (h13 : 13 ≤ q) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (11 ^ f) * σ 1 (q ^ n)) =
      10 * ((5 ^ e + 1) * (11 ^ f + 1) * (q ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have Uq := t63880_upper hq n
  have Lq := t63880_big hq (by omega) hn
  have B1 := (t63880_upc p11 f (c := 10) (by norm_num)).le
  rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by omega) with rfl | rfl | he6
  · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) B1 Uq
    omega
  · have A1 := t63880_exu p5 4 (T := 781) (by norm_num)
    have A2 := t63880_lower p5 (le_refl 4) (T := 781) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h A1 (t63880_exu p11 2 (T := 133) (by norm_num)) Uq
      have h2 := t63880_lo h A2 (t63880_lower p11 (le_refl 2) (T := 133) (by norm_num)) Lq
      omega
    · have h1 := t63880_up h A1 B1 Uq
      have h2 := t63880_lo h A2 (t63880_lower p11 hf4 (T := 16105) (by norm_num)) Lq
      omega
  · have A1 := (t63880_upc p5 e (c := 4) (by norm_num)).le
    have A2 := t63880_lower p5 he6 (T := 19531) (by norm_num)
    rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h A1 (t63880_exu p11 2 (T := 133) (by norm_num)) Uq
      have h2 := t63880_lo h A2 (t63880_lower p11 (le_refl 2) (T := 133) (by norm_num)) Lq
      omega
    · have h1 := t63880_up h A1 B1 Uq
      have h2 := t63880_lo h A2 (t63880_lower p11 hf4 (T := 16105) (by norm_num)) Lq
      omega

/-- The even exponents sit at `5` and `r`, the odd one at `11`. -/
private theorem t63880_q11 {r e f n : ℕ} (hr : r.Prime) (h13 : 13 ≤ r) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (r ^ f) * σ 1 (11 ^ n)) =
      10 * ((5 ^ e + 1) * (r ^ f + 1) * (11 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have U11 := t63880_upc p11 n (c := 10) (by norm_num)
  have L11 := t63880_big p11 (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) (t63880_upper hr f).le U11
    omega
  · have h1 := t63880_up h (t63880_upc p5 e (c := 4) (by norm_num)).le
      (t63880_upper hr f).le U11
    have h2 := t63880_lo h (t63880_lower p5 he4 (T := 781) (by norm_num)) (t63880_low2 hr hf) L11
    obtain ⟨hlo, hhi⟩ : 24 ≤ r ∧ r ≤ 26 := by omega
    interval_cases r <;> exact absurd hr (by norm_num)

/-- The even exponents sit at `5` and `13`. -/
private theorem t63880_r13 {q e f n : ℕ} (hq : q.Prime) (h14 : 14 ≤ q) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (13 ^ f) * σ 1 (q ^ n)) =
      10 * ((5 ^ e + 1) * (13 ^ f + 1) * (q ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have hnq := t63880_np hq
  have A1 := (t63880_upc p5 e (c := 4) (by norm_num)).le
  have B1 := (t63880_upc p13 f (c := 12) (by norm_num)).le
  have h0 := t63880_up h A1 B1 (t63880_upper hq n)
  have Lq := t63880_big hq (by omega) hn
  rcases (show q = 17 ∨ q = 19 by omega) with rfl | rfl
  · have Uq := t63880_upc hq n (c := 16) (by norm_num)
    rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by omega) with rfl | rfl | he6
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) B1 Uq
      omega
    · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
      · have h1 := t63880_up h (t63880_exu p5 4 (T := 781) (by norm_num))
          (t63880_exu p13 2 (T := 183) (by norm_num)) Uq
        omega
      · have h2 := t63880_lo h (t63880_lower p5 (le_refl 4) (T := 781) (by norm_num))
          (t63880_lower p13 hf4 (T := 30941) (by norm_num)) Lq
        omega
    · have h2 := t63880_lo h (t63880_lower p5 he6 (T := 19531) (by norm_num))
        (t63880_lower p13 hf (T := 183) (by norm_num)) Lq
      omega
  · have Uq := t63880_upc hq n (c := 18) (by norm_num)
    rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by omega) with rfl | rfl | he6
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) B1 Uq
      omega
    · have h1 := t63880_up h (t63880_exu p5 4 (T := 781) (by norm_num)) B1 Uq
      omega
    · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
      · have h1 := t63880_up h A1 (t63880_exu p13 2 (T := 183) (by norm_num)) Uq
        omega
      · have h2 := t63880_lo h (t63880_lower p5 he6 (T := 19531) (by norm_num))
          (t63880_lower p13 hf4 (T := 30941) (by norm_num)) Lq
        omega

/-- The even exponents sit at `5` and `r`, the odd one at `13`. -/
private theorem t63880_q13 {r e f n : ℕ} (hr : r.Prime) (h14 : 14 ≤ r) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (r ^ f) * σ 1 (13 ^ n)) =
      10 * ((5 ^ e + 1) * (r ^ f + 1) * (13 ^ n + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have hnr := t63880_np hr
  have U13 := t63880_upc p13 n (c := 12) (by norm_num)
  have L13 := t63880_big p13 (by norm_num) hn
  have A1 := (t63880_upc p5 e (c := 4) (by norm_num)).le
  have h0 := t63880_up h A1 (t63880_upper hr f).le U13
  rcases (show r = 17 ∨ r = 19 by omega) with rfl | rfl
  · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num))
        (t63880_upc hr f (c := 16) (by norm_num)).le U13
      omega
    · have h2 := t63880_lo h (t63880_lower p5 he4 (T := 781) (by norm_num))
        (t63880_lower hr hf (T := 307) (by norm_num)) L13
      omega
  · have B1 := (t63880_upc hr f (c := 18) (by norm_num)).le
    rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by omega) with rfl | rfl | he6
    · have h1 := t63880_up h (t63880_exu p5 2 (T := 31) (by norm_num)) B1 U13
      omega
    · have h1 := t63880_up h (t63880_exu p5 4 (T := 781) (by norm_num)) B1 U13
      omega
    · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
      · have h1 := t63880_up h A1 (t63880_exu hr 2 (T := 381) (by norm_num)) U13
        omega
      · have h2 := t63880_lo h (t63880_lower p5 he6 (T := 19531) (by norm_num))
          (t63880_lower hr hf4 (T := 137561) (by norm_num)) L13
        omega

/-- The three-prime core with the exponents written as `e`, `f` (even, at least two) and
`n ≥ 15`. -/
private theorem t63880_core {p r q e f n : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (h5p : 5 ≤ p) (hpr : p < r) (h5q : 5 ≤ q) (hqp : q ≠ p) (hqr : q ≠ r) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (p ^ e) * σ 1 (r ^ f) * σ 1 (q ^ n)) =
      10 * ((p ^ e + 1) * (r ^ f + 1) * (q ^ n + 1))) : False := by
  have hnp := t63880_np hp
  have hnr := t63880_np hr
  have hnq := t63880_np hq
  rcases (show q = 5 ∨ 7 ≤ q by omega) with rfl | h7q
  · exact t63880_q5 hp hr (by omega) hpr he he2 hf hf2 hn h
  · have hp5 : p = 5 := by
      by_contra hc
      rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
      · have h1 := t63880_up h (t63880_upc hp e (c := 10) (by omega)).le
          (t63880_upc hr f (c := 11) (by omega)).le (t63880_upc hq n (c := 6) (by norm_num))
        omega
      · have h1 := t63880_up h (t63880_upc hp e (c := 6) (by omega)).le
          (t63880_upc hr f (c := 10) (by omega)).le (t63880_upc hq n (c := 10) (by omega))
        omega
    subst hp5
    rcases (show r = 7 ∨ 11 ≤ r by omega) with rfl | h11r
    · exact t63880_r7 hq (by omega) he he2 hf hf2 hn h
    · rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
      · exact t63880_q7 hr h11r he he2 hf hn h
      · rcases (show r = 11 ∨ 13 ≤ r by omega) with rfl | h13r
        · exact t63880_r11 hq (by omega) he he2 hf hf2 hn h
        · rcases (show q = 11 ∨ 13 ≤ q by omega) with rfl | h13q
          · exact t63880_q11 hr h13r he he2 hf hn h
          · rcases (show r = 13 ∨ 17 ≤ r by omega) with rfl | h17r
            · exact t63880_r13 hq (by omega) he he2 hf hf2 hn h
            · rcases (show q = 13 ∨ 17 ≤ q by omega) with rfl | h17q
              · exact t63880_q13 hr (by omega) he he2 hf hf2 hn h
              · have h1 := t63880_up h (t63880_upc hp e (c := 4) (by norm_num)).le
                  (t63880_upc hr f (c := 16) (by omega)).le
                  (t63880_upc hq n (c := 16) (by omega))
                omega

private theorem t63880_three_prime_core :
    R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p r q a b n hp hr hq h5p hpr h5q hqp hqr ha hb hn h
  exact t63880_core hp hr hq h5p hpr h5q hqp hqr (e := 2 * a) (f := 2 * b) (by omega) (by omega)
    (by omega) (by omega) (by omega) h

end OMA

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.t63880_three_prime_core
