import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The three-prime powerful core `p ^ (2 * a) * q ^ n * r ^ m`. Write
`ρ(x, e) = σ (x ^ e) / (x ^ e + 1)`. It increases with `e` and stays below `x / (x - 1)`, and the
equation says `ρ(p, 2a) * ρ(q, n) * ρ(r, m) = 10 / 7`. Only sizes are used: the exponent at `p`
is even and at least two, `n ≥ 7`, and `m` is `5` or at least `9`.

* Three primes that are all at least `7` give a product below `10 / 7`, so one prime is `5`.
* With the exponent at least `5` (or `7`) the ratio of a prime `x ≥ 11` is within a tiny factor
  of `x / (x - 1)`; this makes every bound linear in the one prime that is still unknown, and
  `omega` finishes: the window for that prime is empty or holds only composite numbers.
* The even exponent is split into the first exact values and a tail, where the tail is squeezed
  between `ρ(x, k)` and `x / (x - 1)`. -/

namespace OMA
open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem c63880_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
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
private theorem c63880_lower {p : ℕ} (hp : p.Prime) {k a T : ℕ} (hk : k ≤ a)
    (hT : (p - 1) * T + 1 = p * p ^ k) : T * (p ^ a + 1) ≤ σ 1 (p ^ a) * (p ^ k + 1) := by
  have hS := c63880_geo hp a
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
private theorem c63880_exu {p : ℕ} (hp : p.Prime) (k : ℕ) {T : ℕ}
    (hT : (p - 1) * T + 1 = p * p ^ k) : (p ^ k + 1) * σ 1 (p ^ k) ≤ T * (p ^ k + 1) := by
  have h := c63880_geo hp k
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hST : σ 1 (p ^ k) = T :=
    Nat.eq_of_mul_eq_mul_left hp1 (Nat.add_right_cancel (h.trans hT.symm))
  exact le_of_eq (by rw [hST, Nat.mul_comm])

/-- The ratio `ρ(p, a)` is below `(c + 1) / c` as soon as `c + 1 ≤ p`. -/
private theorem c63880_upc {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : c + 1 ≤ p) :
    c * σ 1 (p ^ a) < (c + 1) * (p ^ a + 1) := by
  have h := c63880_geo hp a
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
private theorem c63880_upper {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) < p * (p ^ a + 1) := by
  have h := c63880_geo hp a
  have hpos := hp.pos
  rw [mul_add, mul_one]
  omega

/-- With a large prime power the ratio is within a factor `K / (K + 1)` of its limit. -/
private theorem c63880_big {q n B k K : ℕ} (hq : q.Prime) (hB : B ≤ q) (hk : k ≤ n)
    (hK : 2 * (K + 1) ≤ B ^ k) :
    K * q * (q ^ n + 1) ≤ σ 1 (q ^ n) * ((K + 1) * (q - 1)) := by
  have h := c63880_geo hq n
  have hx : 2 * (K + 1) ≤ q ^ n :=
    calc 2 * (K + 1) ≤ B ^ k := hK
      _ ≤ q ^ k := Nat.pow_le_pow_left hB k
      _ ≤ q ^ n := Nat.pow_le_pow_right hq.pos hk
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, (Nat.sub_add_cancel hq.pos).symm⟩
  rw [Nat.add_sub_cancel] at h ⊢
  generalize σ 1 ((m + 1) ^ n) = S at h ⊢
  generalize (m + 1) ^ n = x at h hx ⊢
  have e : S * ((K + 1) * m) + (K + 1) = (K + 1) * ((m + 1) * x) := by
    rw [← h]
    ring
  have k1 : (m + 1) * (2 * (K + 1)) ≤ (m + 1) * x := Nat.mul_le_mul_left _ hx
  nlinarith [k1, Nat.zero_le (K * m)]

/-- A lower bound for the ratio that is linear in the prime: `ρ(p, e) ≥ (p + 2) / (p + 1)`
once `e ≥ 2`. -/
private theorem c63880_low2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p + 2) * (p ^ e + 1) ≤ σ 1 (p ^ e) * (p + 1) := by
  have h := c63880_geo hp e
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
private theorem c63880_lo {A B C X Y Z T U V t u v : ℕ}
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
private theorem c63880_up {A B C X Y Z m n k P Q R : ℕ}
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
private theorem c63880_np {x : ℕ} (hx : x.Prime) :
    x ≠ 6 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 12 ∧ x ≠ 14 ∧ x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hx (by norm_num)

/-- The same as `c63880_up` with the strict bound in the middle slot. -/
private theorem c63880_up2 {A B C X Y Z m n k P Q R : ℕ}
    (h : 7 * (A * B * C) = 10 * ((X + 1) * (Y + 1) * (Z + 1)))
    (h1 : m * A ≤ P * (X + 1)) (h2 : n * B < Q * (Y + 1)) (h3 : k * C ≤ R * (Z + 1))
    (hP : 0 < P := by omega) (hR : 0 < R := by omega) :
    10 * (m * k * n) < 7 * (P * R * Q) :=
  c63880_up (by linear_combination h) h1 h3 h2 hP hR

/-- The primes from `7` up to `28`. -/
private theorem c63880_sp {x : ℕ} (hx : x.Prime) (h7 : 7 ≤ x) :
    x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 19 ∨ x = 23 ∨ 29 ≤ x := by
  by_cases h : 29 ≤ x
  · omega
  · have hx28 : x ≤ 28 := by omega
    interval_cases x <;> first | omega | exact absurd hx (by norm_num)

/-- The even exponent sits at the prime `5`. -/
private theorem c63880_p5 {q r e n m : ℕ} (hq : q.Prime) (hr : r.Prime) (h7q : 7 ≤ q)
    (h7r : 7 ≤ r) (hqr : q ≠ r) (he : 2 ≤ e) (he2 : e % 2 = 0) (hn : 7 ≤ n) (hm : 5 ≤ m)
    (h : 7 * (σ 1 (5 ^ e) * σ 1 (q ^ n) * σ 1 (r ^ m)) =
      10 * ((5 ^ e + 1) * (q ^ n + 1) * (r ^ m + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have hnq := c63880_np hq
  have hnr := c63880_np hr
  rcases (show e = 2 ∨ e = 4 ∨ 6 ≤ e by omega) with rfl | rfl | he6
  · have A1 := c63880_exu p5 2 (T := 31) (by norm_num)
    have A2 := c63880_lower p5 (le_refl 2) (T := 31) (by norm_num)
    rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
    · have h1 := c63880_up h A1 (c63880_upc p7 n (c := 6) (by norm_num)).le
        (c63880_upper hr m)
      have h2 := c63880_lo h A2 (c63880_lower p7 hn (T := 960800) (by norm_num))
        (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
      omega
    · rcases (show r = 7 ∨ 11 ≤ r by omega) with rfl | h11r
      · have h1 := c63880_up h A1 (c63880_upper hq n).le
          (c63880_upc p7 m (c := 6) (by norm_num))
        have h2 := c63880_lo h A2
          (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
          (c63880_lower p7 hm (T := 19608) (by norm_num))
        obtain rfl : q = 38 := by omega
        exact absurd hq (by norm_num)
      · rcases (show q = 11 ∨ 13 ≤ q by omega) with rfl | h13q
        · have h1 := c63880_up h A1 (c63880_upc hq n (c := 10) (by norm_num)).le
            (c63880_upc hr m (c := 12) (by omega))
          omega
        · have h1 := c63880_up h A1 (c63880_upc hq n (c := 12) (by omega)).le
            (c63880_upc hr m (c := 10) (by omega))
          omega
  · have A1 := c63880_exu p5 4 (T := 781) (by norm_num)
    have A2 := c63880_lower p5 (le_refl 4) (T := 781) (by norm_num)
    rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
    · have h1 := c63880_up h A1 (c63880_upc p7 n (c := 6) (by norm_num)).le
        (c63880_upper hr m)
      have h2 := c63880_lo h A2 (c63880_lower p7 hn (T := 960800) (by norm_num))
        (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
      omega
    · rcases (show r = 7 ∨ 11 ≤ r by omega) with rfl | h11r
      · have h1 := c63880_up h A1 (c63880_upper hq n).le
          (c63880_upc p7 m (c := 6) (by norm_num))
        have h2 := c63880_lo h A2
          (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
          (c63880_lower p7 hm (T := 19608) (by norm_num))
        omega
      · rcases (show q = 11 ∨ 13 ≤ q by omega) with rfl | h13q
        · have h1 := c63880_up h A1 (c63880_upc p11 n (c := 10) (by norm_num)).le
            (c63880_upper hr m)
          have h2 := c63880_lo h A2 (c63880_lower p11 hn (T := 21435888) (by norm_num))
            (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
          omega
        · rcases (show r = 11 ∨ 13 ≤ r by omega) with rfl | h13r
          · have h1 := c63880_up h A1 (c63880_upper hq n).le
              (c63880_upc p11 m (c := 10) (by norm_num))
            have h2 := c63880_lo h A2
              (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
              (c63880_lower p11 hm (T := 177156) (by norm_num))
            omega
          · rcases (show q = 13 ∨ 17 ≤ q by omega) with rfl | h17q
            · have h1 := c63880_up h A1 (c63880_upc p13 n (c := 12) (by norm_num)).le
                (c63880_upper hr m)
              have h2 := c63880_lo h A2 (c63880_lower p13 hn (T := 67977560) (by norm_num))
                (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
              omega
            · rcases (show r = 13 ∨ 17 ≤ r by omega) with rfl | h17r
              · have h1 := c63880_up h A1 (c63880_upper hq n).le
                  (c63880_upc p13 m (c := 12) (by norm_num))
                have h2 := c63880_lo h A2
                  (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
                  (c63880_lower p13 hm (T := 402234) (by norm_num))
                omega
              · have h1 := c63880_up h A1 (c63880_upc hq n (c := 16) (by omega)).le
                  (c63880_upc hr m (c := 16) (by omega))
                omega
  · have A1 := (c63880_upc p5 e (c := 4) (by norm_num)).le
    have A2 := c63880_lower p5 he6 (T := 19531) (by norm_num)
    rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
    · have h1 := c63880_up h A1 (c63880_upc p7 n (c := 6) (by norm_num)).le
        (c63880_upper hr m)
      have h2 := c63880_lo h A2 (c63880_lower p7 hn (T := 960800) (by norm_num))
        (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
      omega
    · rcases (show r = 7 ∨ 11 ≤ r by omega) with rfl | h11r
      · have h1 := c63880_up h A1 (c63880_upper hq n).le
          (c63880_upc p7 m (c := 6) (by norm_num))
        have h2 := c63880_lo h A2
          (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
          (c63880_lower p7 hm (T := 19608) (by norm_num))
        omega
      · rcases (show q = 11 ∨ 13 ≤ q by omega) with rfl | h13q
        · have h1 := c63880_up h A1 (c63880_upc p11 n (c := 10) (by norm_num)).le
            (c63880_upper hr m)
          have h2 := c63880_lo h A2 (c63880_lower p11 hn (T := 21435888) (by norm_num))
            (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
          omega
        · rcases (show r = 11 ∨ 13 ≤ r by omega) with rfl | h13r
          · have h1 := c63880_up h A1 (c63880_upper hq n).le
              (c63880_upc p11 m (c := 10) (by norm_num))
            have h2 := c63880_lo h A2
              (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
              (c63880_lower p11 hm (T := 177156) (by norm_num))
            omega
          · rcases (show q = 13 ∨ 17 ≤ q by omega) with rfl | h17q
            · have h1 := c63880_up h A1 (c63880_upc p13 n (c := 12) (by norm_num)).le
                (c63880_upper hr m)
              have h2 := c63880_lo h A2 (c63880_lower p13 hn (T := 67977560) (by norm_num))
                (c63880_big hr (B := 11) (k := 5) (K := 80000) (by omega) hm (by norm_num))
              omega
            · rcases (show r = 13 ∨ 17 ≤ r by omega) with rfl | h17r
              · have h1 := c63880_up h A1 (c63880_upper hq n).le
                  (c63880_upc p13 m (c := 12) (by norm_num))
                have h2 := c63880_lo h A2
                  (c63880_big hq (B := 11) (k := 7) (K := 9000000) (by omega) hn (by norm_num))
                  (c63880_lower p13 hm (T := 402234) (by norm_num))
                omega
              · have h1 := c63880_up h A1 (c63880_upc hq n (c := 16) (by omega)).le
                  (c63880_upc hr m (c := 16) (by omega))
                omega

/-- The exponent `n` sits at the prime `5`. -/
private theorem c63880_q5 {p r e n m : ℕ} (hp : p.Prime) (hr : r.Prime) (h7p : 7 ≤ p)
    (h7r : 7 ≤ r) (hpr : p ≠ r) (he : 2 ≤ e) (he2 : e % 2 = 0) (hn : 7 ≤ n) (hm : 5 ≤ m)
    (h : 7 * (σ 1 (p ^ e) * σ 1 (5 ^ n) * σ 1 (r ^ m)) =
      10 * ((p ^ e + 1) * (5 ^ n + 1) * (r ^ m + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have B1 := (c63880_upc p5 n (c := 4) (by norm_num)).le
  have B2 := c63880_lower p5 hn (T := 97656) (by norm_num)
  have hnr := c63880_np hr
  rcases (show r = 7 ∨ 11 ≤ r by omega) with rfl | h11r
  · have h2 := c63880_lo h (c63880_low2 hp he) B2
      (c63880_lower p7 hm (T := 19608) (by norm_num))
    omega
  · have Ur := c63880_upper hr m
    have Lr := c63880_big hr (B := 11) (k := 5) (K := 80000) h11r hm (by norm_num)
    rcases c63880_sp hp h7p with rfl | rfl | rfl | rfl | rfl | rfl | h29
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have A2 := c63880_lower hp (le_refl 2) (T := 57) (by norm_num)
        have h1 := c63880_up h (c63880_exu hp 2 (T := 57) (by norm_num)) B1 Ur
        have h2 := c63880_lo h A2 B2 Lr
        have h3 := c63880_lo h A2 B2
          (c63880_big hr (B := 100) (k := 5) (K := 4000000000) (by omega) hm (by norm_num))
        rcases (show r = 398 ∨ r = 399 by omega) with rfl | rfl <;>
          exact absurd hr (by norm_num)
      · have h2 := c63880_lo h (c63880_lower hp he4 (T := 2801) (by norm_num)) B2 Lr
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 133) (by norm_num)) B1 Ur
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 133) (by norm_num)) B2 Lr
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 10) (by norm_num)).le B1 Ur
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 16105) (by norm_num)) B2 Lr
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 183) (by norm_num)) B1 Ur
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 183) (by norm_num)) B2 Lr
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 12) (by norm_num)).le B1 Ur
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 30941) (by norm_num)) B2 Lr
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 307) (by norm_num)) B1 Ur
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 307) (by norm_num)) B2 Lr
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 16) (by norm_num)).le B1 Ur
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 88741) (by norm_num)) B2 Lr
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 381) (by norm_num)) B1 Ur
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 381) (by norm_num)) B2 Lr
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 18) (by norm_num)).le B1 Ur
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 137561) (by norm_num)) B2 Lr
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 553) (by norm_num)) B1 Ur
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 553) (by norm_num)) B2 Lr
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 22) (by norm_num)).le B1 Ur
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 292561) (by norm_num)) B2 Lr
        omega
    · have h1 := c63880_up h (c63880_upc hp e (c := 28) h29).le B1
        (c63880_upc hr m (c := 10) h11r)
      omega

/-- The exponent `m` sits at the prime `5`. -/
private theorem c63880_r5 {p q e n m : ℕ} (hp : p.Prime) (hq : q.Prime) (h7p : 7 ≤ p)
    (h7q : 7 ≤ q) (hpq : p ≠ q) (he : 2 ≤ e) (he2 : e % 2 = 0) (hn : 7 ≤ n)
    (hm : m = 5 ∨ 9 ≤ m)
    (h : 7 * (σ 1 (p ^ e) * σ 1 (q ^ n) * σ 1 (5 ^ m)) =
      10 * ((p ^ e + 1) * (q ^ n + 1) * (5 ^ m + 1))) : False := by
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have hm5 : 5 ≤ m := by omega
  have C1 := c63880_upc p5 m (c := 4) (by norm_num)
  have C2 := c63880_lower p5 hm5 (T := 3906) (by norm_num)
  have hnq := c63880_np hq
  rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
  · have h2 := c63880_lo h (c63880_low2 hp he)
      (c63880_lower p7 hn (T := 960800) (by norm_num)) C2
    omega
  · have Uq := c63880_upper hq n
    have Lq := c63880_big hq (B := 11) (k := 7) (K := 9000000) h11q hn (by norm_num)
    rcases c63880_sp hp h7p with rfl | rfl | rfl | rfl | rfl | rfl | h29
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have A1 := c63880_exu hp 2 (T := 57) (by norm_num)
        have A2 := c63880_lower hp (le_refl 2) (T := 57) (by norm_num)
        rcases hm with rfl | hm9
        · have h1 := c63880_up2 h A1 Uq (c63880_exu p5 5 (T := 3906) (by norm_num))
          have h2 := c63880_lo h A2 Lq C2
          omega
        · have h1 := c63880_up h A1 Uq.le C1
          have h2 := c63880_lo h A2 Lq (c63880_lower p5 hm9 (T := 2441406) (by norm_num))
          omega
      · have h2 := c63880_lo h (c63880_lower hp he4 (T := 2801) (by norm_num)) Lq C2
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 133) (by norm_num)) Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 133) (by norm_num)) Lq C2
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 10) (by norm_num)).le Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 16105) (by norm_num)) Lq C2
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 183) (by norm_num)) Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 183) (by norm_num)) Lq C2
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 12) (by norm_num)).le Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 30941) (by norm_num)) Lq C2
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 307) (by norm_num)) Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 307) (by norm_num)) Lq C2
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 16) (by norm_num)).le Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 88741) (by norm_num)) Lq C2
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 381) (by norm_num)) Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 381) (by norm_num)) Lq C2
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 18) (by norm_num)).le Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 137561) (by norm_num)) Lq C2
        omega
    · rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
      · have h1 := c63880_up h (c63880_exu hp 2 (T := 553) (by norm_num)) Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp (le_refl 2) (T := 553) (by norm_num)) Lq C2
        omega
      · have h1 := c63880_up h (c63880_upc hp e (c := 22) (by norm_num)).le Uq.le C1
        have h2 := c63880_lo h (c63880_lower hp he4 (T := 292561) (by norm_num)) Lq C2
        omega
    · have h1 := c63880_up h (c63880_upc hp e (c := 28) h29).le
        (c63880_upc hq n (c := 10) h11q).le C1
      omega

/-- The three-prime core with the exponents written as `e` (even, at least two), `n ≥ 7` and
`m` equal to `5` or at least `9`. -/
private theorem c63880_core {p q r e n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5p : 5 ≤ p) (h5q : 5 ≤ q) (h5r : 5 ≤ r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hn : 7 ≤ n) (hm : m = 5 ∨ 9 ≤ m)
    (h : 7 * (σ 1 (p ^ e) * σ 1 (q ^ n) * σ 1 (r ^ m)) =
      10 * ((p ^ e + 1) * (q ^ n + 1) * (r ^ m + 1))) : False := by
  have hnp := c63880_np hp
  have hnq := c63880_np hq
  have hnr := c63880_np hr
  have hm5 : 5 ≤ m := by omega
  rcases (show p = 5 ∨ 7 ≤ p by omega) with rfl | h7p
  · exact c63880_p5 hq hr (by omega) (by omega) hqr he he2 hn hm5 h
  · rcases (show q = 5 ∨ 7 ≤ q by omega) with rfl | h7q
    · exact c63880_q5 hp hr h7p (by omega) hpr he he2 hn hm5 h
    · rcases (show r = 5 ∨ 7 ≤ r by omega) with rfl | h7r
      · exact c63880_r5 hp hq h7p h7q hpq he he2 hn hm h
      · rcases (show p = 7 ∨ 11 ≤ p by omega) with rfl | h11p
        · have h1 := c63880_up h (c63880_upc hp e (c := 6) (by norm_num)).le
            (c63880_upc hq n (c := 10) (by omega)).le (c63880_upc hr m (c := 10) (by omega))
          omega
        · rcases (show q = 7 ∨ 11 ≤ q by omega) with rfl | h11q
          · have h1 := c63880_up h (c63880_upc hp e (c := 10) h11p).le
              (c63880_upc hq n (c := 6) (by norm_num)).le (c63880_upc hr m (c := 10) (by omega))
            omega
          · have h1 := c63880_up h (c63880_upc hp e (c := 10) h11p).le
              (c63880_upc hq n (c := 10) h11q).le (c63880_upc hr m (c := 6) h7r)
            omega

private theorem c63880_three_prime_core :
    R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p q r a n m hp hq hr h5p h5q h5r hpq hpr hqr ha hn hm hm1 h
  exact c63880_core hp hq hr h5p h5q h5r hpq hpr hqr (e := 2 * a) (by omega) (by omega)
    (by omega) (by omega) h

end OMA

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.c63880_three_prime_core
