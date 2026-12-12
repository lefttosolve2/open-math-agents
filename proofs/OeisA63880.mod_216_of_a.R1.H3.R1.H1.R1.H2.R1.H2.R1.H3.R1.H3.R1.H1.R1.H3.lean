import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-! The four-prime core with smallest primes `7` and `11`. Write
`ρ(x, e) = σ (x ^ e) / (x ^ e + 1)`. It increases with `e` and stays below `x / (x - 1)`, and
the equation says `ρ(7, 2a) * ρ(11, 2b) * ρ(s, 2c) * ρ(q, n) = 10 / 7`. Only sizes are used,
together with `q` being `3`, `5` or `6` mod `7`: `n ≥ 15`, and the three other exponents are
even and at least two.

* The upper bounds `x / (x - 1)` give `q ≤ 40`, so `q` is `13`, `17`, `19` or `31`, and then
  `s ≤ 40`, `s ≤ 22`, `s ≤ 22`, `s ≤ 16` respectively. This leaves eleven pairs `(s, q)`.
* For the prime `q` the exponent is at least `15`, so `ρ(q, n)` is within a factor
  `1 - 10 ^ (-10)` of `q / (q - 1)`.
* The even exponents are split into the first few exact values and a tail, where the tail is
  squeezed between `ρ(x, k)` and `x / (x - 1)`. Every branch ends with the product of the four
  lower bounds above `10 / 7`, or the product of the four upper bounds at most `10 / 7`. -/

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

/-- Four lower bounds on the ratios multiply to at most `10 / 7`. -/
private theorem t63880_lo {A B C D X Y Z W T U V S t u v s : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : T * (X + 1) ≤ A * t) (h2 : U * (Y + 1) ≤ B * u) (h3 : V * (Z + 1) ≤ C * v)
    (h4 : S * (W + 1) ≤ D * s) :
    7 * (T * U * V * S) ≤ 10 * (t * u * v * s) := by
  have key : 7 * (T * U * V * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) ≤
      10 * (t * u * v * s) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 7 * (T * U * V * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = 7 * (T * (X + 1) * (U * (Y + 1)) * (V * (Z + 1)) * (S * (W + 1))) := by ring
      _ ≤ 7 * (A * t * (B * u) * (C * v) * (D * s)) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
      _ = 7 * (A * B * C * D) * (t * u * v * s) := by ring
      _ = 10 * (t * u * v * s) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by
        rw [h]
        ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _))

/-- Four upper bounds on the ratios, the last one strict, multiply to more than `10 / 7`. -/
private theorem t63880_up {A B C D X Y Z W m n k l P Q R S : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : m * A ≤ P * (X + 1)) (h2 : n * B ≤ Q * (Y + 1)) (h3 : k * C ≤ R * (Z + 1))
    (h4 : l * D < S * (W + 1))
    (hP : 0 < P := by omega) (hQ : 0 < Q := by omega) (hR : 0 < R := by omega) :
    10 * (m * n * k * l) < 7 * (P * Q * R * S) := by
  have key : 10 * (m * n * k * l) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) <
      7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 10 * (m * n * k * l) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = m * n * k * l * (10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))) := by ring
      _ = 7 * (m * A * (n * B) * (k * C) * (l * D)) := by
        rw [← h]
        ring
      _ < 7 * (P * (X + 1) * (Q * (Y + 1)) * (R * (Z + 1)) * (S * (W + 1))) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP (Nat.succ_pos _))
              (Nat.mul_pos hQ (Nat.succ_pos _))) (Nat.mul_pos hR (Nat.succ_pos _))))
          (by norm_num)
      _ = 7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right key

/-- The core with `s = 17` and `q = 13`. -/
private theorem t63880_s17_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (17 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (17 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 17 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg4
      · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
          (t63880_exu p11 2 (T := 133) (by norm_num))
          (t63880_exu ps 2 (T := 307) (by norm_num)) Uq
        omega
      · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
          (t63880_lower p11 (le_refl 2) (T := 133) (by norm_num))
          (t63880_lower ps hg4 (T := 88741) (by norm_num)) Lq
        omega
    · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 307) (by norm_num)) Lq
      omega
  · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
      (t63880_lower p11 hf (T := 133) (by norm_num))
      (t63880_lower ps hg (T := 307) (by norm_num)) Lq
    omega

/-- The core with `s = 19` and `q = 13`. -/
private theorem t63880_s19_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (19 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (19 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 19 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 18) (by norm_num)).le Uq
      omega
    · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 381) (by norm_num)) Lq
      omega
  · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
      (t63880_lower p11 hf (T := 133) (by norm_num))
      (t63880_lower ps hg (T := 381) (by norm_num)) Lq
    omega

/-- The core with `s = 23` and `q = 13`. -/
private theorem t63880_s23_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (23 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (23 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 23 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 22) (by norm_num)).le Uq
    omega
  · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
      (t63880_lower p11 hf (T := 133) (by norm_num))
      (t63880_lower ps hg (T := 553) (by norm_num)) Lq
    omega

/-- The core with `s = 29` and `q = 13`. -/
private theorem t63880_s29_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (29 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (29 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 29 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 28) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 28) (by norm_num)).le Uq
      omega
    · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 871) (by norm_num)) Lq
      omega

/-- The core with `s = 31` and `q = 13`. -/
private theorem t63880_s31_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (31 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (31 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 31 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 30) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 30) (by norm_num)).le Uq
      omega
    · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 993) (by norm_num)) Lq
      omega

/-- The core with `s = 37` and `q = 13`. -/
private theorem t63880_s37_q13 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (37 ^ g) * σ 1 (13 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (37 ^ g + 1) * (13 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 37 := by norm_num
  have pq : Nat.Prime 13 := by norm_num
  have Uq := t63880_upc pq n (c := 12) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 36) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 36) (by norm_num)).le Uq
      omega
    · rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg4
      · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
          (t63880_upc p11 f (c := 10) (by norm_num)).le
          (t63880_exu ps 2 (T := 1407) (by norm_num)) Uq
        omega
      · rcases (show e = 4 ∨ 6 ≤ e by omega) with rfl | he6
        · have h1 := t63880_up h (t63880_exu p7 4 (T := 2801) (by norm_num))
            (t63880_upc p11 f (c := 10) (by norm_num)).le
            (t63880_upc ps g (c := 36) (by norm_num)).le Uq
          omega
        · have h1 := t63880_lo h (t63880_lower p7 he6 (T := 137257) (by norm_num))
            (t63880_lower p11 hf4 (T := 16105) (by norm_num))
            (t63880_lower ps hg4 (T := 1926221) (by norm_num)) Lq
          omega

/-- The core with `s = 13` and `q = 17`. -/
private theorem t63880_s13_q17 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (13 ^ g) * σ 1 (17 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (13 ^ g + 1) * (17 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 13 := by norm_num
  have pq : Nat.Prime 17 := by norm_num
  have Uq := t63880_upc pq n (c := 16) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg4
      · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
          (t63880_exu p11 2 (T := 133) (by norm_num))
          (t63880_exu ps 2 (T := 183) (by norm_num)) Uq
        omega
      · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
          (t63880_lower p11 (le_refl 2) (T := 133) (by norm_num))
          (t63880_lower ps hg4 (T := 30941) (by norm_num)) Lq
        omega
    · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 183) (by norm_num)) Lq
      omega
  · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
      (t63880_lower p11 hf (T := 133) (by norm_num))
      (t63880_lower ps hg (T := 183) (by norm_num)) Lq
    omega

/-- The core with `s = 19` and `q = 17`. -/
private theorem t63880_s19_q17 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (19 ^ g) * σ 1 (17 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (19 ^ g + 1) * (17 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 19 := by norm_num
  have pq : Nat.Prime 17 := by norm_num
  have Uq := t63880_upc pq n (c := 16) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 18) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 18) (by norm_num)).le Uq
      omega
    · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 381) (by norm_num)) Lq
      omega

/-- The core with `s = 13` and `q = 19`. -/
private theorem t63880_s13_q19 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (13 ^ g) * σ 1 (19 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (13 ^ g + 1) * (19 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 13 := by norm_num
  have pq : Nat.Prime 19 := by norm_num
  have Uq := t63880_upc pq n (c := 18) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 12) (by norm_num)).le Uq
      omega
    · rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg4
      · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
          (t63880_upc p11 f (c := 10) (by norm_num)).le
          (t63880_exu ps 2 (T := 183) (by norm_num)) Uq
        omega
      · have h1 := t63880_lo h (t63880_lower p7 (le_refl 2) (T := 57) (by norm_num))
          (t63880_lower p11 hf4 (T := 16105) (by norm_num))
          (t63880_lower ps hg4 (T := 30941) (by norm_num)) Lq
        omega
  · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
      (t63880_lower p11 hf (T := 133) (by norm_num))
      (t63880_lower ps hg (T := 183) (by norm_num)) Lq
    omega

/-- The core with `s = 17` and `q = 19`. -/
private theorem t63880_s17_q19 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (17 ^ g) * σ 1 (19 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (17 ^ g + 1) * (19 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 17 := by norm_num
  have pq : Nat.Prime 19 := by norm_num
  have Uq := t63880_upc pq n (c := 18) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 16) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 16) (by norm_num)).le Uq
      omega
    · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
        (t63880_lower p11 hf4 (T := 16105) (by norm_num))
        (t63880_lower ps hg (T := 307) (by norm_num)) Lq
      omega

/-- The core with `s = 13` and `q = 31`. -/
private theorem t63880_s13_q31 {e f g n : ℕ}
    (he : 2 ≤ e) (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (13 ^ g) * σ 1 (31 ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (13 ^ g + 1) * (31 ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have ps : Nat.Prime 13 := by norm_num
  have pq : Nat.Prime 31 := by norm_num
  have Uq := t63880_upc pq n (c := 30) (by norm_num)
  have Lq := t63880_big pq (by norm_num) hn
  rcases (show e = 2 ∨ 4 ≤ e by omega) with rfl | he4
  · have h1 := t63880_up h (t63880_exu p7 2 (T := 57) (by norm_num))
      (t63880_upc p11 f (c := 10) (by norm_num)).le
      (t63880_upc ps g (c := 12) (by norm_num)).le Uq
    omega
  · rcases (show f = 2 ∨ 4 ≤ f by omega) with rfl | hf4
    · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
        (t63880_exu p11 2 (T := 133) (by norm_num))
        (t63880_upc ps g (c := 12) (by norm_num)).le Uq
      omega
    · rcases (show g = 2 ∨ 4 ≤ g by omega) with rfl | hg4
      · have h1 := t63880_up h (t63880_upc p7 e (c := 6) (by norm_num)).le
          (t63880_upc p11 f (c := 10) (by norm_num)).le
          (t63880_exu ps 2 (T := 183) (by norm_num)) Uq
        omega
      · have h1 := t63880_lo h (t63880_lower p7 he4 (T := 2801) (by norm_num))
          (t63880_lower p11 hf4 (T := 16105) (by norm_num))
          (t63880_lower ps hg4 (T := 30941) (by norm_num)) Lq
        omega

/-- The core with the exponents written as `e`, `f`, `g` (even, at least two) and `n ≥ 15`. -/
private theorem t63880_core {s q e f g n : ℕ} (hs : s.Prime) (hq : q.Prime) (hs13 : 13 ≤ s)
    (hq13 : 13 ≤ q) (hq7 : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) (hqs : q ≠ s) (he : 2 ≤ e)
    (he2 : e % 2 = 0) (hf : 2 ≤ f) (hf2 : f % 2 = 0) (hg : 2 ≤ g) (hg2 : g % 2 = 0)
    (hn : 15 ≤ n)
    (h : 7 * (σ 1 (7 ^ e) * σ 1 (11 ^ f) * σ 1 (s ^ g) * σ 1 (q ^ n)) =
      10 * ((7 ^ e + 1) * (11 ^ f + 1) * (s ^ g + 1) * (q ^ n + 1))) : False := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have A := (t63880_upc p7 e (c := 6) (by norm_num)).le
  have B := (t63880_upc p11 f (c := 10) (by norm_num)).le
  have hq40 : q ≤ 40 := by
    by_contra hc
    have h1 := t63880_up h A B (t63880_upc hs g (c := 12) hs13).le
      (t63880_upc hq n (c := 40) (by omega))
    omega
  have hq4 : q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 31 := by
    interval_cases q <;> first | omega | exact absurd hq (by norm_num)
  rcases hq4 with rfl | rfl | rfl | rfl
  · have hs40 : s ≤ 40 := by
      by_contra hc
      have h1 := t63880_up h A B (t63880_upc hs g (c := 40) (by omega)).le
        (t63880_upc hq n (c := 12) (by norm_num))
      omega
    have hs6 : s = 17 ∨ s = 19 ∨ s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 := by
      interval_cases s <;> first | omega | exact absurd hs (by norm_num)
    rcases hs6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact t63880_s17_q13 he he2 hf hf2 hg hg2 hn h
    · exact t63880_s19_q13 he he2 hf hf2 hg hn h
    · exact t63880_s23_q13 he he2 hf hg hn h
    · exact t63880_s29_q13 he he2 hf hf2 hg hn h
    · exact t63880_s31_q13 he he2 hf hf2 hg hn h
    · exact t63880_s37_q13 he he2 hf hf2 hg hg2 hn h
  · have hs22 : s ≤ 22 := by
      by_contra hc
      have h1 := t63880_up h A B (t63880_upc hs g (c := 22) (by omega)).le
        (t63880_upc hq n (c := 16) (by norm_num))
      omega
    have hs2 : s = 13 ∨ s = 19 := by
      interval_cases s <;> first | omega | exact absurd hs (by norm_num)
    rcases hs2 with rfl | rfl
    · exact t63880_s13_q17 he he2 hf hf2 hg hg2 hn h
    · exact t63880_s19_q17 he he2 hf hf2 hg hn h
  · have hs22 : s ≤ 22 := by
      by_contra hc
      have h1 := t63880_up h A B (t63880_upc hs g (c := 22) (by omega)).le
        (t63880_upc hq n (c := 18) (by norm_num))
      omega
    have hs2 : s = 13 ∨ s = 17 := by
      interval_cases s <;> first | omega | exact absurd hs (by norm_num)
    rcases hs2 with rfl | rfl
    · exact t63880_s13_q19 he he2 hf hf2 hg hg2 hn h
    · exact t63880_s17_q19 he he2 hf hf2 hg hn h
  · have hs16 : s ≤ 16 := by
      by_contra hc
      have h1 := t63880_up h A B (t63880_upc hs g (c := 16) (by omega)).le
        (t63880_upc hq n (c := 30) (by norm_num))
      omega
    have hs1 : s = 13 := by
      interval_cases s <;> first | omega | exact absurd hs (by norm_num)
    subst hs1
    exact t63880_s13_q31 he he2 hf hf2 hg hg2 hn h

private theorem t63880_four_prime_core :
    R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro s q a b c n hs hq hs13 hq13 hq7 hqs ha hb hc hn h
  exact t63880_core hs hq hs13 hq13 hq7 hqs (e := 2 * a) (f := 2 * b) (g := 2 * c) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

end OMA

theorem OMA.solution :
    OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.t63880_four_prime_core
