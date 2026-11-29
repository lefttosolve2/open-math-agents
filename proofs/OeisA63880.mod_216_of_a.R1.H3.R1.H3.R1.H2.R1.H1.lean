import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1

/-! The two-prime powerful core. Write `r(p, a) = σ (p ^ a) / (p ^ a + 1)`. It increases with
`a` and stays below `p / (p - 1)`, and the equation says `r(p, a) * r(q, b) = 100 / 91`.
The upper bounds force `p ≤ 19`; for each of `p = 11, 13, 17, 19` the lower bounds at
exponents two, three and four pin `q` and the exponents down to a few explicit cases. -/

namespace OMA
open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem a63880_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The ratio `r(p, a)` is at least `r(p, k)` when `k ≤ a`; here `T` stands for `σ (p ^ k)`. -/
private theorem a63880_lower {p : ℕ} (hp : p.Prime) {k a T : ℕ} (hk : k ≤ a)
    (hT : (p - 1) * T + 1 = p * p ^ k) : T * (p ^ a + 1) ≤ σ 1 (p ^ a) * (p ^ k + 1) := by
  have hS := a63880_geo hp a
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

/-- The ratio `r(p, a)` is below `p / (p - 1)`. -/
private theorem a63880_upper {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) < p * (p ^ a + 1) := by
  have h := a63880_geo hp a
  have hpos := hp.pos
  rw [mul_add, mul_one]
  omega

private theorem a63880_T1 {q : ℕ} (hq : 0 < q) : (q - 1) * (q + 1) + 1 = q * q ^ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem a63880_T2 {q : ℕ} (hq : 0 < q) :
    (q - 1) * (q ^ 2 + q + 1) + 1 = q * q ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
  rw [Nat.add_sub_cancel]
  ring

/-- Two lower bounds on the ratios multiply to at most `100 / 91`. -/
private theorem a63880_lo {A B X Y T U t u : ℕ} (h : 91 * (A * B) = 100 * (X * Y))
    (h1 : T * X ≤ A * t) (h2 : U * Y ≤ B * u) (hX : 0 < X) (hY : 0 < Y) :
    91 * (T * U) ≤ 100 * (t * u) := by
  have key : 91 * (T * U) * (X * Y) ≤ 100 * (t * u) * (X * Y) :=
    calc 91 * (T * U) * (X * Y) = 91 * ((T * X) * (U * Y)) := by ring
      _ ≤ 91 * ((A * t) * (B * u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = 91 * (A * B) * (t * u) := by ring
      _ = 100 * (t * u) * (X * Y) := by
        rw [h]
        ring
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hX hY)

/-- Two upper bounds on the ratios, one of them strict, multiply to more than `100 / 91`. -/
private theorem a63880_up {A B X Y m n P Q : ℕ} (h : 91 * (A * B) = 100 * (X * Y))
    (h1 : m * A ≤ P * X) (h2 : n * B < Q * Y) (hX : 0 < X) (hP : 0 < P) :
    100 * (m * n) < 91 * (P * Q) := by
  have key : 100 * (m * n) * (X * Y) < 91 * (P * Q) * (X * Y) :=
    calc 100 * (m * n) * (X * Y) = (m * n) * (100 * (X * Y)) := by ring
      _ = 91 * ((m * A) * (n * B)) := by
        rw [← h]
        ring
      _ < 91 * ((P * X) * (Q * Y)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.mul_pos hP hX))
          (by norm_num)
      _ = 91 * (P * Q) * (X * Y) := by ring
  exact Nat.lt_of_mul_lt_mul_right key

private theorem a63880_c11 {q a b : ℕ} (hq : q.Prime) (hpq : 11 < q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 91 * (σ 1 (11 ^ a) * σ 1 (q ^ b)) = 100 * ((11 ^ a + 1) * (q ^ b + 1))) : False := by
  have hp : Nat.Prime 11 := by norm_num
  have hY : 0 < q ^ b + 1 := Nat.succ_pos _
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    have hA : σ 1 (11 ^ 2) = 133 := by
      have := a63880_geo hp 2
      omega
    rw [hA] at h
    have h1 := a63880_up h (m := 122) (P := 133) (by norm_num) (a63880_upper hq b)
      (by norm_num) (by norm_num)
    have h2 := a63880_lo h (T := 133) (t := 122) (by norm_num)
      (a63880_lower hq hb (a63880_T2 hq.pos)) (by norm_num) hY
    have hq125 : q = 125 := by
      by_contra hne
      have hle : q ≤ 124 := by omega
      nlinarith [Nat.mul_le_mul_right q hle]
    subst hq125
    exact absurd hq (by norm_num)
  · have h2 := a63880_lo h (a63880_lower hp h3 (T := 1464) (by norm_num))
      (a63880_lower hq (k := 1) (by omega) (a63880_T1 hq.pos)) (Nat.succ_pos _) hY
    rw [pow_one] at h2
    omega

private theorem a63880_c13 {q a b : ℕ} (hq : q.Prime) (hpq : 13 < q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 91 * (σ 1 (13 ^ a) * σ 1 (q ^ b)) = 100 * ((13 ^ a + 1) * (q ^ b + 1))) : False := by
  have hp : Nat.Prime 13 := by norm_num
  have hY : 0 < q ^ b + 1 := Nat.succ_pos _
  have hQ := a63880_lower hq hb (a63880_T2 hq.pos)
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    have hA : σ 1 (13 ^ 2) = 183 := by
      have := a63880_geo hp 2
      omega
    rw [hA] at h
    have h1 := a63880_up h (m := 170) (P := 183) (by norm_num) (a63880_upper hq b)
      (by norm_num) (by norm_num)
    have h2 := a63880_lo h (T := 183) (t := 170) (by norm_num) hQ (by norm_num) hY
    have hq48 : q = 48 := by
      by_contra hne
      have hle : q ≤ 47 := by omega
      nlinarith [Nat.mul_le_mul_right q hle]
    subst hq48
    exact absurd hq (by norm_num)
  · have h1 := a63880_up h (a63880_upper hp a).le (a63880_upper hq b) (Nat.succ_pos _)
      (by norm_num)
    have h2 := a63880_lo h (a63880_lower hp h3 (T := 2380) (by norm_num)) hQ (Nat.succ_pos _) hY
    have hge : 68 ≤ q := by
      by_contra hne
      have hle : q ≤ 67 := by omega
      nlinarith [Nat.mul_le_mul_right q hle]
    have hle : q ≤ 70 := by omega
    interval_cases q <;> exact absurd hq (by norm_num)

private theorem a63880_c17 {q a b : ℕ} (hq : q.Prime) (hpq : 17 < q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 91 * (σ 1 (17 ^ a) * σ 1 (q ^ b)) = 100 * ((17 ^ a + 1) * (q ^ b + 1))) : False := by
  have hp : Nat.Prime 17 := by norm_num
  have hX : 0 < 17 ^ a + 1 := Nat.succ_pos _
  have hY : 0 < q ^ b + 1 := Nat.succ_pos _
  have hQ := a63880_lower hq hb (a63880_T2 hq.pos)
  have h1 := a63880_up h (a63880_upper hp a).le (a63880_upper hq b) hX (by norm_num)
  have h2 := a63880_lo h (a63880_lower hp ha (T := 307) (by norm_num)) hQ hX hY
  have hge : 27 ≤ q := by
    by_contra hne
    have hle : q ≤ 26 := by omega
    nlinarith [Nat.mul_le_mul_right q hle]
  have hle : q ≤ 30 := by omega
  have hq29 : q = 29 := by
    interval_cases q <;> first | rfl | exact absurd hq (by norm_num)
  subst hq29
  have hq' : Nat.Prime 29 := hq
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    have hA : σ 1 (17 ^ 2) = 307 := by
      have := a63880_geo hp 2
      omega
    rw [hA] at h
    have h3 := a63880_up h (m := 290) (P := 307) (by norm_num) (a63880_upper hq' b)
      (by norm_num) (by norm_num)
    omega
  · rcases Nat.lt_or_ge b 3 with hb3 | hb3
    · obtain rfl : b = 2 := by omega
      have hB : σ 1 (29 ^ 2) = 871 := by
        have := a63880_geo hq' 2
        omega
      rw [hB] at h
      rcases Nat.lt_or_ge a 4 with h4 | h4
      · obtain rfl : a = 3 := by omega
        have hA : σ 1 (17 ^ 3) = 5220 := by
          have := a63880_geo hp 3
          have e : 17 * 17 ^ 3 = (17 - 1) * 5220 + 1 := by norm_num
          rw [e] at this
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_right_cancel this)
        rw [hA] at h
        norm_num at h
      · have h5 := a63880_lo h (a63880_lower hp h4 (T := 88741) (by norm_num))
          (U := 871) (u := 842) (by norm_num) hX (by norm_num)
        omega
    · have h5 := a63880_lo h (a63880_lower hp h3 (T := 5220) (by norm_num))
        (a63880_lower hq' hb3 (T := 25260) (by norm_num)) hX hY
      omega

private theorem a63880_c19 {q a b : ℕ} (hq : q.Prime) (hpq : 19 < q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 91 * (σ 1 (19 ^ a) * σ 1 (q ^ b)) = 100 * ((19 ^ a + 1) * (q ^ b + 1))) : False := by
  have hp : Nat.Prime 19 := by norm_num
  have hX : 0 < 19 ^ a + 1 := Nat.succ_pos _
  have hY : 0 < q ^ b + 1 := Nat.succ_pos _
  have h1 := a63880_up h (a63880_upper hp a).le (a63880_upper hq b) hX (by norm_num)
  have hle : q ≤ 25 := by omega
  have hq23 : q = 23 := by
    interval_cases q <;> first | rfl | exact absurd hq (by norm_num)
  subst hq23
  have hq' : Nat.Prime 23 := hq
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · obtain rfl : a = 2 := by omega
    have hA : σ 1 (19 ^ 2) = 381 := by
      have := a63880_geo hp 2
      omega
    rw [hA] at h
    rcases Nat.lt_or_ge b 3 with hb3 | hb3
    · obtain rfl : b = 2 := by omega
      have hB : σ 1 (23 ^ 2) = 553 := by
        have := a63880_geo hq' 2
        omega
      rw [hB] at h
      omega
    · have h5 := a63880_lo h (T := 381) (t := 362) (by norm_num)
        (a63880_lower hq' hb3 (T := 12720) (by norm_num)) (by norm_num) hY
      omega
  · have h5 := a63880_lo h (a63880_lower hp h3 (T := 7240) (by norm_num))
      (a63880_lower hq' hb (T := 553) (by norm_num)) hX hY
    omega

private theorem a63880_two_prime_core : R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro p q a b hp hq h11 hpq ha hb h
  have hp22 : p ≤ 22 := by
    have h1 := a63880_up h (a63880_upper hp a).le (a63880_upper hq b) (Nat.succ_pos _)
      hp.pos
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    by_contra hc
    obtain ⟨i, rfl⟩ : ∃ i, m = 22 + i := ⟨m - 22, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = 23 + i + j := ⟨n - 23 - i, by omega⟩
    nlinarith [Nat.zero_le (i * j), Nat.zero_le (i * i)]
  interval_cases p
  all_goals first
    | exact a63880_c11 hq hpq ha hb h
    | exact a63880_c13 hq hpq ha hb h
    | exact a63880_c17 hq hpq ha hb h
    | exact a63880_c19 hq hpq ha hb h
    | exact absurd hp (by norm_num)

end OMA

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.a63880_two_prime_core
