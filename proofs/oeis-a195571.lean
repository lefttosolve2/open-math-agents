import OMAStatements.S_oeis_a195571
import Mathlib

/-!
# OEIS A195571: the conjectured recurrence holds

Write `s = sqrt 26`. The complete quotients of `1/5 + sqrt(1 + (1/5)^2) = (1 + s)/5` are
periodic: `(1 + s)/5, (s + 4)/2, (s + 4)/5, (1 + s)/5, ...`, so the continued fraction terms are
`1, 4, 1` repeated. Hence the convergents satisfy `u (k+6) = 10 * u (k+3) + u k` for `u = p` and
`u = q`. `p k` and `q k` are coprime (determinant identity) and positive; both are odd exactly
when `k` is a multiple of 3, otherwise exactly one of them is even. So the denominator of
`(p^2 - q^2)/(2*p*q)` is `p*q` when `3` divides `k` and `2*p*q` otherwise, and the products
`p (k) * q (k)` satisfy `z (k+9) = 101 * z (k+6) + 101 * z (k+3) - z k`.
-/

namespace OMA.A195571

open OMA.S_oeis_a195571

theorem s_sq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)

theorem s_gt : (5 : ℝ) < Real.sqrt 26 := by
  have h0 := Real.sqrt_nonneg 26
  have h2 := s_sq
  by_contra h
  nlinarith

theorem s_lt : Real.sqrt 26 < 6 := by
  have h0 := Real.sqrt_nonneg 26
  have h2 := s_sq
  by_contra h
  nlinarith

theorem x_zero : x 0 = (1 + Real.sqrt 26) / 5 := by
  have h : Real.sqrt (1 + (1 / 5) ^ 2) = Real.sqrt 26 / 5 := by
    rw [show (1 : ℝ) + (1 / 5) ^ 2 = 26 / 5 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e : x 0 = 1 / 5 + Real.sqrt (1 + (1 / 5) ^ 2) := rfl
  rw [e, h]
  ring

theorem x_succ (k : ℕ) : x (k + 1) = 1 / (x k - ⌊x k⌋) := rfl

theorem floorA : ⌊(1 + Real.sqrt 26) / 5⌋ = 1 := by
  have h1 := s_gt
  have h2 := s_lt
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

theorem floorB : ⌊(Real.sqrt 26 + 4) / 2⌋ = 4 := by
  have h1 := s_gt
  have h2 := s_lt
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

theorem floorC : ⌊(Real.sqrt 26 + 4) / 5⌋ = 1 := by
  have h1 := s_gt
  have h2 := s_lt
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

theorem stepA (k : ℕ) (h : x k = (1 + Real.sqrt 26) / 5) :
    x (k + 1) = (Real.sqrt 26 + 4) / 2 := by
  have hs := s_sq
  have h5 := s_gt
  have hne : (1 + Real.sqrt 26) / 5 - 1 ≠ 0 := by
    have : (0 : ℝ) < (1 + Real.sqrt 26) / 5 - 1 := by linarith
    exact this.ne'
  rw [x_succ, h, floorA]
  push_cast
  rw [div_eq_div_iff hne (by norm_num)]
  nlinarith

theorem stepB (k : ℕ) (h : x k = (Real.sqrt 26 + 4) / 2) :
    x (k + 1) = (Real.sqrt 26 + 4) / 5 := by
  have hs := s_sq
  have h5 := s_gt
  have hne : (Real.sqrt 26 + 4) / 2 - 4 ≠ 0 := by
    have : (0 : ℝ) < (Real.sqrt 26 + 4) / 2 - 4 := by linarith
    exact this.ne'
  rw [x_succ, h, floorB]
  push_cast
  rw [div_eq_div_iff hne (by norm_num)]
  nlinarith

theorem stepC (k : ℕ) (h : x k = (Real.sqrt 26 + 4) / 5) :
    x (k + 1) = (1 + Real.sqrt 26) / 5 := by
  have hs := s_sq
  have h5 := s_gt
  have hne : (Real.sqrt 26 + 4) / 5 - 1 ≠ 0 := by
    have : (0 : ℝ) < (Real.sqrt 26 + 4) / 5 - 1 := by linarith
    exact this.ne'
  rw [x_succ, h, floorC]
  push_cast
  rw [div_eq_div_iff hne (by norm_num)]
  nlinarith

/-- The complete quotients have period 3. -/
theorem x_mod (j : ℕ) :
    x (3 * j) = (1 + Real.sqrt 26) / 5 ∧ x (3 * j + 1) = (Real.sqrt 26 + 4) / 2 ∧
      x (3 * j + 2) = (Real.sqrt 26 + 4) / 5 := by
  induction j with
  | zero =>
    have h0 : x (3 * 0) = (1 + Real.sqrt 26) / 5 := x_zero
    have h1 : x (3 * 0 + 1) = (Real.sqrt 26 + 4) / 2 := stepA _ h0
    have h2 : x (3 * 0 + 2) = (Real.sqrt 26 + 4) / 5 := stepB _ h1
    exact ⟨h0, h1, h2⟩
  | succ j ih =>
    have h0 : x (3 * (j + 1)) = (1 + Real.sqrt 26) / 5 := by
      rw [show 3 * (j + 1) = 3 * j + 2 + 1 by ring]
      exact stepC _ ih.2.2
    have h1 : x (3 * (j + 1) + 1) = (Real.sqrt 26 + 4) / 2 := stepA _ h0
    have h2 : x (3 * (j + 1) + 2) = (Real.sqrt 26 + 4) / 5 := stepB _ h1
    exact ⟨h0, h1, h2⟩

/-- The continued fraction terms are `1, 4, 1` repeated. -/
theorem dig (k : ℕ) : (k % 3 = 1 → d k = 4) ∧ (k % 3 ≠ 1 → d k = 1) := by
  obtain ⟨j, hj⟩ : ∃ j, k = 3 * j ∨ k = 3 * j + 1 ∨ k = 3 * j + 2 := ⟨k / 3, by omega⟩
  obtain ⟨h0, h1, h2⟩ := x_mod j
  rcases hj with rfl | rfl | rfl
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    show ⌊x (3 * j)⌋ = 1
    rw [h0]
    exact floorA
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    show ⌊x (3 * j + 1)⌋ = 4
    rw [h1]
    exact floorB
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    show ⌊x (3 * j + 2)⌋ = 1
    rw [h2]
    exact floorC

theorem p_rec (k : ℕ) : p (k + 2) = d (k + 2) * p (k + 1) + p k := by
  rfl

theorem q_rec (k : ℕ) : q (k + 2) = d (k + 2) * q (k + 1) + q k := by
  rfl

/-- Advancing by one period of the continued fraction. -/
theorem six (u : ℕ → ℤ) (hu : ∀ k, u (k + 2) = d (k + 2) * u (k + 1) + u k) (k : ℕ) :
    u (k + 6) = 10 * u (k + 3) + u k := by
  have h2 := hu k
  have h3 : u (k + 3) = d (k + 3) * u (k + 2) + u (k + 1) := hu (k + 1)
  have h4 : u (k + 4) = d (k + 4) * u (k + 3) + u (k + 2) := hu (k + 2)
  have h5 : u (k + 5) = d (k + 5) * u (k + 4) + u (k + 3) := hu (k + 3)
  have h6 : u (k + 6) = d (k + 6) * u (k + 5) + u (k + 4) := hu (k + 4)
  have e2 := dig (k + 2)
  have e3 := dig (k + 3)
  have e4 := dig (k + 4)
  have e5 := dig (k + 5)
  have e6 := dig (k + 6)
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · have v2 : d (k + 2) = 1 := e2.2 (by omega)
    have v3 : d (k + 3) = 1 := e3.2 (by omega)
    have v4 : d (k + 4) = 4 := e4.1 (by omega)
    have v5 : d (k + 5) = 1 := e5.2 (by omega)
    have v6 : d (k + 6) = 1 := e6.2 (by omega)
    rw [v2] at h2; rw [v3] at h3; rw [v4] at h4; rw [v5] at h5; rw [v6] at h6
    linarith
  · have v2 : d (k + 2) = 1 := e2.2 (by omega)
    have v3 : d (k + 3) = 4 := e3.1 (by omega)
    have v4 : d (k + 4) = 1 := e4.2 (by omega)
    have v5 : d (k + 5) = 1 := e5.2 (by omega)
    have v6 : d (k + 6) = 4 := e6.1 (by omega)
    rw [v2] at h2; rw [v3] at h3; rw [v4] at h4; rw [v5] at h5; rw [v6] at h6
    linarith
  · have v2 : d (k + 2) = 4 := e2.1 (by omega)
    have v3 : d (k + 3) = 1 := e3.2 (by omega)
    have v4 : d (k + 4) = 1 := e4.2 (by omega)
    have v5 : d (k + 5) = 4 := e5.1 (by omega)
    have v6 : d (k + 6) = 1 := e6.2 (by omega)
    rw [v2] at h2; rw [v3] at h3; rw [v4] at h4; rw [v5] at h5; rw [v6] at h6
    linarith

theorem p_six (k : ℕ) : p (k + 6) = 10 * p (k + 3) + p k := six p p_rec k

theorem q_six (k : ℕ) : q (k + 6) = 10 * q (k + 3) + q k := six q q_rec k

/-- The first convergents. -/
theorem vals :
    (p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 6 ∧ p 3 = 11 ∧ p 4 = 50 ∧ p 5 = 61 ∧ p 6 = 111 ∧ p 7 = 505 ∧ p 8 = 616 ∧ p 9 = 1121) ∧
    (q 0 = 1 ∧ q 1 = 4 ∧ q 2 = 5 ∧ q 3 = 9 ∧ q 4 = 41 ∧ q 5 = 50 ∧ q 6 = 91 ∧ q 7 = 414 ∧ q 8 = 505 ∧ q 9 = 919) := by
  have d0 : d 0 = 1 := (dig 0).2 (by omega)
  have d1 : d 1 = 4 := (dig 1).1 (by omega)
  have d2 : d 2 = 1 := (dig 2).2 (by omega)
  have d3 : d 3 = 1 := (dig 3).2 (by omega)
  have d4 : d 4 = 4 := (dig 4).1 (by omega)
  have d5 : d 5 = 1 := (dig 5).2 (by omega)
  have hp0 : p 0 = 1 := by
    have h : p 0 = d 0 := rfl
    rw [d0] at h
    exact h
  have hp1 : p 1 = 5 := by
    have h : p 1 = d 1 * d 0 + 1 := rfl
    rw [d1, d0] at h
    omega
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = 4 := by
    have h : q 1 = d 1 := rfl
    rw [d1] at h
    exact h
  have hp2 : p 2 = 6 := by
    have h : p 2 = d 2 * p 1 + p 0 := p_rec 0
    rw [d2, hp1, hp0] at h
    omega
  have hq2 : q 2 = 5 := by
    have h : q 2 = d 2 * q 1 + q 0 := q_rec 0
    rw [d2, hq1, hq0] at h
    omega
  have hp3 : p 3 = 11 := by
    have h : p 3 = d 3 * p 2 + p 1 := p_rec 1
    rw [d3, hp2, hp1] at h
    omega
  have hq3 : q 3 = 9 := by
    have h : q 3 = d 3 * q 2 + q 1 := q_rec 1
    rw [d3, hq2, hq1] at h
    omega
  have hp4 : p 4 = 50 := by
    have h : p 4 = d 4 * p 3 + p 2 := p_rec 2
    rw [d4, hp3, hp2] at h
    omega
  have hq4 : q 4 = 41 := by
    have h : q 4 = d 4 * q 3 + q 2 := q_rec 2
    rw [d4, hq3, hq2] at h
    omega
  have hp5 : p 5 = 61 := by
    have h : p 5 = d 5 * p 4 + p 3 := p_rec 3
    rw [d5, hp4, hp3] at h
    omega
  have hq5 : q 5 = 50 := by
    have h : q 5 = d 5 * q 4 + q 3 := q_rec 3
    rw [d5, hq4, hq3] at h
    omega
  have hp6 : p 6 = 111 := by
    have h : p 6 = 10 * p 3 + p 0 := p_six 0
    rw [hp3, hp0] at h
    omega
  have hq6 : q 6 = 91 := by
    have h : q 6 = 10 * q 3 + q 0 := q_six 0
    rw [hq3, hq0] at h
    omega
  have hp7 : p 7 = 505 := by
    have h : p 7 = 10 * p 4 + p 1 := p_six 1
    rw [hp4, hp1] at h
    omega
  have hq7 : q 7 = 414 := by
    have h : q 7 = 10 * q 4 + q 1 := q_six 1
    rw [hq4, hq1] at h
    omega
  have hp8 : p 8 = 616 := by
    have h : p 8 = 10 * p 5 + p 2 := p_six 2
    rw [hp5, hp2] at h
    omega
  have hq8 : q 8 = 505 := by
    have h : q 8 = 10 * q 5 + q 2 := q_six 2
    rw [hq5, hq2] at h
    omega
  have hp9 : p 9 = 1121 := by
    have h : p 9 = 10 * p 6 + p 3 := p_six 3
    rw [hp6, hp3] at h
    omega
  have hq9 : q 9 = 919 := by
    have h : q 9 = 10 * q 6 + q 3 := q_six 3
    rw [hq6, hq3] at h
    omega
  exact ⟨⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩,
    ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9⟩⟩

theorem pos_aux (k : ℕ) : (0 < p k ∧ 0 < q k) ∧ (0 < p (k + 1) ∧ 0 < q (k + 1)) := by
  obtain ⟨⟨hp0, hp1, -⟩, ⟨hq0, hq1, -⟩⟩ := vals
  induction k with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hp0]; norm_num
    · rw [hq0]; norm_num
    · show 0 < p 1
      rw [hp1]; norm_num
    · show 0 < q 1
      rw [hq1]; norm_num
  | succ k ih =>
    have hd : 0 < d (k + 2) := by
      have := dig (k + 2)
      omega
    refine ⟨ih.2, ?_, ?_⟩
    · show 0 < p (k + 2)
      have := mul_pos hd ih.2.1
      linarith [p_rec k, ih.1.1]
    · show 0 < q (k + 2)
      have := mul_pos hd ih.2.2
      linarith [q_rec k, ih.1.2]

theorem det (k : ℕ) : p (k + 1) * q k - p k * q (k + 1) = (-1) ^ k := by
  obtain ⟨⟨hp0, hp1, -⟩, ⟨hq0, hq1, -⟩⟩ := vals
  induction k with
  | zero =>
    show p 1 * q 0 - p 0 * q 1 = (-1) ^ 0
    rw [hp0, hp1, hq0, hq1]
    norm_num
  | succ k ih =>
    have e1 : p (k + 1 + 1) = d (k + 2) * p (k + 1) + p k := p_rec k
    have e2 : q (k + 1 + 1) = d (k + 2) * q (k + 1) + q k := q_rec k
    rw [e1, e2, pow_succ]
    linear_combination (-1 : ℤ) * ih

theorem coprime (k : ℕ) : IsCoprime (p k) (q k) := by
  have h := det k
  have e : ((-1 : ℤ) ^ k) * ((-1) ^ k) = 1 := by
    rw [← mul_pow]
    norm_num
  exact ⟨-q (k + 1) * (-1) ^ k, p (k + 1) * (-1) ^ k, by linear_combination ((-1 : ℤ) ^ k) * h + e⟩

theorem p_par (k : ℕ) : p (k + 6) % 2 = p k % 2 := by
  have := p_six k
  omega

theorem q_par (k : ℕ) : q (k + 6) % 2 = q k % 2 := by
  have := q_six k
  omega

/-- Both odd exactly when `3` divides `k`; otherwise exactly one of `p k`, `q k` is even. -/
theorem par (k : ℕ) :
    (k % 3 = 0 → p k % 2 = 1 ∧ q k % 2 = 1) ∧ (k % 3 ≠ 0 → (p k + q k) % 2 = 1) := by
  obtain ⟨⟨hp0, hp1, hp2, hp3, hp4, hp5, -⟩, ⟨hq0, hq1, hq2, hq3, hq4, hq5, -⟩⟩ := vals
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      have h1 := ih j (by omega)
      have h2 := p_par j
      have h3 := q_par j
      omega

theorem cop_sq (P Q : ℤ) (hc : IsCoprime P Q) :
    IsCoprime (P ^ 2 - Q ^ 2) P ∧ IsCoprime (P ^ 2 - Q ^ 2) Q := by
  constructor
  · have e : P ^ 2 - Q ^ 2 = -(Q ^ 2) + P * P := by ring
    rw [e]
    exact (hc.symm.pow_left).neg_left.add_mul_left_left P
  · have e : P ^ 2 - Q ^ 2 = P ^ 2 + Q * (-Q) := by ring
    rw [e]
    exact (hc.pow_left).add_mul_left_left (-Q)

/-- The denominator when exactly one of `P`, `Q` is even. -/
theorem den_opp (P Q : ℤ) (hP : 0 < P) (hQ : 0 < Q) (hc : IsCoprime P Q)
    (ho : (P + Q) % 2 = 1) :
    ((((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ))).den : ℤ) = 2 * (P * Q) := by
  obtain ⟨h1, h2⟩ := cop_sq P Q hc
  have h3 : IsCoprime (P ^ 2 - Q ^ 2) 2 := by
    obtain ⟨t, ht⟩ : ∃ t, P + Q = 2 * t + 1 := ⟨(P + Q) / 2, by omega⟩
    have hPt : P = 2 * t + 1 - Q := by linarith
    refine ⟨1, -(2 * (t - Q) * t + (t - Q) + t), ?_⟩
    rw [hPt]
    ring
  have hN : IsCoprime (P ^ 2 - Q ^ 2) (2 * P * Q) := (h3.mul_right h1).mul_right h2
  have hD : (0 : ℤ) < 2 * P * Q := by
    have := mul_pos hP hQ
    linarith
  have e : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) =
      ((P ^ 2 - Q ^ 2 : ℤ) : ℚ) / ((2 * P * Q : ℤ) : ℚ) := by
    push_cast
    ring
  rw [e, Rat.den_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.mp hN)]
  ring

/-- The denominator when `P` and `Q` are both odd. -/
theorem den_odd (P Q : ℤ) (hP : 0 < P) (hQ : 0 < Q) (hc : IsCoprime P Q)
    (hP2 : P % 2 = 1) (hQ2 : Q % 2 = 1) :
    ((((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ))).den : ℤ) = P * Q := by
  obtain ⟨h1, h2⟩ := cop_sq P Q hc
  obtain ⟨u, hu⟩ : ∃ u, P = 2 * u + 1 := ⟨P / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, Q = 2 * v + 1 := ⟨Q / 2, by omega⟩
  have hM : P ^ 2 - Q ^ 2 = 2 * (2 * (u * u + u - v * v - v)) := by
    rw [hu, hv]
    ring
  rw [hM] at h1 h2
  have g1 : IsCoprime (2 * (u * u + u - v * v - v)) P := h1.of_mul_left_right
  have g2 : IsCoprime (2 * (u * u + u - v * v - v)) Q := h2.of_mul_left_right
  have hN : IsCoprime (2 * (u * u + u - v * v - v)) (P * Q) := g1.mul_right g2
  have hD : (0 : ℤ) < P * Q := mul_pos hP hQ
  have hPq : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP
  have hQq : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hMq : (P : ℚ) ^ 2 - (Q : ℚ) ^ 2 = 2 * ((2 * (u * u + u - v * v - v) : ℤ) : ℚ) := by
    have h := congrArg (Int.cast : ℤ → ℚ) hM
    push_cast at h ⊢
    linarith
  have e : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) =
      ((2 * (u * u + u - v * v - v) : ℤ) : ℚ) / ((P * Q : ℤ) : ℚ) := by
    rw [hMq, Int.cast_mul P Q, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hPq.ne') hQq.ne')
      (mul_ne_zero hPq.ne' hQq.ne')]
    ring
  rw [e, Rat.den_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.mp hN)]

theorem a_succ (k : ℕ) :
    a (k + 1) = ((((p k : ℤ) : ℚ) ^ 2 - ((q k : ℤ) : ℚ) ^ 2) /
      (2 * ((p k : ℤ) : ℚ) * ((q k : ℤ) : ℚ))).den := by
  rfl

/-- The terms whose index is `1 (mod 3)`. -/
theorem den0 (k : ℕ) (h : k % 3 = 0) : (a (k + 1) : ℤ) = p k * q k := by
  rw [a_succ]
  exact den_odd (p k) (q k) (pos_aux k).1.1 (pos_aux k).1.2 (coprime k) ((par k).1 h).1
    ((par k).1 h).2

/-- The other terms. -/
theorem den1 (k : ℕ) (h : k % 3 ≠ 0) : (a (k + 1) : ℤ) = 2 * (p k * q k) := by
  rw [a_succ]
  exact den_opp (p k) (q k) (pos_aux k).1.1 (pos_aux k).1.2 (coprime k) ((par k).2 h)

/-- Controls: the entry's first listed terms, from the definition. -/
theorem controls :
    a 1 = 1 ∧ a 2 = 40 ∧ a 3 = 60 ∧ a 4 = 99 ∧ a 5 = 4100 ∧ a 6 = 6100 ∧ a 7 = 10101 ∧ a 8 = 418140 ∧ a 9 = 622160 ∧ a 10 = 1030199 := by
  obtain ⟨⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩,
    ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9⟩⟩ := vals
  have c1 : (a 1 : ℤ) = p 0 * q 0 := den0 0 (by omega)
  rw [hp0, hq0] at c1
  have c2 : (a 2 : ℤ) = 2 * (p 1 * q 1) := den1 1 (by omega)
  rw [hp1, hq1] at c2
  have c3 : (a 3 : ℤ) = 2 * (p 2 * q 2) := den1 2 (by omega)
  rw [hp2, hq2] at c3
  have c4 : (a 4 : ℤ) = p 3 * q 3 := den0 3 (by omega)
  rw [hp3, hq3] at c4
  have c5 : (a 5 : ℤ) = 2 * (p 4 * q 4) := den1 4 (by omega)
  rw [hp4, hq4] at c5
  have c6 : (a 6 : ℤ) = 2 * (p 5 * q 5) := den1 5 (by omega)
  rw [hp5, hq5] at c6
  have c7 : (a 7 : ℤ) = p 6 * q 6 := den0 6 (by omega)
  rw [hp6, hq6] at c7
  have c8 : (a 8 : ℤ) = 2 * (p 7 * q 7) := den1 7 (by omega)
  rw [hp7, hq7] at c8
  have c9 : (a 9 : ℤ) = 2 * (p 8 * q 8) := den1 8 (by omega)
  rw [hp8, hq8] at c9
  have c10 : (a 10 : ℤ) = p 9 * q 9 := den0 9 (by omega)
  rw [hp9, hq9] at c10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The conjectured recurrence. -/
theorem recurrence (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = 101 * a (n - 3) + 101 * a (n - 6) - a (n - 9) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  rw [show k + 10 - 3 = k + 6 + 1 by omega, show k + 10 - 6 = k + 3 + 1 by omega,
    show k + 10 - 9 = k + 1 by omega, show k + 10 = k + 9 + 1 by omega]
  have hp9 : p (k + 9) = 10 * p (k + 6) + p (k + 3) := p_six (k + 3)
  have hq9 : q (k + 9) = 10 * q (k + 6) + q (k + 3) := q_six (k + 3)
  have hp0 : p k = p (k + 6) - 10 * p (k + 3) := by linarith [p_six k]
  have hq0 : q k = q (k + 6) - 10 * q (k + 3) := by linarith [q_six k]
  have key : p (k + 9) * q (k + 9) =
      101 * (p (k + 6) * q (k + 6)) + 101 * (p (k + 3) * q (k + 3)) - p k * q k := by
    rw [hp9, hq9, hp0, hq0]
    ring
  by_cases h : k % 3 = 0
  · rw [den0 (k + 9) (by omega), den0 (k + 6) (by omega), den0 (k + 3) (by omega), den0 k h]
    linarith
  · rw [den1 (k + 9) (by omega), den1 (k + 6) (by omega), den1 (k + 3) (by omega), den1 k h]
    linarith

end OMA.A195571

theorem OMA.solution : type_of% @OMA.S_oeis_a195571.main :=
  fun n hn => OMA.A195571.recurrence n hn
