import OMAStatements.S_oeis_a334995


namespace OMA.P_oeis_a334995

open OMA.S_oeis_a334995 Real

lemma geo11 (r : ℝ) (hr : r ^ 2 = 11 * r + 1) (m : ℕ) :
    r ^ (m + 8) = 10 * r ^ (m + 7) + 31 * r ^ (m + 6) - 190 * r ^ (m + 5) - 236 * r ^ (m + 4)
      + 190 * r ^ (m + 3) + 31 * r ^ (m + 2) - 10 * r ^ (m + 1) - r ^ m := by
  linear_combination r ^ m * (-1 + r + 19 * r ^ 2 - 18 * r ^ 3 - 19 * r ^ 4 + r ^ 5 + r ^ 6) * hr

lemma geom4 (r : ℝ) (hr : r ^ 2 = -4 * r + 1) (m : ℕ) :
    r ^ (m + 8) = 10 * r ^ (m + 7) + 31 * r ^ (m + 6) - 190 * r ^ (m + 5) - 236 * r ^ (m + 4)
      + 190 * r ^ (m + 3) + 31 * r ^ (m + 2) - 10 * r ^ (m + 1) - r ^ m := by
  linear_combination r ^ m * (-1 - 14 * r - 26 * r ^ 2 + 72 * r ^ 3 + 26 * r ^ 4 - 14 * r ^ 5
    + r ^ 6) * hr

lemma geo4 (r : ℝ) (hr : r ^ 2 = 4 * r + 1) (m : ℕ) :
    r ^ (m + 8) = 10 * r ^ (m + 7) + 31 * r ^ (m + 6) - 190 * r ^ (m + 5) - 236 * r ^ (m + 4)
      + 190 * r ^ (m + 3) + 31 * r ^ (m + 2) - 10 * r ^ (m + 1) - r ^ m := by
  linear_combination r ^ m * (-1 - 6 * r + 54 * r ^ 2 - 32 * r ^ 3 - 54 * r ^ 4 - 6 * r ^ 5
    + r ^ 6) * hr

lemma geom1 (r : ℝ) (hr : r ^ 2 = -1 * r + 1) (m : ℕ) :
    r ^ (m + 8) = 10 * r ^ (m + 7) + 31 * r ^ (m + 6) - 190 * r ^ (m + 5) - 236 * r ^ (m + 4)
      + 190 * r ^ (m + 3) + 31 * r ^ (m + 2) - 10 * r ^ (m + 1) - r ^ m := by
  linear_combination r ^ m * (-1 - 11 * r + 19 * r ^ 2 + 198 * r ^ 3 - 19 * r ^ 4 - 11 * r ^ 5
    + r ^ 6) * hr

lemma root5 (x : ℝ) (hx : x ^ 2 = x + 1) : (x ^ 5) ^ 2 = 11 * x ^ 5 + 1 := by
  linear_combination (x ^ 8 + x ^ 7 + 2 * x ^ 6 + 3 * x ^ 5 + 5 * x ^ 4 - 3 * x ^ 3 + 2 * x ^ 2
    - x + 1) * hx

lemma root3 (x : ℝ) (hx : x ^ 2 = x + 1) : (x ^ 3) ^ 2 = 4 * x ^ 3 + 1 := by
  linear_combination (x ^ 4 + x ^ 3 + 2 * x ^ 2 - x + 1) * hx

/-- The closed form, times five. -/
noncomputable def E (m : ℕ) : ℝ :=
  (goldenRatio ^ 5) ^ m + (goldenConj ^ 5) ^ m - ((-goldenRatio ^ 3) ^ m + (-goldenConj ^ 3) ^ m)
    - 2 * ((goldenRatio ^ 3) ^ m + (goldenConj ^ 3) ^ m)
    + 2 * ((-goldenRatio) ^ m + (-goldenConj) ^ m)

lemma E_rec (m : ℕ) :
    E (m + 8) = 10 * E (m + 7) + 31 * E (m + 6) - 190 * E (m + 5) - 236 * E (m + 4)
      + 190 * E (m + 3) + 31 * E (m + 2) - 10 * E (m + 1) - E m := by
  have hφ := goldenRatio_sq
  have hψ := goldenConj_sq
  have h1 := geo11 _ (root5 _ hφ) m
  have h2 := geo11 _ (root5 _ hψ) m
  have h3 := geom4 (-goldenRatio ^ 3) (by have := root3 _ hφ; linear_combination this) m
  have h4 := geom4 (-goldenConj ^ 3) (by have := root3 _ hψ; linear_combination this) m
  have h5 := geo4 _ (root3 _ hφ) m
  have h6 := geo4 _ (root3 _ hψ) m
  have h7 := geom1 (-goldenRatio) (by linear_combination hφ) m
  have h8 := geom1 (-goldenConj) (by linear_combination hψ) m
  simp only [E]
  linear_combination h1 + h2 - h3 - h4 - 2 * h5 - 2 * h6 + 2 * h7 + 2 * h8

lemma E_XY (n : ℕ) : E n = (goldenRatio ^ n) ^ 5 + (goldenConj ^ n) ^ 5
    - (goldenRatio ^ n * goldenConj ^ n) * ((goldenRatio ^ n) ^ 3 + (goldenConj ^ n) ^ 3)
    - 2 * ((goldenRatio ^ n) ^ 3 + (goldenConj ^ n) ^ 3)
    + 2 * (goldenRatio ^ n * goldenConj ^ n) * (goldenRatio ^ n + goldenConj ^ n) := by
  have hpow : ∀ (x : ℝ) (k : ℕ), (x ^ k) ^ n = (x ^ n) ^ k := fun x k => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hneg : ∀ (x : ℝ), (-x) ^ n = (goldenRatio ^ n * goldenConj ^ n) * x ^ n := fun x => by
    rw [neg_pow, ← goldenRatio_mul_goldenConj, mul_pow]
  unfold E
  rw [hneg, hneg, hneg, hneg, hpow goldenRatio 5, hpow goldenConj 5, hpow goldenRatio 3,
    hpow goldenConj 3]
  ring

/-- The signed determinant. -/
def det (n : ℕ) : ℤ :=
  (F (n + 2 * n) - F n) * (F (n + 5 * n) - F (n + n)) -
    (F (n + 4 * n) - F n) * (F (n + 3 * n) - F (n + n))

lemma a_eq (n : ℕ) : (a n : ℝ) = |(det n : ℝ)| := by
  simp only [a, twiceArea, det]
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma five_det (n : ℕ) : 5 * (det n : ℝ) =
    (goldenRatio ^ n * goldenConj ^ n) * E n := by
  set X := goldenRatio ^ n with hX
  set Y := goldenConj ^ n with hY
  set t : ℝ := 1 / √5 with ht
  have ht2 : 5 * t ^ 2 = 1 := by
    rw [ht, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hF : ∀ k : ℕ, ((F (k * n) : ℤ) : ℝ) = (X ^ k - Y ^ k) * t := by
    intro k
    simp only [F, Int.cast_natCast, coe_fib_eq, hX, hY, ht, ← pow_mul, mul_comm n k]
    ring
  have hXY : X * Y = (-1) ^ n := by
    rw [hX, hY, ← mul_pow, goldenRatio_mul_goldenConj]
  have h2 : (X * Y) ^ 2 = 1 := by
    rw [hXY, ← pow_mul, mul_comm, pow_mul]
    simp
  have hE : E n = X ^ 5 + Y ^ 5 - (X * Y) * (X ^ 3 + Y ^ 3) - 2 * (X ^ 3 + Y ^ 3)
      + 2 * (X * Y) * (X + Y) := E_XY n
  have e1 : n + n = 2 * n := by ring
  have e2 : n + 2 * n = 3 * n := by ring
  have e3 : n + 3 * n = 4 * n := by ring
  have e4 : n + 4 * n = 5 * n := by ring
  have e5 : n + 5 * n = 6 * n := by ring
  have hF1 : ((F n : ℤ) : ℝ) = (X ^ 1 - Y ^ 1) * t := by rw [← hF 1, one_mul]
  simp only [det, e1, e2, e3, e4, e5]
  push_cast
  rw [hF 2, hF 3, hF 4, hF 5, hF 6, hF1, hE]
  linear_combination ((X ^ 3 - Y ^ 3 - (X - Y)) * (X ^ 6 - Y ^ 6 - (X ^ 2 - Y ^ 2)) -
    (X ^ 5 - Y ^ 5 - (X - Y)) * (X ^ 4 - Y ^ 4 - (X ^ 2 - Y ^ 2))) * ht2 +
    (X ^ 2 * Y ^ 3 + X ^ 3 * Y ^ 2 - X * Y ^ 4 - X ^ 4 * Y) * h2

lemma E_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ E n := by
  have hs : goldenRatio + goldenConj = 1 := goldenRatio_add_goldenConj
  have hp : goldenRatio * goldenConj = -1 := goldenRatio_mul_goldenConj
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have hψ : goldenConj = 1 - goldenRatio := by linarith
    have hφ := goldenRatio_sq
    simp only [E, pow_one]
    rw [hψ]
    have h5 : goldenRatio ^ 5 + (1 - goldenRatio) ^ 5 - (-goldenRatio ^ 3 + -(1 - goldenRatio) ^ 3)
        - 2 * (goldenRatio ^ 3 + (1 - goldenRatio) ^ 3) + 2 * (-goldenRatio + -(1 - goldenRatio))
        = 5 := by
      linear_combination (5 * goldenRatio ^ 2 - 5 * goldenRatio + 7) * hφ
    linarith
  · set X := goldenRatio ^ n with hX
    set Y := goldenConj ^ n with hY
    have hXY : X * Y = (-1) ^ n := by
      rw [hX, hY, ← mul_pow, hp]
    have hE : E n = X ^ 5 + Y ^ 5 - (X * Y) * (X ^ 3 + Y ^ 3) - 2 * (X ^ 3 + Y ^ 3)
        + 2 * (X * Y) * (X + Y) := E_XY n
    have hY1 : |Y| ≤ 1 := by
      rw [hY, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨neg_one_lt_goldenConj.le,
        (goldenConj_neg.trans zero_lt_one).le⟩)
    have hYb := abs_le.mp hY1
    have hY3 := abs_le.mp (show |Y ^ 3| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hY1)
    have hY5 := abs_le.mp (show |Y ^ 5| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hY1)
    have hφ16 : (1.6 : ℝ) ≤ goldenRatio := by
      rw [goldenRatio]
      have : (2.2 : ℝ) ≤ √5 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hX26 : (2.56 : ℝ) ≤ X := by
      have h2 : goldenRatio ^ 2 ≤ X := pow_le_pow_right₀ one_lt_goldenRatio.le h
      nlinarith
    have hA : X ^ 2 ≥ 6.5 := by nlinarith
    have hB : X ^ 3 ≥ 16 := by nlinarith
    have hD : X ^ 3 * (X ^ 2 - 3) ≥ 16 * 3.5 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hA)]
    have hC : X ^ 5 = X ^ 3 * (X ^ 2 - 3) + 3 * X ^ 3 := by ring
    rw [hE, hXY]
    rcases neg_one_pow_eq_or ℝ n with hσ | hσ <;> rw [hσ]
    · nlinarith
    · nlinarith

lemma five_a (n : ℕ) (hn : 1 ≤ n) : 5 * (a n : ℝ) = E n := by
  rw [a_eq]
  have h := five_det n
  have hσ : |goldenRatio ^ n * goldenConj ^ n| = 1 := by
    rw [← mul_pow, goldenRatio_mul_goldenConj, abs_pow, abs_neg, abs_one, one_pow]
  calc 5 * |(det n : ℝ)| = |5 * (det n : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    _ = |goldenRatio ^ n * goldenConj ^ n| * |E n| := by rw [h, abs_mul]
    _ = E n := by rw [hσ, one_mul, abs_of_nonneg (E_nonneg n hn)]

theorem key : ∀ n : ℕ, 9 ≤ n →
    (a n : ℤ) = 10 * a (n - 1) + 31 * a (n - 2) - 190 * a (n - 3) - 236 * a (n - 4)
      + 190 * a (n - 5) + 31 * a (n - 6) - 10 * a (n - 7) - a (n - 8) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
    show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
  have key : 5 * (a (m + 8) : ℝ) = 5 * (10 * (a (m + 7) : ℝ) + 31 * a (m + 6) - 190 * a (m + 5)
      - 236 * a (m + 4) + 190 * a (m + 3) + 31 * a (m + 2) - 10 * a (m + 1) - a m) := by
    have := E_rec m
    have e8 := five_a (m + 8) (by omega)
    have e7 := five_a (m + 7) (by omega)
    have e6 := five_a (m + 6) (by omega)
    have e5 := five_a (m + 5) (by omega)
    have e4 := five_a (m + 4) (by omega)
    have e3 := five_a (m + 3) (by omega)
    have e2 := five_a (m + 2) (by omega)
    have e1 := five_a (m + 1) (by omega)
    have e0 := five_a m hm
    linarith
  have key' := mul_left_cancel₀ (by norm_num : (5 : ℝ) ≠ 0) key
  exact_mod_cast key'

end OMA.P_oeis_a334995

theorem OMA.solution : type_of% @OMA.S_oeis_a334995.main := OMA.P_oeis_a334995.key
