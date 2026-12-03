import OMAStatements.S_mo_223775

private lemma det_sub_rows (u v w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![u, u + v, u + v + w]) = Matrix.det (Matrix.of ![u, v, w]) := by
  simp [Matrix.det_fin_three]
  ring

private lemma det_sq_le_prod_sq (u v w : Fin 3 → ℝ) :
    (Matrix.det (Matrix.of ![u, v, w])) ^ 2 ≤
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
  simp [Matrix.det_fin_three]
  have hcross :
      (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0)) ^ 2 ≤
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) *
        ((v 1 * w 2 - v 2 * w 1) ^ 2 + (v 2 * w 0 - v 0 * w 2) ^ 2 + (v 0 * w 1 - v 1 * w 0) ^ 2) := by
    nlinarith [
      sq_nonneg (u 0 * (v 2 * w 0 - v 0 * w 2) - u 1 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 0 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 1 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 2 * w 0 - v 0 * w 2))]
  have hlag :
      (v 1 * w 2 - v 2 * w 1) ^ 2 + (v 2 * w 0 - v 0 * w 2) ^ 2 + (v 0 * w 1 - v 1 * w 0) ^ 2 ≤
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]
  have hu : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlag hu
  have hrew : u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
      u 2 * v 0 * w 1 - u 2 * v 1 * w 0 =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by ring
  rw [hrew]
  linarith

private lemma abs_det_le_prod_len (u v w : Fin 3 → ℝ) :
    |Matrix.det (Matrix.of ![u, v, w])| ≤
      OMA.S_mo_223775.len u * OMA.S_mo_223775.len v * OMA.S_mo_223775.len w := by
  unfold OMA.S_mo_223775.len
  have hprod_nn : 0 ≤ Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) *
      Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    positivity
  have hsq : |Matrix.det (Matrix.of ![u, v, w])| ^ 2 ≤
      (Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) *
        Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
        Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact det_sq_le_prod_sq u v w
  nlinarith [abs_nonneg (Matrix.det (Matrix.of ![u, v, w]))]

private lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) : a * b * c ≤ 1 / 27 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b + 7 * c) + (b - c) ^ 2 * (b + c + 7 * a) +
      (c - a) ^ 2 * (c + a + 7 * b) := by positivity
  have h2 : (a + b + c) ^ 3 - 27 * (a * b * c) =
      ((a - b) ^ 2 * (a + b + 7 * c) + (b - c) ^ 2 * (b + c + 7 * a) +
        (c - a) ^ 2 * (c + a + 7 * b)) / 2 := by ring
  rw [hsum] at h2
  linarith

private lemma len_nonneg (x : Fin 3 → ℝ) : 0 ≤ OMA.S_mo_223775.len x :=
  Real.sqrt_nonneg _

theorem OMA.solution : type_of% @OMA.S_mo_223775.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D hsum
    have hdet : Matrix.det (Matrix.of ![B - A, C - A, D - A]) =
        Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      have h1 : C - A = (B - A) + (C - B) := by abel
      have h2 : D - A = (B - A) + (C - B) + (D - C) := by abel
      rw [h1, h2]
      exact det_sub_rows (B - A) (C - B) (D - C)
    rw [hdet]
    have hle := abs_det_le_prod_len (B - A) (C - B) (D - C)
    have ham := am_gm_three (len_nonneg (B - A)) (len_nonneg (C - B)) (len_nonneg (D - C)) hsum
    linarith
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![1 / 3, 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ?_, ?_⟩
    · simp [OMA.S_mo_223775.len]; norm_num
    · simp [Matrix.det_fin_three]; norm_num
  · intro O A B C hsum
    have hle := abs_det_le_prod_len (A - O) (B - O) (C - O)
    have ham := am_gm_three (len_nonneg (A - O)) (len_nonneg (B - O)) (len_nonneg (C - O)) hsum
    linarith
  · refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 3], ?_, ?_⟩
    · simp [OMA.S_mo_223775.len]; norm_num
    · simp [Matrix.det_fin_three]; norm_num
