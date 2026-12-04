import OMAStatements.S_mo_223775

namespace OMA.S_mo_223775.Aux

open OMA.S_mo_223775

/-- Hadamard bound for a 3x3 determinant, written out in coordinates. -/
lemma poly (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) :
    (u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) := by
  nlinarith [sq_nonneg (u0 * (v2 * w0 - v0 * w2) - u1 * (v1 * w2 - v2 * w1)),
    sq_nonneg (u0 * (v0 * w1 - v1 * w0) - u2 * (v1 * w2 - v2 * w1)),
    sq_nonneg (u1 * (v0 * w1 - v1 * w0) - u2 * (v2 * w0 - v0 * w2)),
    mul_nonneg (add_nonneg (add_nonneg (sq_nonneg u0) (sq_nonneg u1)) (sq_nonneg u2))
      (sq_nonneg (v0 * w0 + v1 * w1 + v2 * w2))]

lemma len_sq (x : Fin 3 → ℝ) : len x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma len_nonneg (x : Fin 3 → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

lemma det_expand (u v w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![u, v, w]) =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.det_fin_three]
  ring

lemma core (u v w : Fin 3 → ℝ) (h : len u + len v + len w = 1) :
    |Matrix.det (Matrix.of ![u, v, w])| ≤ 1 / 27 := by
  have ha := len_nonneg u
  have hb := len_nonneg v
  have hc := len_nonneg w
  have hsq : (Matrix.det (Matrix.of ![u, v, w])) ^ 2 ≤ (len u * len v * len w) ^ 2 := by
    rw [det_expand, mul_pow, mul_pow, len_sq, len_sq, len_sq]
    exact poly _ _ _ _ _ _ _ _ _
  have habc : 0 ≤ len u * len v * len w := mul_nonneg (mul_nonneg ha hb) hc
  have habs : |Matrix.det (Matrix.of ![u, v, w])| ≤ len u * len v * len w := by
    have h' := sq_le_sq.mp hsq
    rwa [abs_of_nonneg habc] at h'
  have hS : (len u + len v + len w) ^ 3 = 1 := by rw [h]; norm_num
  have hS0 : 0 ≤ len u + len v + len w := by rw [h]; norm_num
  have amgm : len u * len v * len w ≤ 1 / 27 := by
    nlinarith [mul_nonneg ha (sq_nonneg (len v - len w)),
      mul_nonneg hb (sq_nonneg (len u - len w)),
      mul_nonneg hc (sq_nonneg (len u - len v)),
      mul_nonneg hS0 (sq_nonneg (len u - len v)),
      mul_nonneg hS0 (sq_nonneg (len v - len w)),
      mul_nonneg hS0 (sq_nonneg (len u - len w))]
  linarith

lemma len_third (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = (1 / 3) ^ 2) :
    len x = 1 / 3 := by
  rw [len, hx, Real.sqrt_sq (by norm_num)]

end OMA.S_mo_223775.Aux

theorem OMA.solution : type_of% @OMA.S_mo_223775.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D h
    have e : Matrix.det (Matrix.of ![B - A, C - A, D - A]) =
        Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
      rw [OMA.S_mo_223775.Aux.det_expand, OMA.S_mo_223775.Aux.det_expand]
      simp only [Pi.sub_apply]
      ring
    rw [e]
    have := OMA.S_mo_223775.Aux.core _ _ _ h
    linarith
  · refine ⟨0, ![1 / 3, 0, 0], ![1 / 3, 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ?_, ?_⟩
    · rw [OMA.S_mo_223775.Aux.len_third _ (by simp), OMA.S_mo_223775.Aux.len_third _ (by simp),
        OMA.S_mo_223775.Aux.len_third _ (by simp)]
      norm_num
    · rw [OMA.S_mo_223775.Aux.det_expand]
      simp
      norm_num
  · intro O A B C h
    have := OMA.S_mo_223775.Aux.core _ _ _ h
    linarith
  · refine ⟨0, ![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 3], ?_, ?_⟩
    · rw [OMA.S_mo_223775.Aux.len_third _ (by simp), OMA.S_mo_223775.Aux.len_third _ (by simp),
        OMA.S_mo_223775.Aux.len_third _ (by simp)]
      norm_num
    · rw [OMA.S_mo_223775.Aux.det_expand]
      simp
      norm_num
