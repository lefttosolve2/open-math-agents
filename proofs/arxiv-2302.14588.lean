import OMAStatements.S_arxiv_2302_14588

namespace OMA.X_arxiv_2302_14588
open OMA.S_arxiv_2302_14588

theorem key (lam M r a b fx fy : ℝ) (hlam : 0 < lam) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hL : |fx - fy| ≤ M * r) (ha : fx < a) (hb : fy < b) :
    r ^ 2 + (a - b) ^ 2 ≤ (1 + 2 * ((lam + 2) * (M + 1))) ^ 2 *
      (r ^ 2 + (fx + (fx - a) / lam - b) ^ 2) := by
  set K := (lam + 2) * (M + 1) with hK
  set s := fx + (fx - a) / lam - b with hs
  have hK0 : 0 ≤ K := by positivity
  have hfy : fx - M * r ≤ fy := by linarith [(abs_le.1 hL).2]
  have h1 : (a - fx) / lam ≤ |s| + M * r := by
    have : (a - fx) / lam = -s + (fx - b) := by rw [hs]; field_simp; ring
    rw [this]; linarith [neg_le_abs s]
  have h2 : a - fx ≤ lam * (|s| + M * r) := by
    have := mul_le_mul_of_nonneg_left h1 hlam.le
    rwa [mul_div_cancel₀ _ hlam.ne'] at this
  have h3 : |a - b| ≤ K * (|s| + r) := by
    have e : a - b = (a - fx) + (a - fx) / lam + s := by rw [hs]; field_simp; ring
    rw [e]
    have hpos : 0 ≤ a - fx := by linarith
    have hpos' : 0 ≤ (a - fx) / lam := by positivity
    calc |(a - fx) + (a - fx) / lam + s| ≤ (a - fx) + (a - fx) / lam + |s| := by
          calc _ ≤ |(a - fx) + (a - fx) / lam| + |s| := abs_add_le _ _
            _ = _ := by rw [abs_of_nonneg (by positivity)]
      _ ≤ lam * (|s| + M * r) + (|s| + M * r) + |s| := by linarith
      _ ≤ K * (|s| + r) := by
          rw [hK]
          have := abs_nonneg s
          nlinarith [mul_nonneg hlam.le (abs_nonneg s), mul_nonneg hlam.le hr, mul_nonneg hM hr,
            mul_nonneg (mul_nonneg hlam.le hM) hr, mul_nonneg hM (abs_nonneg s),
            mul_nonneg (mul_nonneg hlam.le hM) (abs_nonneg s)]
  have h4 : (a - b) ^ 2 ≤ 2 * K ^ 2 * (r ^ 2 + s ^ 2) := by
    have h5 : (a - b) ^ 2 ≤ (K * (|s| + r)) ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h6 : (|s| + r) ^ 2 ≤ 2 * (r ^ 2 + s ^ 2) := by
      nlinarith [sq_nonneg (|s| - r), sq_abs s]
    calc (a - b) ^ 2 ≤ (K * (|s| + r)) ^ 2 := h5
      _ = K ^ 2 * (|s| + r) ^ 2 := by ring
      _ ≤ K ^ 2 * (2 * (r ^ 2 + s ^ 2)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h7 : 0 ≤ r ^ 2 + s ^ 2 := by positivity
  nlinarith [mul_nonneg hK0 h7, mul_nonneg (mul_nonneg hK0 hK0) h7]

end OMA.X_arxiv_2302_14588

open OMA.S_arxiv_2302_14588 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  refine ⟨1 + 2 * ((lam + 2) * ((M : ℝ) + 1)), by positivity, ?_⟩
  intro n f hf x y a b ha hb
  have hL : |f x - f y| ≤ (M : ℝ) * dist x y := by
    have := hf.dist_le_mul x y
    rwa [Real.dist_eq] at this
  have hk := OMA.X_arxiv_2302_14588.key lam M (dist x y) a b (f x) (f y) hlam M.2 dist_nonneg hL ha hb
  unfold separation
  have hC : 0 ≤ 1 + 2 * ((lam + 2) * ((M : ℝ) + 1)) := by positivity
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hk
