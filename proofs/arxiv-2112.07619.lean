import OMAStatements.S_arxiv_2112_07619

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply,
      OMA.S_arxiv_2112_07619.A, Fin.succAbove]
    ring
  have aux : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : 2 < Real.sqrt 5 := by nlinarith
  have hs3 : Real.sqrt 5 < 3 := by nlinarith
  have hφ : OMA.S_arxiv_2112_07619.φ = (1 + Real.sqrt 5) / 2 := rfl
  set s := Real.sqrt 5 with hs
  set p := OMA.S_arxiv_2112_07619.φ with hp
  have hp1 : 1 < p := by rw [hφ]; linarith
  have ht : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hlam : OMA.S_arxiv_2112_07619.lam = p + Real.sqrt p := rfl
  set t := Real.sqrt p with htd
  have ht1 : 1 < t := by nlinarith
  have htp : t < p := by nlinarith
  set l := OMA.S_arxiv_2112_07619.lam with hl
  have hq : l ^ 2 - (1 + s) * l + 1 = 0 := by
    rw [hlam, hφ] at *
    nlinarith
  refine ⟨?_, ?_⟩
  · have : l ^ 4 - 2 * l ^ 3 - 2 * l ^ 2 - 2 * l + 1 =
        (l ^ 2 - (1 + s) * l + 1) * (l ^ 2 - (1 - s) * l + 1) + (s ^ 2 - 5) * l ^ 2 := by ring
    rw [this, hq, h5]; ring
  · intro z hz
    obtain ⟨x, y⟩ := z
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [pow_succ] at hre him
    have hA : (x ^ 2 - y ^ 2 - (1 + s) * x + 1) * (x ^ 2 - y ^ 2 - (1 - s) * x + 1)
        - (2 * x * y - (1 + s) * y) * (2 * x * y - (1 - s) * y) = 0 := by
      linear_combination hre - (x ^ 2 - y ^ 2) * h5
    have hB : (x ^ 2 - y ^ 2 - (1 + s) * x + 1) * (2 * x * y - (1 - s) * y)
        + (x ^ 2 - y ^ 2 - (1 - s) * x + 1) * (2 * x * y - (1 + s) * y) = 0 := by
      linear_combination him - (2 * x * y) * h5
    have key : ((x ^ 2 - y ^ 2 - (1 + s) * x + 1) ^ 2 + (2 * x * y - (1 + s) * y) ^ 2) *
        ((x ^ 2 - y ^ 2 - (1 - s) * x + 1) ^ 2 + (2 * x * y - (1 - s) * y) ^ 2) = 0 := by
      linear_combination
        ((x ^ 2 - y ^ 2 - (1 + s) * x + 1) * (x ^ 2 - y ^ 2 - (1 - s) * x + 1)
        - (2 * x * y - (1 + s) * y) * (2 * x * y - (1 - s) * y)) * hA +
        ((x ^ 2 - y ^ 2 - (1 + s) * x + 1) * (2 * x * y - (1 - s) * y)
        + (x ^ 2 - y ^ 2 - (1 - s) * x + 1) * (2 * x * y - (1 + s) * y)) * hB
    clear hre him hA hB
    have hl0 : 0 < l := by rw [hlam]; linarith
    have hl1 : 1 < l := by rw [hlam]; linarith
    have goal : x ^ 2 + y ^ 2 ≤ l ^ 2 → ‖(⟨x, y⟩ : ℂ)‖ ≤ l := by
      intro h
      rw [Complex.norm_def, Complex.normSq_mk]
      calc Real.sqrt (x * x + y * y) ≤ Real.sqrt (l ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = l := Real.sqrt_sq hl0.le
    apply goal
    have hl2 : 1 ≤ l ^ 2 := by nlinarith
    rcases mul_eq_zero.mp key with h | h
    · obtain ⟨hP, hQ'⟩ := aux _ _ h
      have hQ : (2 * x - (1 + s)) * y = 0 := by linear_combination hQ'
      rcases mul_eq_zero.mp hQ with h1 | h1
      · have : x ^ 2 + y ^ 2 = 1 := by linear_combination (-1) * hP + x * h1
        linarith
      · subst h1
        have : (x - l) * (x + l - (1 + s)) = 0 := by linear_combination hP - hq
        rcases mul_eq_zero.mp this with h2 | h2
        · have : x = l := by linarith
          subst this; simp
        · have hx : x = p - t := by rw [hlam, hφ] at h2; rw [hφ]; linarith
          have hx0 : 0 < x := by linarith
          have hxl : x < l := by rw [hlam]; linarith
          have h3 : x ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hx0.le hxl.le 2
          linarith
    · obtain ⟨hP, hQ'⟩ := aux _ _ h
      have hQ : (2 * x - (1 - s)) * y = 0 := by linear_combination hQ'
      rcases mul_eq_zero.mp hQ with h1 | h1
      · have : x ^ 2 + y ^ 2 = 1 := by linear_combination (-1) * hP + x * h1
        linarith
      · subst h1
        have : (2 * x - (1 - s)) ^ 2 + (2 * s - 2) = 0 := by linear_combination 4 * hP + h5
        nlinarith [sq_nonneg (2 * x - (1 - s))]
