import OMAStatements.S_arxiv_2503_13815
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13815.main := by
  intro a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ ha haτ hτ hsum
  unfold OMA.S_arxiv_2503_13815.b₁
  have hv : v = -(x + y + z + w) := by linarith
  subst hv
  have hs : (19.7 : ℝ) < Real.sqrt 390 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha' : (0.97 : ℝ) < a := by linarith
  have hA : (0.94 : ℝ) < a * τ := by nlinarith
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ 1 - 2 * (a * τ) / 3 := by nlinarith
  have h3 : 0 ≤ 5 * (a * τ) / 3 - 3 / 2 := by linarith
  have h4 : 0 ≤ 2 * (a * τ) - τ := by nlinarith
  have h5 : 0 ≤ 2 * (a * τ) - 1 := by linarith
  have h6 : 0 ≤ a * τ := by linarith
  have e1 := mul_nonneg h1 (sq_nonneg x)
  have e2 := mul_nonneg h2 (sq_nonneg (x - y))
  have e3 := mul_nonneg h3 (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have e4 := mul_nonneg h6 (add_nonneg (add_nonneg (sq_nonneg (z - w))
    (sq_nonneg (w - -(x + y + z + w)))) (sq_nonneg (z - -(x + y + z + w))))
  have e5 := mul_nonneg h4 (add_nonneg (add_nonneg (add_nonneg (sq_nonneg p₂₃)
    (sq_nonneg p₂₄)) (sq_nonneg p₂₅)) (sq_nonneg p₂₆))
  have e6 := mul_nonneg h5 (add_nonneg (add_nonneg (sq_nonneg p₃₄)
    (sq_nonneg p₃₅)) (sq_nonneg p₃₆))
  have e7 := mul_nonneg h6 (add_nonneg (add_nonneg (sq_nonneg p₄₅)
    (sq_nonneg p₄₆)) (sq_nonneg p₅₆))
  linear_combination e1 + (1 / 2 : ℝ) * e2 + e3 + (1 / 3 : ℝ) * e4 + e5 + e6 + 2 * e7
