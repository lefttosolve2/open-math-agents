import OMAStatements.S_mse_2716290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2716290.main := by
  intro a b c ha hb hc hs
  have key : ∀ t : ℝ, 0 ≤ t → 3 * t ≤ 2 * Real.sqrt t + t ^ 2 := by
    intro t ht
    have hsq := Real.sq_sqrt ht
    have h0 := Real.sqrt_nonneg t
    generalize Real.sqrt t = u at hsq h0 ⊢
    subst hsq
    nlinarith [mul_nonneg (mul_nonneg h0 (sq_nonneg (u - 1))) (by linarith : (0:ℝ) ≤ u + 2)]
  have h1 := key a ha
  have h2 := key b hb
  have h3 := key c hc
  have hsq : (a + b + c) ^ 2 = 9 := by rw [hs]; norm_num
  nlinarith
