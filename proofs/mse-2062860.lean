import OMAStatements.S_mse_2062860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2062860.main := by
  intro a b c d h
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => a * y + b / 2 * y ^ 2 + c / 3 * y ^ 3 + d / 4 * y ^ 4)
      (a + b * x + c * x ^ 2 + d * x ^ 3) x := by
    intro x
    have h1 := ((((hasDerivAt_id' x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c / 3))).add ((hasDerivAt_pow 4 x).const_mul (d / 4))
    exact h1.congr_deriv (by first | (norm_num; done) | (norm_num; ring))
  have hc : ContinuousOn (fun y : ℝ => a * y + b / 2 * y ^ 2 + c / 3 * y ^ 3 + d / 4 * y ^ 4) (Set.Icc 0 1) :=
    fun x _ => (hderiv x).continuousAt.continuousWithinAt
  have hF01 : (fun y : ℝ => a * y + b / 2 * y ^ 2 + c / 3 * y ^ 3 + d / 4 * y ^ 4) 0 =
      (fun y : ℝ => a * y + b / 2 * y ^ 2 + c / 3 * y ^ 3 + d / 4 * y ^ 4) 1 := by
    simp only
    linarith
  obtain ⟨x0, hx0, hx0'⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 1) hc hF01 (fun x _ => hderiv x)
  exact ⟨x0, hx0, hx0'⟩
