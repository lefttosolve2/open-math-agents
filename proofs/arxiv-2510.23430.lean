import OMAStatements.S_arxiv_2510_23430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y hp0 hp1 hx1 hxp hy hxy
  have h1y : (0 : ℝ) < 1 + y := by linarith
  have h1yc : (1 + (y : ℂ)) ≠ 0 := by
    have : ((1 + y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1y.ne'
    simpa using this
  constructor
  · intro z hz
    have hyz := mul_le_mul_of_nonneg_left hz hy
    have hne : (1 + (y : ℂ)) - y * z ≠ 0 := by
      intro h
      have h2 : ((1 + y : ℝ) : ℂ) = (y : ℂ) * z := by push_cast; linear_combination h
      have h3 := congrArg norm h2
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos h1y, abs_of_nonneg hy] at h3
      linarith
    have hr : ‖(y : ℂ) * z / (1 + y)‖ < 1 := by
      have e : (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) := by simp
      rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h1y, abs_of_nonneg hy, div_lt_one h1y]
      linarith
    have hs := (hasSum_geometric_of_norm_lt_one hr).mul_left (((y : ℂ) - x) * z / (1 + y) ^ 2)
    have hf : (fun m : ℕ => ((OMA.S_arxiv_2510_23430.coeff x y m : ℝ) : ℂ) * z ^ (m + 1)) =
        fun m : ℕ => ((y : ℂ) - x) * z / (1 + y) ^ 2 * ((y : ℂ) * z / (1 + y)) ^ m := by
      funext m
      unfold OMA.S_arxiv_2510_23430.coeff
      push_cast
      rw [div_pow, mul_pow, pow_add (1 + (y : ℂ)) m 2, pow_succ z m]
      field_simp
    have hv : (1 - (x : ℂ) * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y) =
        ((y : ℂ) - x) * z / (1 + y) ^ 2 * (1 - (y : ℂ) * z / (1 + y))⁻¹ := by
      have e1 : 1 - (y : ℂ) * (z - 1) = 1 + (y : ℂ) - y * z := by ring
      have e2 : 1 - (y : ℂ) * z / (1 + y) = (1 + (y : ℂ) - y * z) / (1 + y) := by
        rw [eq_div_iff h1yc, sub_mul, div_mul_cancel₀ _ h1yc]; ring
      rw [e1, e2, inv_div, div_sub_div _ _ hne h1yc, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hne h1yc) (mul_ne_zero (pow_ne_zero 2 h1yc) hne)]
      ring
    rw [hf, hv]; exact hs
  · intro m
    unfold OMA.S_arxiv_2510_23430.coeff
    have : 0 ≤ y - x := by linarith
    positivity
