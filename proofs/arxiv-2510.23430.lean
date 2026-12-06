import OMAStatements.S_arxiv_2510_23430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y hp hp1 hx hxp hy hxy
  refine ⟨fun z hz => ?_, fun m => ?_⟩
  swap
  · unfold OMA.S_arxiv_2510_23430.coeff
    exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hy m)) (pow_nonneg (by linarith) _)
  · have h1y : (1:ℂ) + y ≠ 0 := by
      rw [show ((1:ℂ) + y) = ((1 + y : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (show (1:ℝ) + y ≠ 0 by linarith)
    have hn1y : ‖((1:ℂ) + y)‖ = 1 + y := by
      rw [show ((1:ℂ) + y) = ((1 + y : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hre := Complex.re_le_norm z
    have hden : (1:ℂ) + y - y * z ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      nlinarith
    set r : ℂ := (y:ℂ) * z / (1 + y) with hrdef
    have hr : ‖r‖ < 1 := by
      rw [hrdef, norm_div, norm_mul, hn1y, Complex.norm_real, Real.norm_of_nonneg hy,
        div_lt_one (by linarith)]
      nlinarith [norm_nonneg z]
    have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left ((y - x) * z / (1 + y)^2 : ℂ)
    have key1 : (fun m : ℕ => ((OMA.S_arxiv_2510_23430.coeff x y m : ℝ) : ℂ) * z ^ (m + 1))
        = fun i => (y - x) * z / (1 + y) ^ 2 * r ^ i := by
      funext m
      have hpm : ((1:ℂ) + y) ^ m ≠ 0 := pow_ne_zero _ h1y
      simp only [OMA.S_arxiv_2510_23430.coeff, hrdef]
      push_cast
      rw [div_pow, mul_pow, pow_add, pow_succ]
      field_simp
      ring
    have e1 : (1:ℂ) - y * (z - 1) = 1 + y - y * z := by ring
    have e2 : (1:ℂ) - r = (1 + y - y * z) / (1 + y) := by
      rw [hrdef]; field_simp
    have key2 : ((1:ℂ) - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y)
        = (y - x) * z / (1 + y) ^ 2 * (1 - r)⁻¹ := by
      have hden2 : (1:ℂ) - z * y + y ≠ 0 := by
        intro h; apply hden; linear_combination h
      rw [e1, e2, inv_div, div_sub_div _ _ hden h1y, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hden h1y) (mul_ne_zero (pow_ne_zero 2 h1y) hden)]
      ring
    rw [key1, key2]
    exact hg
