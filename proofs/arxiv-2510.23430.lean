import OMAStatements.S_arxiv_2510_23430
import Mathlib

namespace OMA.S_arxiv_2510_23430

lemma solution_aux :
    ∀ p x y : ℝ, 0 ≤ p → p < 1 → -1 ≤ x → x ≤ p / (1 - p) → 0 ≤ y → x ≤ y →
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        HasSum (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1))
          ((1 - x * (z - 1)) / (1 - y * (z - 1)) - (1 + x) / (1 + y))) ∧
      (∀ m : ℕ, 0 ≤ coeff x y m) := by
  intro p x y _ _ _ _ hy hxy
  refine ⟨?_, ?_⟩
  · intro z hz
    have h1y_pos : (0 : ℝ) < 1 + y := by linarith
    have h1y_ne : (1 + (y : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt h1y_pos)
    set r : ℂ := (y : ℂ) * z / (1 + (y : ℂ))
    have hr_norm : ‖r‖ < 1 := by
      simp only [r, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy,
        show (1 + (y : ℂ)) = ((1 + y : ℝ) : ℂ) by push_cast; rfl,
        Real.norm_of_nonneg (le_of_lt h1y_pos)]
      rw [div_lt_one h1y_pos]
      nlinarith
    have hgeom : HasSum (fun m : ℕ => r ^ m) (1 - r)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hr_norm
    set c0 : ℂ := ((y : ℂ) - (x : ℂ)) * z / (1 + (y : ℂ)) ^ 2
    have hscaled : HasSum (fun m : ℕ => c0 * r ^ m) (c0 * (1 - r)⁻¹) :=
      hgeom.mul_left c0
    have hterm : (fun m : ℕ => c0 * r ^ m) = (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1)) := by
      ext m
      simp only [c0, r, coeff, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one, div_pow, mul_pow,
        pow_succ]
      field_simp [h1y_ne]
    have hden_ne : (1 : ℂ) - (y : ℂ) * (z - 1) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      have hzre : z.re ≤ 1 := le_trans (Complex.re_le_norm z) hz
      nlinarith
    have hsum_eq : c0 * (1 - r)⁻¹ =
        (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (1 + (x : ℂ)) / (1 + (y : ℂ)) := by
      have h1r : 1 - r = (1 - (y : ℂ) * (z - 1)) / (1 + (y : ℂ)) := by
        simp only [r]
        field_simp [h1y_ne]
        ring
      rw [h1r, inv_div]
      simp only [c0]
      field_simp [h1y_ne, hden_ne]
      ring
    rwa [hterm, hsum_eq] at hscaled
  · intro m
    unfold coeff
    have hsub : 0 ≤ y - x := by linarith
    have h1y : 0 ≤ 1 + y := by linarith
    positivity

end OMA.S_arxiv_2510_23430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := OMA.S_arxiv_2510_23430.solution_aux
