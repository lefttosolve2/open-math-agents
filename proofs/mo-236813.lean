import OMAStatements.S_mo_236813
open OMA.S_mo_236813
namespace OMAAux_S_mo_236813

theorem main_aux : ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
  deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
    = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) ∧
  |deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)|
    ≤ 1 / ((n : ℝ) * ε ^ 2)  := by
  intro n ε hn he
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) * ε with hx
  have x0 : 0 < x := mul_pos n0 he
  have d1 : ∀ y : ℝ, y ≠ 0 → deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) y = ((n : ℝ) - 1) * y⁻¹ - 1 := by
    intro y hy
    exact (((Real.hasDerivAt_log hy).const_mul _).sub (hasDerivAt_id y)).deriv
  have d2 : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) x = -((n : ℝ) - 1) / x ^ 2 := by
    have ev : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds x] fun y => ((n : ℝ) - 1) * y⁻¹ - 1 := by
      filter_upwards [isOpen_ne.mem_nhds x0.ne'] with y hy
      exact d1 y hy
    rw [ev.deriv_eq]
    have h := (((hasDerivAt_inv x0.ne').const_mul ((n : ℝ) - 1)).sub_const 1).deriv
    rw [h]
    field_simp
  refine ⟨d2, ?_⟩
  rw [d2, abs_div, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1), abs_of_pos (pow_pos x0 2),
    div_le_div_iff₀ (pow_pos x0 2) (mul_pos n0 (pow_pos he 2)), one_mul, hx]
  nlinarith [mul_pos n0 (pow_pos he 2)]
end OMAAux_S_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by exact @OMAAux_S_mo_236813.main_aux
