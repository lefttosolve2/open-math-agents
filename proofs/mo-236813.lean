import OMAStatements.S_mo_236813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hx0 : (0:ℝ) < (n:ℝ) * ε := mul_pos hnpos hε
  have hc : (0:ℝ) ≤ (n:ℝ) - 1 := by linarith
  have h1 : ∀ E : ℝ, E ≠ 0 →
      deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) E = ((n:ℝ) - 1) * E⁻¹ - 1 := by
    intro E hE
    exact (((Real.hasDerivAt_log hE).const_mul ((n:ℝ) - 1)).sub (hasDerivAt_id' E)).deriv
  have h2 : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n:ℝ) * ε)]
      fun E => ((n:ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx0.ne'] with E hE
    exact h1 E hE
  have h3 : deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε)
      = -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [h2.deriv_eq]
    have h4 := (((hasDerivAt_inv hx0.ne').const_mul ((n:ℝ) - 1)).sub_const 1).deriv
    rw [h4]
    field_simp
  refine ⟨h3, ?_⟩
  rw [h3, abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hnpos.le (sq_nonneg ε)]
