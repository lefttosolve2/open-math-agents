import OMAStatements.S_mo_236813

open Filter Set
open scoped Topology

/-! Second log-density derivative in the exponential example of velut luna.
The canonical calculation was stated by Genbox. -/
theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hx : 0 < (n : ℝ) * ε := mul_pos hn0 hε
  have heq : (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E))
      =ᶠ[𝓝 ((n : ℝ) * ε)] (fun x => ((n : ℝ) - 1) * x⁻¹ - 1) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (((Real.hasDerivAt_log (ne_of_gt hy)).const_mul ((n : ℝ) - 1)).sub
      (hasDerivAt_id y)).deriv
  have hsecond :
      deriv (deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E)) ((n : ℝ) * ε) =
      -((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2) := by
    rw [heq.deriv_eq]
    convert (((hasDerivAt_inv (ne_of_gt hx)).const_mul ((n : ℝ) - 1)).sub_const 1).deriv using 1
    simp only [div_eq_mul_inv, mul_neg, neg_mul]
  refine ⟨hsecond, ?_⟩
  rw [hsecond, neg_div, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hn') (sq_nonneg _))]
  calc
    ((n : ℝ) - 1) / (((n : ℝ) * ε) ^ 2)
        ≤ (n : ℝ) / (((n : ℝ) * ε) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 1 / ((n : ℝ) * ε ^ 2) := by field_simp [ne_of_gt hn0, ne_of_gt hε]
