import OMAStatements.S_mo_257399

-- Problem: the worked example e(exp(iπ/4), -i) = 3π/4 (MathOverflow 257399)
-- Disproof: -i / exp(iπ/4) = exp(-3πi/4), whose argument is -3π/4, so e = (3π/4)/(2π) = 3/8,
-- and 3/8 = 3π/4 would force π = 1/2.

open Complex OMA.S_mo_257399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hq : (-I : ℂ) / exp (Real.pi / 4 * I) = exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * I) := by
    have h1 : (-I : ℂ) = exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    rw [h1, ← exp_sub]
    congr 1
    push_cast
    ring
  have harg : arg ((-I : ℂ) / exp (Real.pi / 4 * I)) = -(3 * Real.pi / 4) := by
    rw [hq, exp_mul_I, arg_cos_add_sin_mul_I]
    constructor <;> linarith [Real.pi_pos]
  unfold e at h
  rw [harg, abs_neg, abs_of_pos (by positivity)] at h
  have hpi := Real.pi_pos
  field_simp at h
  nlinarith [Real.two_le_pi]
