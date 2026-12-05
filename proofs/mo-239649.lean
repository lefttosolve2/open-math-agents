import OMAStatements.S_mo_239649
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hg2 : Complex.normSq g ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  have hgpos : 0 < Complex.normSq g := lt_of_le_of_ne (Complex.normSq_nonneg g) (Ne.symm hg2)
  have h1 : Complex.normSq f + Complex.normSq g ≠ 0 := by linarith [Complex.normSq_nonneg f]
  have h2 : 1 + Complex.normSq z ≠ 0 := by linarith [Complex.normSq_nonneg z]
  rw [show f / g - z = (f - z * g) / g by field_simp, Complex.normSq_div, Complex.normSq_div]
  have d1 : (1 + Complex.normSq f / Complex.normSq g) * (1 + Complex.normSq z) ≠ 0 := by
    refine mul_ne_zero (ne_of_gt ?_) h2
    have := div_nonneg (Complex.normSq_nonneg f) (Complex.normSq_nonneg g); linarith
  rw [div_eq_div_iff d1 (mul_ne_zero h1 h2)]
  field_simp
  ring
