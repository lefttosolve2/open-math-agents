import OMAStatements.S_mo_257399
import Mathlib

-- Credit: @cjchaffin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hq : -Complex.I / Complex.exp (↑(Real.pi / 4) * Complex.I) =
      Complex.exp (↑(-(3 * Real.pi / 4)) * Complex.I) := by
    rw [div_eq_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
    rw [show (↑(-(3 * Real.pi / 4)) * Complex.I + ↑(Real.pi / 4) * Complex.I : ℂ) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
    simp
  have harg : Complex.arg (Complex.exp (↑(-(3 * Real.pi / 4)) * Complex.I)) = -(3 * Real.pi / 4) := by
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  simp only [OMA.S_mo_257399.e] at h
  have h2 : Complex.exp (↑Real.pi / 4 * Complex.I) = Complex.exp (↑(Real.pi / 4) * Complex.I) := by push_cast; ring_nf
  rw [h2, hq, harg, abs_neg, abs_of_pos (by positivity)] at h
  have hp := Real.pi_pos
  field_simp at h
  nlinarith [Real.pi_gt_three]
