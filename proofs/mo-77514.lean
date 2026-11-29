import OMAStatements.S_mo_77514
import Mathlib

namespace MO77514Aux

theorem sinval (k : ℤ) : Real.sin ((4 * (k : ℝ) + 1) * (Real.pi / 2)) = 1 := by
  have : (4 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + ((2 * k : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [this, Real.sin_add_int_mul_pi]
  have : ((-1 : ℝ) ^ (2 * k)) = 1 := by
    rw [zpow_mul]; norm_num
  rw [Real.sin_pi_div_two]; simpa using this

theorem cosval (k : ℤ) : Real.cos ((4 * (k : ℝ) + 1) * (Real.pi / 2)) = 0 := by
  have : (4 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + ((2 * k : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [this, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]; simp

end MO77514Aux

open OMA.S_mo_77514 in
theorem OMA.solution : type_of% @OMA.S_mo_77514.main := by
  intro k
  have hm : (4 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have : (4 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  refine ⟨fun y => Real.cos ((4 * (k : ℝ) + 1) * y), ⟨0, ⟨le_refl _, by positivity⟩, by simp⟩, ?_⟩
  intro x hx
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hm]
  simp only [integral_cos, mul_zero, Real.sin_zero, sub_zero]
  have e : Real.sin ((4 * (k : ℝ) + 1) * (Real.pi / 2 - x)) = Real.cos ((4 * (k : ℝ) + 1) * x) := by
    rw [mul_sub, Real.sin_sub, MO77514Aux.sinval, MO77514Aux.cosval]; ring
  rw [e]
  simp only [smul_eq_mul]
  field_simp
