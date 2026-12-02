import OMAStatements.S_mo_438415
import Mathlib

open Filter Topology

theorem opus43_hu (a b y : ℝ) : HasDerivAt (fun y => (a + y) / (2 * b)) (1 / (2 * b)) y := by
  have := ((hasDerivAt_id y).const_add a).div_const (2 * b)
  simpa using this

theorem opus43_hd (a b C y : ℝ) (hb : b ≠ 0) (hc : Real.cos ((a + y) / (2 * b)) ≠ 0) :
    HasDerivAt (OMA.S_mo_438415.h a b C) (Real.tan ((a + y) / (2 * b)) / b) y := by
  have ht := (Real.hasDerivAt_tan hc).comp y (opus43_hu a b y)
  have hsq := ht.pow 2
  have hpos : (1 + Real.tan ((a + y) / (2 * b)) ^ 2) ≠ 0 := by positivity
  have h1 := (hsq.const_add 1).log hpos
  have h2 := h1.sub_const (Real.log (2 * C * b ^ 2))
  have hi := Real.inv_one_add_tan_sq hc
  refine h2.congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply]
  rw [div_eq_mul_inv _ (1 + _), hi]
  field_simp
  try ring

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  have hcont : ContinuousAt (fun y => Real.cos ((a + y) / (2 * b))) x := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, Real.cos ((a + y) / (2 * b)) ≠ 0 := hcont.eventually_ne hx
  have hderiv : deriv (OMA.S_mo_438415.h a b C) =ᶠ[𝓝 x]
      fun y => Real.tan ((a + y) / (2 * b)) / b :=
    hev.mono fun y hy => (opus43_hd a b C y hb hy).deriv
  rw [hderiv.deriv_eq]
  have hd2 := ((Real.hasDerivAt_tan hx).comp x (opus43_hu a b x)).div_const b
  rw [show (fun y => Real.tan ((a + y) / (2 * b)) / b) =
    (fun y => (Real.tan ∘ fun y => (a + y) / (2 * b)) y / b) from rfl, hd2.deriv]
  have hb2 : 0 < b ^ 2 := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
  unfold OMA.S_mo_438415.h
  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hi := Real.inv_one_add_tan_sq hx
  have hpos : (1 + Real.tan ((a + x) / (2 * b)) ^ 2) ≠ 0 := by positivity
  have he : 1 + Real.tan ((a + x) / (2 * b)) ^ 2 = (Real.cos ((a + x) / (2 * b)) ^ 2)⁻¹ := by
    rw [← hi, inv_inv]
  rw [he]
  field_simp
  try ring
