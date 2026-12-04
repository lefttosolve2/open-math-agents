import OMAStatements.S_mo_322648
import Mathlib
open OMA.S_mo_322648
theorem OMA.solution : type_of% @OMA.S_mo_322648.main := by
  refine ⟨Real.cos, (· + Real.pi), (· - Real.pi), Real.contDiff_cos, Real.cos_periodic, fun h u hh hn hu => ?_, by fun_prop, by fun_prop, fun x => by ring, fun x => by ring, fun x => by simp, fun x => by simp, 0, by norm_num⟩
  have chain (v : ℝ → ℝ) (hv : Differentiable ℝ v) : D (deriv h) (v ∘ h) = deriv v ∘ h := funext fun x => by rw [D, deriv_comp x (hv _) (hh.differentiable (by simp) _), mul_div_cancel_right₀ _ (hn x)]; rfl
  ext x
  simp only [P, Function.comp_apply]
  rw [chain u (hu.differentiable (by simp)), chain _ ((contDiff_infty_iff_deriv.1 hu).2.differentiable (by simp))]
  unfold D
  simp
