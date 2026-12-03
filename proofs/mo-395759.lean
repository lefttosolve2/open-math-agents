import OMAStatements.S_mo_395759
import Mathlib

/-!
Since f is C², the function y ↦ arctan (f' y) is C¹, so by the fundamental theorem of calculus
the integral of its derivative is arctan (f' b) - arctan (f' a). The weight sqrt (1 + f'²) is
continuous and positive, so its integral W is positive, and the integral of the constant
multiple c * sqrt (1 + f'²) with c = (arctan (f' b) - arctan (f' a)) / W is exactly the same
number, so the difference integrates to zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have h2 : ContDiff ℝ (1 + 1) f := hf
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp h2).2.2
  have hκ : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hf1
  have hdκ : Continuous (deriv (fun y => Real.arctan (deriv f y))) :=
    hκ.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ (fun y => Real.arctan (deriv f y)) :=
    hκ.differentiable one_ne_zero
  have hftc : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x =
      Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hdκ.intervalIntegrable a b)
  have hw : Continuous (fun x => Real.sqrt (1 + (deriv f x) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hf1.continuous.pow 2))
  have hW : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hw.intervalIntegrable a b)
      (fun x _ => Real.sqrt_pos.mpr (by positivity)) hab
  rw [intervalIntegral.integral_sub (hdκ.intervalIntegrable a b)
      ((hw.intervalIntegrable a b).const_mul _), intervalIntegral.integral_const_mul, hftc,
    div_mul_cancel₀ _ hW.ne', sub_self]
