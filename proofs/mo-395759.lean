import OMAStatements.S_mo_395759
import Mathlib

open scoped Interval

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have h2 : ContDiff ℝ (1 + 1) f := by
      rw [one_add_one_eq_two]
      exact hf
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hg1 : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp hf1
  have hgd : ∀ x, HasDerivAt (fun y => Real.arctan (deriv f y))
      (deriv (fun y => Real.arctan (deriv f y)) x) x :=
    fun x => ((hg1.differentiable one_ne_zero) x).hasDerivAt
  have hgc : Continuous (deriv (fun y => Real.arctan (deriv f y))) := hg1.continuous_deriv le_rfl
  have hS : Continuous (fun x => Real.sqrt (1 + (deriv f x) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hf1.continuous.pow 2))
  have hLpos : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hS.intervalIntegrable a b) _ hab
    intro x _
    exact Real.sqrt_pos.mpr (by positivity)
  have hint1 : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x =
      Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hgd x) (hgc.intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hgc.intervalIntegrable a b)
    ((hS.const_mul _).intervalIntegrable a b), intervalIntegral.integral_const_mul, hint1]
  field_simp
  ring
