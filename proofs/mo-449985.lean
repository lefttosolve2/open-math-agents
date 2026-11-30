import OMAStatements.S_mo_449985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hderiv : ∀ x : ℝ, HasDerivAt OMA.S_mo_449985.f
      (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    intro x
    have hu : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (Real.exp (-x) * -1) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
    have hne : (1 + Real.exp (-x)) ≠ 0 := by positivity
    show HasDerivAt (fun y : ℝ => 1 / (1 + Real.exp (-y))) _ x
    exact ((hasDerivAt_const x (1 : ℝ)).div hu hne).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, hderiv, ?_⟩
  · intro x
    unfold OMA.S_mo_449985.h
    positivity
  · show ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (-x) / (1 + Real.exp (-x)) ^ 4)
    exact (Real.contDiff_exp.comp contDiff_neg).div
      ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).pow 4) (fun x => by positivity)
  · show ContDiff ℝ ⊤ (fun x : ℝ => 1 / (1 + Real.exp (-x)))
    exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
      (fun x => by positivity)
  · refine ⟨0, 1, ?_⟩
    unfold OMA.S_mo_449985.f
    intro h
    have h1 : Real.exp (-(1 : ℝ)) < 1 := by
      have h2 : Real.exp (-(1 : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at h2
      exact h2
    have h0 : Real.exp (-(0 : ℝ)) = 1 := by simp
    have hpos : 0 < Real.exp (-(1 : ℝ)) := Real.exp_pos _
    rw [h0, div_eq_div_iff (by positivity) (by positivity)] at h
    linarith
  · intro x
    rw [(hderiv x).deriv]
    unfold OMA.S_mo_449985.f OMA.S_mo_449985.h
    have e : 0 < Real.exp (-x) := Real.exp_pos _
    field_simp
