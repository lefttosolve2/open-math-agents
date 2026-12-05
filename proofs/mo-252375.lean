import OMAStatements.S_mo_252375
import Mathlib
open MeasureTheory Set
open scoped ENNReal
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252375.main) := by
  intro h
  let s := Icc (1:ℝ) 2
  let g := s.indicator (fun _ : ℝ => (1:ℂ))
  have hs : MeasurableSet s := measurableSet_Icc
  have hm : volume s ≠ ⊤ := by simp [s, Real.volume_Icc]
  have hg : MemLp g 2 volume := memLp_indicator_const 2 hs 1 (Or.inr hm)
  have H := h (-5) 1 1 zero_lt_one zero_le_one g hg
  have eqg : ∀ x, ‖g x‖^2 = s.indicator (fun _ => (1:ℝ)) x := by
    intro x; by_cases hx : x ∈ s <;> simp [g, hx]
  simp_rw [eqg] at H
  have eqi : (fun x : ℝ => Real.exp (-2*1*(x^2+ -5)) * s.indicator (fun _ => (1:ℝ)) x) = s.indicator (fun x => Real.exp (-2*1*(x^2+ -5))) := by
    funext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [eqi, integral_indicator hs, integral_indicator hs] at H
  have sub : s ⊆ {x : ℝ | 1 ≤ |x|} := fun x hx => hx.1.trans (le_abs_self x)
  rw [Measure.restrict_restrict hs, inter_eq_left.mpr sub] at H
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-2*1*(x^2+ -5))) s := ContinuousOn.integrableOn_Icc (by fun_prop)
  have low : (∫ x in s, (1:ℝ)) ≤ ∫ x in s, Real.exp (-2*1*(x^2+ -5)) := by
    apply setIntegral_mono_on (integrableOn_const hm) hint hs
    intro x hx
    apply Real.one_le_exp_iff.mpr
    have h1 := hx.1; have h2 := hx.2
    change 1 ≤ x at h1; change x ≤ 2 at h2
    nlinarith [sq_nonneg (x-2), mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 2+x by linarith)]
  have hh := low.trans H
  simp [s, Real.volume_Icc] at hh
  norm_num at hh
