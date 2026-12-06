import OMAStatements.S_mo_353795
import Mathlib
open Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_353795.main := by
  refine ⟨fun z => if z.im = 0 then ((1 + |z.re⁻¹| : ℝ) : ℂ) else 0, fun x => ⟨by simp, by simp only [Complex.ofReal_im, Complex.ofReal_re, ↓reduceIte, one_div]; linarith [le_abs_self x⁻¹]⟩, fun x => ⟨tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun y hy => by simp [hy.ne']), tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun y hy => by simp [hy.ne'])⟩, fun x _ => ?_, ?_⟩
  · exact integrableOn_zero.congr_fun (fun y _ => by by_cases h : y = 0 <;> simp [h]) measurableSet_Ioi
  exact tendsto_const_nhds.congr fun x => (setIntegral_eq_zero_of_forall_eq_zero fun y _ => by by_cases h : y = 0 <;> simp [h]).symm
