import OMAStatements.S_mo_327887
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro hd
  have hg : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1+y|/4)) 1 := by
    have heq : (fun y : ℝ => Real.exp (-|1+y|/4)) =ᶠ[nhds 1] (fun y : ℝ => Real.exp (-(1+y)/4)) := by
      have : ∀ᶠ y in nhds (1:ℝ), 0 < 1 + y := by
        have hc : Continuous (fun y : ℝ => 1 + y) := by fun_prop
        exact hc.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [this] with y hy
      rw [abs_of_pos hy]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    fun_prop
  have h1 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have := hd.sub hg
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [OMA.S_mo_327887.displayed]
  have h2 : DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.exp (-|1-y|/4))) 1 :=
    h1.log (Real.exp_pos _).ne'
  simp only [Real.log_exp] at h2
  have h3 : DifferentiableAt ℝ (fun t : ℝ => -4 * (-|1 - (1 - t)|/4)) 0 := by
    have hc : DifferentiableAt ℝ (fun t : ℝ => 1 - t) 0 := by fun_prop
    have h2' : DifferentiableAt ℝ (fun y : ℝ => -|1-y|/4) ((fun t : ℝ => 1 - t) 0) := by
      simpa using h2
    exact (h2'.comp 0 hc).const_mul (-4)
  apply not_differentiableAt_abs_zero
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel]; ring
