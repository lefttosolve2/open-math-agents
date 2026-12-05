import OMAStatements.S_mo_327887
open OMA.S_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have hs : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1+y|/4)) 1 := by
    apply Real.differentiableAt_exp.comp
    exact (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).abs (by norm_num)).neg.div_const _
  have hf : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have hh := h.sub hs
    change DifferentiableAt ℝ (fun y : ℝ => displayed y - Real.exp (-|1+y|/4)) 1 at hh
    simpa [displayed] using hh
  have hh : DifferentiableAt ℝ (fun x : ℝ => Real.exp (-|x|/4)) 0 := by
    have hz : DifferentiableAt ℝ (fun x : ℝ => 1-x) 0 := by fun_prop
    have hf' : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) (1-(0:ℝ)) := by simpa using hf
    have hc := hf'.comp 0 hz
    simpa [Function.comp_def] using hc
  have hl := hh.log (by simp)
  have ha : DifferentiableAt ℝ (fun x : ℝ => -4 * Real.log (Real.exp (-|x|/4))) 0 :=
    (differentiableAt_const (-4 : ℝ)).mul hl
  apply not_differentiableAt_abs_zero
  convert ha using 1
  funext x
  rw [Real.log_exp]
  ring