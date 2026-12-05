import OMAStatements.S_mo_327887
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro hd
  have hg : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1+y|/4)) 1 := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ => |1 + y|) 1 :=
      ((differentiableAt_const 1).add differentiableAt_id).abs (by norm_num)
    exact ((h1.neg).div_const 4).exp
  have hh : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have e : (fun y : ℝ => Real.exp (-|1-y|/4))
        = (fun y => OMA.S_mo_327887.displayed y - Real.exp (-|1+y|/4)) := by
      funext y
      unfold OMA.S_mo_327887.displayed
      ring
    rw [e]
    exact hd.sub hg
  have hlog : DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.exp (-|1-y|/4))) 1 :=
    hh.log (Real.exp_pos _).ne'
  have habs : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) 1 := by
    have e : (fun y : ℝ => |1 - y|) = fun y => -4 * Real.log (Real.exp (-|1-y|/4)) := by
      funext y
      rw [Real.log_exp]
      ring
    rw [e]
    exact hlog.const_mul (-4)
  have h0 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    have hi : DifferentiableAt ℝ (fun x : ℝ => 1 - x) 0 :=
      (differentiableAt_const 1).sub differentiableAt_id
    have habs' : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) ((fun x : ℝ => 1 - x) 0) := by
      simpa using habs
    have hcomp : DifferentiableAt ℝ (fun x : ℝ => |1 - (1 - x)|) 0 := habs'.comp 0 hi
    have e : (fun x : ℝ => |x|) = fun x => |1 - (1 - x)| := by
      funext x
      congr 1
      ring
    rw [e]
    exact hcomp
  exact not_differentiableAt_abs_zero h0
