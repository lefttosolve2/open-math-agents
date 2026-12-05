import OMAStatements.S_mo_327887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro hd
  have hg : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1+y|/4)) 1 := by
    have h1 : DifferentiableAt ℝ (fun y : ℝ => 1 + y) 1 := by fun_prop
    have h2 : DifferentiableAt ℝ (fun y : ℝ => |1 + y|) 1 := h1.abs (by norm_num)
    exact (h2.neg.div_const 4).exp
  have hk : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have hsub := hd.sub hg
    have he : (fun y : ℝ => Real.exp (-|1-y|/4))
        = fun y => OMA.S_mo_327887.displayed y - Real.exp (-|1+y|/4) := by
      funext y
      simp [OMA.S_mo_327887.displayed]
    rw [he]
    exact hsub
  have hl : DifferentiableAt ℝ (fun y : ℝ => Real.log (Real.exp (-|1-y|/4))) 1 :=
    hk.log (Real.exp_pos _).ne'
  have hh : DifferentiableAt ℝ (fun y : ℝ => -|1-y|/4) 1 := by
    have he : (fun y : ℝ => -|1-y|/4) = fun y => Real.log (Real.exp (-|1-y|/4)) := by
      funext y
      rw [Real.log_exp]
    rw [he]
    exact hl
  have ha : DifferentiableAt ℝ (fun y : ℝ => |1-y|) 1 := by
    have hmul := hh.const_mul (-4)
    have he : (fun y : ℝ => |1-y|) = fun y => -4 * (-|1-y|/4) := by
      funext y
      ring
    rw [he]
    exact hmul
  have hc : DifferentiableAt ℝ (fun t : ℝ => |1 - (1 - t)|) 0 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => 1 - t) 0 := by fun_prop
    have ha' : DifferentiableAt ℝ (fun y : ℝ => |1-y|) ((fun t : ℝ => 1 - t) 0) := by
      have h0 : (fun t : ℝ => 1 - t) 0 = 1 := by norm_num
      rw [h0]
      exact ha
    exact ha'.comp (0:ℝ) h1
  have he : (fun t : ℝ => |1 - (1 - t)|) = abs := by
    funext t
    congr 1
    ring
  rw [he] at hc
  exact not_differentiableAt_abs_zero hc
