import OMAStatements.S_mo_327887

open OMA.S_mo_327887 in
theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro hd
  have h2 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 + y| / 4)) 1 := by
    have hev : (fun y : ℝ => Real.exp (-|1 + y| / 4)) =ᶠ[nhds 1]
        (fun y : ℝ => Real.exp (-(1 + y) / 4)) := by
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with y hy
      rw [abs_of_pos (by linarith)]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    fun_prop
  have h1 : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 - y| / 4)) 1 := by
    have e : (fun y : ℝ => Real.exp (-|1 - y| / 4)) =
        fun y => displayed y - Real.exp (-|1 + y| / 4) := by
      funext y
      simp [displayed]
    rw [e]
    exact hd.sub h2
  have h3 : DifferentiableAt ℝ (fun y : ℝ => -|1 - y| / 4) 1 := by
    have e : (fun y : ℝ => -|1 - y| / 4) = fun y => Real.log (Real.exp (-|1 - y| / 4)) := by
      funext y
      rw [Real.log_exp]
    rw [e]
    exact h1.log (Real.exp_pos _).ne'
  have h4 : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) 1 := by
    have e : (fun y : ℝ => |1 - y|) = fun y => (-4) * (-|1 - y| / 4) := by
      funext y
      ring
    rw [e]
    exact h3.const_mul (-4)
  have h5 : DifferentiableAt ℝ (fun z : ℝ => |z|) 0 := by
    have hc : DifferentiableAt ℝ (fun z : ℝ => 1 - z) 0 := by fun_prop
    have h4' : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) (1 - 0) := by simpa using h4
    have e : (fun z : ℝ => |z|) = (fun y : ℝ => |1 - y|) ∘ (fun z : ℝ => 1 - z) := by
      funext z
      simp
    rw [e]
    exact h4'.comp (0:ℝ) hc
  exact not_differentiableAt_abs_zero h5
