import OMAStatements.S_mo_124612

-- Problem: mo-124612
-- Upstream: formal-conjectures statements/mo-124612.lean (declaration OMA.S_mo_124612.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Chain rule for exp; log (exp (-b t)) = -b t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, fun ht => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
      simpa using (hasDerivAt_id t).const_mul (-b)
    have h3 : -b * Real.exp (-b * t) = Real.exp (-b * t) * -b := mul_comm _ _
    rw [h3]
    exact h1.exp
  · rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_assoc, div_self ht, mul_one]
