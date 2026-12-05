import OMAStatements.S_mo_417156

-- Problem: mo-417156
-- Upstream: formal-conjectures statements/mo-417156.lean (declaration OMA.S_mo_417156.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Quotient and square-root chain rules (HasDerivAt.div, HasDerivAt.sqrt) on x^2+y^2 > 0; the unit-length identity is (x^2+y^2)/r^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  intro r dr
  have e1 : HasDerivAt (fun s => x s ^ 2) _ t := hx.pow 2
  have e2 : HasDerivAt (fun s => y s ^ 2) _ t := hy.pow 2
  have hf : HasDerivAt (fun s => x s ^ 2 + y s ^ 2) (2 * x t * dx + 2 * y t * dy) t :=
    (e1.add e2).congr_deriv (by first | (norm_num; done) | (norm_num; ring) | (simp; ring))
  have hr : HasDerivAt (fun s => Real.sqrt (x s ^ 2 + y s ^ 2))
      ((2 * x t * dx + 2 * y t * dy) / (2 * Real.sqrt (x t ^ 2 + y t ^ 2))) t := hf.sqrt hpos.ne'
  have hrpos : 0 < Real.sqrt (x t ^ 2 + y t ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨hx.div hr hrpos.ne', hy.div hr hrpos.ne', ?_⟩
  show (x t / Real.sqrt (x t ^ 2 + y t ^ 2)) ^ 2 + (y t / Real.sqrt (x t ^ 2 + y t ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
