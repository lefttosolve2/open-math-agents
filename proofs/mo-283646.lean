import OMAStatements.S_mo_283646

-- Problem: Assertion of Local Martingale
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_283646.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS283646

theorem d1 (t x : ℝ) : deriv (fun s : ℝ => x ^ 2 - s) t = -1 := by
  have h : HasDerivAt (fun s : ℝ => x ^ 2 - s) (-1) t := (hasDerivAt_id t).const_sub (x ^ 2)
  exact h.deriv

theorem d2 (t : ℝ) : deriv (fun y : ℝ => y ^ 2 - t) = fun y => 2 * y := by
  funext y
  have h : HasDerivAt (fun y : ℝ => y ^ 2 - t) (2 * y) y := by
    have h0 := (hasDerivAt_pow 2 y).sub_const t
    simpa using h0
  exact h.deriv

theorem d3 (x : ℝ) : deriv (fun y : ℝ => 2 * y) x = 2 := by
  have h : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    have h0 := (hasDerivAt_id x).const_mul (2 : ℝ)
    simpa using h0
  exact h.deriv

end LTS283646

theorem OMA.solution : type_of% @OMA.S_mo_283646.main := by
  intro t x
  rw [LTS283646.d1, LTS283646.d2, LTS283646.d3]
  constructor <;> norm_num
