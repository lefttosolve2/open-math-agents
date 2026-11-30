import OMAStatements.S_mo_290245
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

-- Problem: a claimed line solution of an Abel equation (MathOverflow 290245)
-- Upstream: formal-conjectures statements/mo-290245.lean (declaration OMA.S_mo_290245.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Counterexample A = B = G = 1, C = D = E = F = 0, y₀ = 0: the condition reads 0 = 0, the line
-- is y = -x with y' = -1, but the right-hand side at x = 0 is 0 / 1 = 0.

namespace OMA.P290245

open OMA.S_mo_290245

theorem line_eq : line 1 1 0 0 = fun x => -x := by
  funext x; simp [line]

end OMA.P290245

open OMA.S_mo_290245 OMA.P290245 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have h1 := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by simp [line])
  rw [line_eq] at h1
  have hd : deriv (fun x : ℝ => -x) 0 = -1 := by
    rw [deriv_neg']
  rw [hd] at h1
  norm_num at h1
