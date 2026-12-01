import OMAStatements.S_mo_194964
import Mathlib

/-!
Disproof of the universal positive-invariance claim of MathOverflow question 194964
(https://mathoverflow.net/questions/194964), as formalized in the statement file.

Counterexample at order alpha = 1 (the Caputo derivative is then the ordinary derivative):
* x t = (-t, 0, 0, 0),
* f t u = (-1 + (u 0 + t)^2, 0, 0, 0).
f is continuous, x' t = (-1, 0, 0, 0) = f t (x t), x 0 = 0 lies in the orthant, and f is
nonlinear (at t = 0, u = v = 1 the two sides are 2 and 0 in coordinate 0), yet x 1 0 = -1 < 0.

AI-assisted (Claude). Credit: @timlantin.
-/

namespace OMA.P194964
open OMA.S_mo_194964

/-- The escaping trajectory. -/
def x : ℝ → State := fun s i => if i = 0 then -s else 0

/-- The vector field. -/
def f : ℝ → State → State := fun t u i => if i = 0 then -1 + (u 0 + t) ^ 2 else 0

theorem f_cont : Continuous (fun tx : ℝ × State => f tx.1 tx.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · simp only [f, hi, if_true]
    fun_prop
  · simp only [f, hi, if_false]
    exact continuous_const

theorem x_cont : Continuous x := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · simp only [x, hi, if_true]
    fun_prop
  · simp only [x, hi, if_false]
    exact continuous_const

theorem f_nonlin : Nonlinear f := by
  refine ⟨0, 1, 1, fun h => ?_⟩
  have h0 := congrFun h 0
  simp [f] at h0
  norm_num at h0

theorem x_sol : ∀ t : ℝ, 0 ≤ t → Caputo 1 x t = f t (x t) := by
  intro t _
  unfold Caputo
  rw [if_pos rfl]
  funext i
  by_cases hi : i = 0
  · subst hi
    have hd : deriv (fun s : ℝ => -s) t = -1 := by
      simpa using (hasDerivAt_id t).neg.deriv
    simp [x, f, hd]
  · simp [x, f, hi]

end OMA.P194964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194964.main) := by
  intro h
  have key := h 1 one_pos le_rfl OMA.P194964.f OMA.P194964.f_cont OMA.P194964.f_nonlin
    OMA.P194964.x OMA.P194964.x_cont OMA.P194964.x_sol (fun i => by simp [OMA.P194964.x])
    1 zero_le_one 0
  simp [OMA.P194964.x] at key
  linarith
