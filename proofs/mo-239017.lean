import OMAStatements.S_mo_239017
import Mathlib


-- Problem: Trefoil Knot Seifert Minimal Surface Equation
-- Upstream: formal-conjectures statements/mo-239017.lean:0 (declaration OMA.S_mo_239017.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have d1 : deriv (fun w : ℂ => w - 2*w^2) z = 1 - 4*z :=
    ((hasDerivAt_id' z).sub ((hasDerivAt_pow 2 z).const_mul 2)).deriv.trans (by norm_num <;> ring)
  have d2 : deriv (fun w : ℂ => -Complex.I*(w+2*w^2)) z = -Complex.I * (1 + 4*z) :=
    (((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul 2)).const_mul (-Complex.I)).deriv.trans
      (by norm_num <;> ring)
  have d3 : deriv (fun w : ℂ => -2*Complex.I*w^3) z = -6*Complex.I*z^2 :=
    ((hasDerivAt_pow 3 z).const_mul (-2*Complex.I)).deriv.trans (by norm_num <;> ring)
  rw [d1, d2, d3]
  refine ⟨?_, by norm_num⟩
  linear_combination ((1+4*z)^2 + 36*z^4) * Complex.I_sq

