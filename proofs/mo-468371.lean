import OMAStatements.S_mo_468371
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: do U = e^y ∂x and V = x e^y ∂x - e^{-y} ∂y commute? (MathOverflow 468371)
-- Upstream: formal-conjectures statements/mo-468371.lean (declaration OMA.S_mo_468371.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Disproof: on f = x, U (V f) = e^{2y} and V (U f) = -1, so [U, V] = (e^{2y} + 1) ∂x ≠ 0;
-- at the origin the two sides are 1 and -1.

namespace OMA.P468371

open OMA.S_mo_468371

theorem UV0 : U (V (fun p => p.1)) (0, 0) = 1 := by
  simp [U, V, dx, dy, Complex.deriv_exp]

theorem VU0 : V (U (fun p => p.1)) (0, 0) = -1 := by
  simp [U, V, dx, dy, Complex.deriv_exp]

end OMA.P468371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨h, -⟩
  have e := congrFun (h (fun p => p.1) differentiable_fst) (0, 0)
  rw [OMA.P468371.UV0, OMA.P468371.VU0] at e
  norm_num at e
