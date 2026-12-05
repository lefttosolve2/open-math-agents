import OMAStatements.S_mo_468371
import Mathlib

/-!
# Disproof of mo-468371 ([U, V] ≠ 0 for U = e^y ∂/∂x and V = x e^y ∂/∂x - e^{-y} ∂/∂y)

Evaluating the commutator on the holomorphic function `f(x, y) = x` at `(0, 0)` gives
`U(V f)(0, 0) = 1` whereas `V(U f)(0, 0) = -1`, since differentiating `U f = e^y` with
respect to `y` yields `-e^{-y} e^y = -1` while `∂_x(x e^y) = e^y` yields `e^{2y}`.
-/

namespace OMA.P_mo_468371

open OMA.S_mo_468371

theorem main_disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨hcomm, _⟩
  have hUV : U (V Prod.fst) (0, 0) = V (U Prod.fst) (0, 0) :=
    congrFun (hcomm Prod.fst differentiable_fst) (0, 0)
  have hVfst : V Prod.fst = fun p : ℂ × ℂ => p.1 * Complex.exp p.2 := by
    ext p
    simp [V, dx, dy, deriv_id'', deriv_const']
  have hUfst : U Prod.fst = fun p : ℂ × ℂ => Complex.exp p.2 := by
    ext p
    simp [U, dx, deriv_id'']
  rw [hVfst, hUfst] at hUV
  have hLHS : U (fun p : ℂ × ℂ => p.1 * Complex.exp p.2) (0, 0) = 1 := by
    simp [U, dx, deriv_id'']
  have hRHS : V (fun p : ℂ × ℂ => Complex.exp p.2) (0, 0) = -1 := by
    simp [V, dx, dy, deriv_const', Complex.deriv_exp]
  rw [hLHS, hRHS] at hUV
  norm_num at hUV

end OMA.P_mo_468371

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) :=
  OMA.P_mo_468371.main_disproof
