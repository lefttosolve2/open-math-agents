import OMAStatements.S_mo_355376
import Mathlib

/-!
Disproof of mo-355376. Take `n = 1`, `Ω = ℝ`, `u = 0`, `K = 0`, `ε = 1`. The Hessian is `0` and
`0 + √1 · I = I` is positive semidefinite, but `1 ≤ ε ‖0‖ = 0` fails.
Credit: @yhay81
-/

open OMA.S_mo_355376
open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro h
  have := h 1 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 one_ne_zero
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (fun x _ => by
      have hz : hessianMatrix (0 : Coordinates 1 →L[ℝ] Coordinates 1 →L[ℝ] ℝ) = 0 := by
        ext i j; simp [hessianMatrix]
      rw [hz, zero_add]
      exact Matrix.PosSemidef.one.smul (by positivity))
    0 (Set.mem_univ _)
  have hz : hessianMatrix (0 : Coordinates 1 →L[ℝ] Coordinates 1 →L[ℝ] ℝ) = 0 := by
    ext i j; simp [hessianMatrix]
  rw [hz] at this
  simp at this
  linarith
