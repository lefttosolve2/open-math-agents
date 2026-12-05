import OMAStatements.S_mo_150708
import Mathlib

/-!
# Hessian determinant of the Fermat quartic surface

Proves `OMA.S_mo_150708.main`:
1. The second derivative of `w ↦ w ^ 4` on `ℂ` is `z ↦ 12 * z ^ 2`.
2. The determinant of the diagonal Hessian `diag(12 * (x i) ^ 2)` over `Fin 4` equals
   `12 ^ 4 * (∏ i, x i) ^ 2`.
-/

open OMA.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨?_, ?_⟩
  · have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      ext w
      simp [(hasDerivAt_pow 4 w).deriv]
    rw [h1]
    intro z
    have h2 := ((hasDerivAt_pow 3 z).const_mul (4 : ℂ)).deriv
    rw [h2]
    ring
  · intro x
    rw [Matrix.det_diagonal]
    simp only [Fin.prod_univ_four]
    ring
