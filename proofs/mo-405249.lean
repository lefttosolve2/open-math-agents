import OMAStatements.S_mo_405249
import Mathlib

/-!
# Characteristic Solution of the Constant-Speed Transport Equation

For constant speed `c`, the function `u(t, x) = (x - c * t)^2` satisfies the initial
condition `u(0, x) = x^2` and the PDE `∂_t u + c * ∂_x u = 0` everywhere on `ℝ^2`.
-/

/-- The function `(t, x) ↦ (x - c * t)^2` satisfies `∂_t u = -2*c*(x - c*t)`,
`∂_x u = 2*(x - c*t)`, the transport PDE `∂_t u + c * ∂_x u = 0`, and `u(0, x) = x^2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have hlin : HasDerivAt (fun s : ℝ => x - c * s) (-c) t := by
      exact ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv (by ring)
    exact (hlin.pow 2).congr_deriv (by ring)
  · have hlin : HasDerivAt (fun y : ℝ => y - c * t) 1 x := by
      exact ((hasDerivAt_id' x).sub (hasDerivAt_const x (c * t))).congr_deriv (by ring)
    exact (hlin.pow 2).congr_deriv (by ring)
