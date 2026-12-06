import OMAStatements.S_mo_407813
import Mathlib

/-!
# First and Second Derivatives of Hyperbolic Tangent

For all `x : ℝ`, `tanh` has derivative `1 - (tanh x)^2`, and `y ↦ 1 - (tanh y)^2` has
derivative `-(2 * tanh x * (1 - (tanh x)^2))`.
-/

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh x) ^ 2) x := by
  have hdiv : HasDerivAt (fun y : ℝ => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hfun : (fun y : ℝ => Real.sinh y / Real.cosh y) = Real.tanh := by
    ext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hch]

/-- `Real.tanh` has derivative `1 - (Real.tanh x)^2` and second derivative
`-(2 * Real.tanh x * (1 - (Real.tanh x)^2))`. -/
theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have h1 := hasDerivAt_tanh_real x
  refine ⟨h1, ?_⟩
  exact ((hasDerivAt_const x (1 : ℝ)).sub (h1.pow 2)).congr_deriv (by ring)
