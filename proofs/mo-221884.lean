import OMAStatements.S_mo_221884

/-!
# Proof for MathOverflow 221884

Proves `OMA.S_mo_221884.main`: the algebraic identities for the monkey saddle's Hessian
determinant `(6*x)*(-6*x)-(-6*y)^2 = -36*(x^2+y^2)` and squared-gradient norm
`(3*x^2-3*y^2)^2+(-6*x*y)^2 = 9*(x^2+y^2)^2`, together with strict negativity of the
curvature numerator away from the origin.
-/

/-- The monkey saddle curvature identities and strict negativity away from the origin. -/
theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  rcases h with hx | hy
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  · nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]
