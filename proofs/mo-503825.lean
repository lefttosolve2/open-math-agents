import OMAStatements.S_mo_503825

open OMA.S_mo_503825

theorem OMA.solution : type_of% @OMA.S_mo_503825.main := by
  intro u v hu hv hu' hv' x
  have hU : ∀ y, HasDerivAt u (deriv u y) y := fun y => (hu y).hasDerivAt
  have hV : ∀ y, HasDerivAt v (deriv v y) y := fun y => (hv y).hasDerivAt
  have e1 : deriv (u * v) = fun y => deriv u y * v y + u y * deriv v y := by
    funext y
    exact ((hU y).mul (hV y)).deriv
  have e2 : deriv (fun y => deriv u y * v y + u y * deriv v y) =
      fun y => (-u y) * v y + deriv u y * deriv v y +
        (deriv u y * deriv v y + u y * (-v y)) := by
    funext y
    exact (((hu' y).mul (hV y)).add ((hU y).mul (hv' y))).deriv
  have h3 : HasDerivAt (fun y => (-u y) * v y + deriv u y * deriv v y +
        (deriv u y * deriv v y + u y * (-v y)))
      ((-deriv u x) * v x + (-u x) * deriv v x
        + ((-u x) * deriv v x + deriv u x * (-v x))
        + (((-u x) * deriv v x + deriv u x * (-v x))
        + (deriv u x * (-v x) + u x * (-deriv v x)))) x :=
    ((((hU x).neg).mul (hV x)).add ((hu' x).mul (hv' x))).add
      (((hu' x).mul (hv' x)).add ((hU x).mul ((hV x).neg)))
  rw [e1, e2, h3.deriv]
  ring
