import Mathlib

namespace OMA.S_mo_465987

/-- Plücker coordinates of the wedge `p ∧ q`, using the ordering
`(01, 02, 03, 12, 13, 23)` of the six minors. -/
def plucker (p q : Fin 4 → ℂ) : Fin 6 → ℂ :=
  ![p 0 * q 1 - p 1 * q 0,
    p 0 * q 2 - p 2 * q 0,
    p 0 * q 3 - p 3 * q 0,
    p 1 * q 2 - p 2 * q 1,
    p 1 * q 3 - p 3 * q 1,
    p 2 * q 3 - p 3 * q 2]

/-- The Plücker quadratic form `x01*x23 - x02*x13 + x03*x12`. -/
def Qform (x : Fin 6 → ℂ) : ℂ :=
  x 0 * x 5 - x 1 * x 4 + x 2 * x 3

/-- The tangent line to the Plücker curve at `plucker p p'` in direction
`plucker p p''` lies entirely in the Plücker quadric. -/
theorem main :
    ∀ (p p' p'' : Fin 4 → ℂ) (t : ℂ),
      Qform (fun i => plucker p p' i + t * plucker p p'' i) = 0 := by
  sorry

end OMA.S_mo_465987
