import OMAStatements.S_mo_261406
import Mathlib

open OMA.S_mo_261406

/-!
Coordinate 2 of root k is k, so root is injective; pair (root k) (root k) = 2 by evaluation.
The reflection identities are polynomial identities in the coordinates once the vector
entries are evaluated; for the involution, pair (reflect x) r = - pair x r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨fun k l h => ?_, fun k => ?_, fun k x y => ?_, fun k x => ?_⟩
  · have h2 := congrFun h 2
    simpa [root] using h2
  · simp [pair, root]
  · simp [pair, reflect, root]
    ring
  · have hp : pair (reflect k x) (root k) =
        - pair x (root k) := by
      simp [pair, reflect, root]
      ring
    funext i
    show reflect k x i - pair (reflect k x)
      (root k) * root k i = x i
    rw [hp]
    show x i - pair x (root k) * root k i -
      -pair x (root k) * root k i = x i
    ring
