import OMAStatements.S_mo_261406
import Mathlib

/-!
Proof that `root k = ![1, 1, k, 0]` is injective, has norm-squared `2`, and defines
isometric involutive root reflections with respect to `pair`.
-/

open OMA.S_mo_261406

theorem OMA.solution : type_of% @OMA.S_mo_261406.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k h
    simpa [root] using congrArg (fun v : V => v 2) h
  · intro k
    simp [pair, root]
  · intro k x y
    simp [pair, reflect, root]
    ring
  · intro k x
    have hp : pair (reflect k x) (root k) = -pair x (root k) := by
      simp [pair, reflect, root]
      ring
    ext i
    simp [reflect, hp]
