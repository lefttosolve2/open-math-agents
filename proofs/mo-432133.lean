import OMAStatements.S_mo_432133
import Mathlib

/-!
# Blocking set Cayley diameter in F₂² (MathOverflow 432133)

For any `A : Finset (Fin 2 → ZMod 2)` meeting every affine hyperplane `{x | ∑ i, u i * x i = b}`
(`u ≠ 0`), shows every vector is `0`, in `A`, or the sum of two elements of `A`, by `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432133.main := by
  decide
