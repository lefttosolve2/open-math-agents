import OMAStatements.S_mo_275039
import Mathlib

/-!
# Disproof of the formal statement for MathOverflow 275039

`IsSymplectomorphism A B f g` asks that `f` is smooth on `A`, that `g` is smooth on `B`, that
`InvOn g f A B` holds, and that `Df` is symplectic on `A`. It does not ask that `f` maps `A` into
`B`, so `B = univ` (open and star-convex) with `f = g = id` is a symplectomorphism from every `A`.
So no `A` has the required property.
-/

open OMA.S_mo_275039 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, _, _, _, A, -, -, -, h⟩
  refine h Set.univ 0 id id isOpen_univ (starConvex_univ 0)
    ⟨contDiffOn_id, contDiffOn_id, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun x _ => ?_⟩
  rw [fderiv_id, ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  exact (Matrix.symplecticGroup n ℝ).one_mem
