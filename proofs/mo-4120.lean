import OMAStatements.S_mo_4120
import Mathlib

/-!
The universal property of the localization gives a ring map `B → C` whose composition with
`A → B` is `f`. Applying `Spec` (a contravariant functor) to this factorization gives the
required morphism of schemes and the commutation.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  refine ⟨AlgebraicGeometry.Scheme.Spec.map (CommRingCat.ofHom (IsLocalization.lift hf)).op, ?_⟩
  rw [← Functor.map_comp, ← op_comp, ← CommRingCat.ofHom_comp, IsLocalization.lift_comp]
