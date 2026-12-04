import OMAStatements.S_mo_188687
import Mathlib

/-!
The left adjoint `Gₗ` is fully faithful, so the unit of `Gₗ ⊣ G` is an isomorphism; the right
adjoint `F` is fully faithful, so the counit of `Fₗ ⊣ F` is an isomorphism; and `θ` is an
isomorphism. The morphism is a composite of images of these under functors.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  have h1 : IsIso adjG.unit := inferInstance
  have h2 : IsIso adjF.counit := inferInstance
  infer_instance
