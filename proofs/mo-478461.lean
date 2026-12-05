import OMAStatements.S_mo_478461
import Mathlib

/-!
# A commuting square of constant endomorphisms in the simplex category

Put [1] at every corner. On each edge take the composite of the
degeneracy [1] → [0] with a face [0] → [1]. The length equation holds
and the square commutes. Both top legs nevertheless factor through the
same proper epimorphism, the degeneracy. Relative bicartesianness would
make that map an isomorphism.
-/

namespace SimplexSquare
open CategoryTheory SimplexCategory OMA.S_mo_478461

theorem counterexample : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro claim
  let e : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 0 := SimplexCategory.σ 0
  let u : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.δ 0
  let c := e ≫ u
  have square := (claim _ _ _ _ c c c c rfl).mp rfl
  have ep : Epi e := by dsimp [e]; infer_instance
  have iso := square.2.1 _ e u u ep rfl rfl
  have equality := (SimplexCategory.isIso_iff_of_epi e).mp iso
  exact Nat.one_ne_zero equality

end SimplexSquare

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := SimplexSquare.counterexample
