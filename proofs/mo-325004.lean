import OMAStatements.S_mo_325004
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z sY sZ _ _ _ _ _ _ _ _ _ g hg f _ _ _ hfin
  have hsep : IsSeparated g := by
    have : IsSeparated (g ≫ sZ) := by rw [hg]; infer_instance
    exact IsSeparated.of_comp g sZ
  have huc : UniversallyClosed (f ≫ g) := inferInstance
  have hf : UniversallyClosed f := UniversallyClosed.of_comp_of_isSeparated f g
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨?_⟩⟩
  have hclosed : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hopen : IsOpen (Set.range f.base) := f.isOpenEmbedding.isOpen_range
  have hne : (Set.range f.base).Nonempty := ⟨_, ⟨Classical.arbitrary X, rfl⟩⟩
  have hirr : IrreducibleSpace Y := inferInstance
  have hconn : PreconnectedSpace Y := inferInstance
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · rw [h] at hne; exact absurd hne Set.not_nonempty_empty
  · exact Set.range_eq_univ.mp h
