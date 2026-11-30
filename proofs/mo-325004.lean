import OMAStatements.S_mo_325004
import Mathlib

open OMA.S_mo_325004

open CategoryTheory AlgebraicGeometry

/-- The argument: `g` is separated (since `g ≫ sZ = sY` is separated), and `f ≫ g` is finite hence
universally closed, so `f` is universally closed. Thus the image of `f` is open, closed and
nonempty in the irreducible (hence connected) scheme `Y`, so `f` is a surjective open immersion,
i.e. an isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_325004.main := by
  intro k _ X Y Z sY sZ _ _ _ _ _ _ _ _ _ g hg f _ _ _ hfin
  have hsep : IsSeparated (g ≫ sZ) := by rw [hg]; infer_instance
  have : IsSeparated g := IsSeparated.of_comp g sZ
  have : UniversallyClosed f := UniversallyClosed.of_comp_of_isSeparated f g
  have hcl : IsClosed (Set.range f.base) := f.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range f.base) := f.isOpenEmbedding.isOpen_range
  have hne : (Set.range f.base).Nonempty := Set.range_nonempty _
  have hall : Set.range f.base = Set.univ := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  have : Surjective f := ⟨Set.range_eq_univ.mp hall⟩
  exact (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨inferInstance, inferInstance⟩
