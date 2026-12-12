import OMAStatements.S_mo_323466

open OMA.S_mo_323466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323466.main) := by
  intro h
  have hS : AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) :=
    inferInstance
  have hI : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.Spec (CommRingCat.of ℚ)) := inferInstance
  have hP : ProjectiveOver ℚ (CategoryTheory.CategoryStruct.id (AlgebraicGeometry.Spec (CommRingCat.of ℚ))) :=
    Or.inl inferInstance
  obtain ⟨C, hC, -, -⟩ := h ℚ _ _ hS hI hP Set.univ isOpen_univ dense_univ 0
  obtain ⟨-, -, ⟨D, -, hD, hDC⟩, -⟩ := hC
  have hsub : Subsingleton (AlgebraicGeometry.Spec (CommRingCat.of ℚ)) := inferInstance
  obtain ⟨x, hx⟩ := hD.nonempty
  apply hDC.2
  intro y _
  rwa [Subsingleton.elim y x]
