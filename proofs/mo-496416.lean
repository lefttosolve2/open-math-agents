import OMAStatements.S_mo_496416

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_496416.main := by
  intro C _ _ A hA
  have key (f : Over.mk (𝟙 A) ⟶ Over.mk (0 : A ⟶ A)) : False := hA (by simpa using (Over.w f).symm)
  exact ⟨fun ⟨_⟩ => key 0, fun D _ _ ⟨e⟩ => key (e.functor.preimage 0)⟩
