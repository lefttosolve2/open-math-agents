import OMAStatements.S_mo_484179

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := by
  classical
  intro X tX
  refine ⟨TopologicalSpace.vietoris X, ?_, ?_, ?_⟩
  · exact?
  · intro Y tY f hf
    exact hf.image_vietoris
  · intro u hu K hK
    cases hu
    exact?
