import OMAStatements.S_mo_484179
import Mathlib

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := by
  intro X tX
  refine ⟨.vietoris X, rfl, ?_, ?_⟩
  · intro Y tY f hf
    exact hf.image_vietoris
  · intro u hu K hK
    cases hu
    exact @IsCompact.nhds_hausdorff_eq_nhds_vietoris X u K hK
