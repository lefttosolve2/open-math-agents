import OMAStatements.S_mo_415474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 : Module.finrank K U ≤ Module.finrank K V := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank K W ≤ Module.finrank K U := LinearMap.finrank_range_le g |>.trans' (by
    rw [LinearMap.range_eq_top.mpr hg, finrank_top])
  have hUV : Module.finrank K U = Module.finrank K V := by omega
  have hUW : Module.finrank K U = Module.finrank K W := by omega
  refine ⟨⟨hf, ?_⟩, ⟨?_, hg⟩⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUV).mp hf
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hUW).mpr hg
