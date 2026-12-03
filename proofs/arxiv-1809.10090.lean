import OMAStatements.S_arxiv_1809_10090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090.main := by
  intro ι U W _ _ _ _ _ I B root weight d rootI horth hroot hweight
  refine ⟨fun i => hweight.1 i, fun i j => ?_⟩
  have h := hweight.2 i j
  rw [hroot j] at h
  have hw : weight i = ((weight i).1, 0) + (0, (weight i).2) := by ext <;> simp
  rw [hw, map_add, LinearMap.add_apply, horth, add_zero] at h
  rw [LinearMap.BilinForm.comp_apply, LinearMap.inl_apply, LinearMap.inl_apply, h]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg (fun h => hij (Subtype.ext h)), if_neg hij]
