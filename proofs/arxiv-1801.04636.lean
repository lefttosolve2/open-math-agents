import OMAStatements.S_arxiv_1801_04636
import Mathlib

open Set Filter OMA.S_arxiv_1801_04636

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_04636.main := by
  intro M _ _ K hK hinv f hf t
  obtain ⟨m, hm⟩ : BddBelow (f '' K) := (hK.image hf).bddBelow
  constructor
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    simp only [mem_Iic]
    apply limsup_le_of_le
    · exact isCoboundedUnder_le_of_le atTop (fun n => hm ⟨_, hinv x hxK n, rfl⟩)
    · exact Eventually.of_forall fun n => hxt n
  · rintro _ ⟨x, ⟨hxK, hxt⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    simp only [mem_Iic]
    exact ciSup_le hxt
