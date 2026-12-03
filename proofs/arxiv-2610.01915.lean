import OMAStatements.S_arxiv_2610_01915
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hereditary
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici]
  constructor
  · intro hx
    obtain ⟨b, hbx, hb⟩ := (Set.toFinite H).exists_le_minimal hx
    exact ⟨⟨b, hb⟩, hbx⟩
  · rintro ⟨⟨v, hv⟩, hvx⟩
    exact hereditary hvx hv.prop
