import OMAStatements.S_arxiv_2610_01915
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hereditary
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici]
  constructor
  · intro hx
    obtain ⟨v, hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun y => y ∈ H) x hx
    exact ⟨⟨v, hmin⟩, hle⟩
  · rintro ⟨⟨v, hmin⟩, hle⟩
    exact hereditary hle hmin.1
