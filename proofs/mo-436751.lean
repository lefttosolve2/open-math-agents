import OMAStatements.S_mo_436751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436751.main := by
  intro α β f g hf hg
  let ef : α ↪ β := ⟨f, hf⟩
  let eg : β ↪ α := ⟨g, hg⟩
  obtain ⟨e⟩ := Function.Embedding.antisymm ef eg
  exact ⟨e, e.bijective⟩
