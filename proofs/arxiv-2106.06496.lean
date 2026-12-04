import OMAStatements.S_arxiv_2106_06496
import Mathlib

open OMA.S_arxiv_2106_06496

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06496.main := by
  intro V A src dst hC a b hs hd
  obtain ⟨C, i, rfl⟩ := hC a
  have h1 : src b ∈ Set.range C.vertex := ⟨i, by rw [← hs, C.source]⟩
  have h2 : dst b ∈ Set.range C.vertex := ⟨finRotate _ i, by rw [← hd, C.target]⟩
  obtain ⟨j, rfl⟩ := C.full b h1 h2
  have : C.vertex j = C.vertex i := by rw [← C.source, ← C.source, hs]
  rw [C.vertex.injective this]
