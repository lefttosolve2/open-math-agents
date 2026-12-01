import OMAStatements.S_arxiv_2512_02570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02570.main := by
  intro m₁ m₂ n₁ n₂ h
  refine ⟨(m₁ - n₁ + (m₂ - n₂)) / 2, (m₁ - n₁) + (m₁ - n₁ + (m₂ - n₂)) / 2, ?_⟩
  ext <;> simp <;> omega
