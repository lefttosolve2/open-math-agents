import OMAStatements.S_arxiv_1809_05982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_05982.main := by
  intro R _ I l η t ht he
  subst he
  have h : (1 + t)^2 - (1 + l - (l-1)*t) * (1 + t) + l = l * t^2 := by ring
  refine ⟨h, ?_⟩
  rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ht 2)
