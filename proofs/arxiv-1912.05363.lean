import OMAStatements.S_arxiv_1912_05363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05363.main := by
  intro R _ P gamma Gamma hg hG h H e E f F point
  simp only [h, H, e, E, f, F, point]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-Gamma) * hg
  · linear_combination (-gamma) * hG
  · ring
  · ring
  · ring
  · ring
