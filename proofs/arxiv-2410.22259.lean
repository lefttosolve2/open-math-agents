import OMAStatements.S_arxiv_2410_22259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259.main := by
  refine ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩, ?_⟩
  intro i j
  simp only [OMA.S_arxiv_2410_22259.reflectionA, OMA.S_arxiv_2410_22259.reflectionB,
    OMA.S_arxiv_2410_22259.discrClass, Prod.neg_mk, Prod.mk.injEq]
  have h20 : (20 : ZMod 20) = 0 := by decide
  constructor
  · linear_combination (10 * i + 8 * j) * h20
  · linear_combination (14 * i + 11 * j) * h20
