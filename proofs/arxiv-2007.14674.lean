import OMAStatements.S_arxiv_2007_14674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674.main := by
  intro A instR instAlg B C S t hS ht
  dsimp only
  have hct : Commute t B := ht B
  have hst : Commute t S := ht S
  constructor
  · noncomm_ring
    rw [← hct.eq, hS]
    abel
    module
  · intro hBS
    constructor
    · noncomm_ring
      rw [← hct.eq, ← hst.eq, hBS.eq, hS]
      abel
    · noncomm_ring
      rw [← hct.eq, ← hst.eq, ← hBS.eq, hS]
      abel
