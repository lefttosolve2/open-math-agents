import OMAStatements.S_arxiv_2309_01594
import Mathlib
open OMA
open OMA.S_arxiv_2309_01594

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594.main) := by
  intro h
  have q := h (1, 0) (1, 0)
  simp [IsHomotopyOnContactGenerators, proposedWeight, coefficient,
    horizontalDifferential, contract, vertical, atOrigin, derivative, christoffel,
    connectionJet, directions, Index.unit, Index.count, Index.add, Index.sub,
    Index.order, Function.iterate_succ_apply, List.range, List.range.loop,
    Function.comp_apply] at q
  norm_num at q
