import OMAStatements.S_arxiv_1912_10385
import Mathlib

open OMA.S_arxiv_1912_10385

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι _ parent sA sP rank h1 h2 h3
  simp only [Boxes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  have e1 := h1 i
  have e2 := h2 i
  have e3 := h3 i
  cases hp : parent i with
  | none =>
    simp [previous, width, hp] at e1 e3 ⊢
    omega
  | some j =>
    have e4 := h2 j
    simp [previous, width, hp] at e1 e3 ⊢
    omega