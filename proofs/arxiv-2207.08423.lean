import OMAStatements.S_arxiv_2207_08423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  open OMA.S_arxiv_2207_08423 Finset in
  intro n m h a b _ _ hh _ _
  let A := (h+a)/(2*h)
  let B := (h+b)/(2*h)
  have hA : (h-a)/(2*h) = 1-A := by dsimp [A]; field_simp; ring
  have hB : (h-b)/(2*h) = 1-B := by dsimp [B]; field_simp; ring
  change kernel n m ((h-a)/(2*h)) B = kernel n m ((h-b)/(2*h)) A
  rw [hA,hB]
  unfold kernel
  congr 1
  apply sum_congr rfl
  intro k _
  have hp (x : ℝ) : legendre k (1-x) = (-1)^k * legendre k x := by
    unfold legendre
    rw [sub_sub_cancel]
    exact Polynomial.shiftedLegendre_eval_symm k x
  rw [hp,hp]
  ring
