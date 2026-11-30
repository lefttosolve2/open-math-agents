import OMAStatements.S_arxiv_1901_03451
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge hdiag htourn hdeg _ hout
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have hd2 := hdeg 2
  have hd3 := hdeg 3
  have hd6 := hdeg 6
  simp only [huniv, sum_insert, mem_insert, mem_singleton, sum_singleton, Fin.reduceEq,
    or_self, not_false_eq_true] at hd2 hd3 hd6 ⊢
  have h22 := hdiag 2
  have h33 := hdiag 3
  have h66 := hdiag 6
  have h23 := htourn 2 3 (by decide)
  have h26 := htourn 2 6 (by decide)
  have h36 := htourn 3 6 (by decide)
  have h02 := hout 2 (by decide)
  have h03 := hout 3 (by decide)
  have h06 := hout 6 (by decide)
  omega
