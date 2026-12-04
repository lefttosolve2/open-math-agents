import OMAStatements.S_mo_191593
import Mathlib

-- Two mutually orthogonal Latin squares of order 10 (Parker, 1959; the pair
-- published on the cover of Scientific American, November 1959). The tables
-- below are the two squares read as rows of digits; the kernel checks that
-- each row and column of each square is injective and that the 100 pairs
-- (L i j, M i j) are pairwise distinct, i.e. both squares are Latin and
-- orthogonal to each other.

open OMA.S_mo_191593

private def ATab : List (List (Fin 10)) :=
  [ [6, 4, 3, 5, 1, 0, 7, 9, 8, 2], [7, 5, 4, 2, 0, 1, 9, 8, 3, 6],
    [1, 6, 5, 0, 2, 9, 8, 4, 7, 3], [2, 7, 6, 3, 9, 8, 5, 1, 4, 0],
    [3, 1, 7, 9, 8, 6, 2, 5, 0, 4], [4, 2, 1, 8, 7, 3, 6, 0, 5, 9],
    [5, 3, 2, 1, 4, 7, 0, 6, 9, 8], [9, 8, 0, 4, 3, 2, 1, 7, 6, 5],
    [0, 9, 8, 7, 6, 5, 4, 3, 2, 1], [8, 0, 9, 6, 5, 4, 3, 2, 1, 7]]

private def CTab : List (List (Fin 10)) :=
  [ [4, 3, 6, 0, 8, 5, 9, 7, 1, 2], [5, 4, 7, 8, 6, 9, 1, 2, 3, 0],
    [6, 5, 1, 7, 9, 2, 3, 4, 0, 8], [7, 6, 2, 9, 3, 4, 5, 0, 8, 1],
    [1, 7, 3, 4, 5, 6, 0, 8, 2, 9], [2, 1, 4, 6, 7, 0, 8, 3, 9, 5],
    [3, 2, 5, 1, 0, 8, 4, 9, 6, 7], [8, 9, 0, 5, 4, 3, 2, 1, 7, 6],
    [9, 0, 8, 2, 1, 7, 6, 5, 4, 3], [0, 8, 9, 3, 2, 1, 7, 6, 5, 4]]

private def L : Fin 10 → Fin 10 → Fin 10 :=
  fun i j => (ATab.getD i.val []).getD j.val 0

private def M : Fin 10 → Fin 10 → Fin 10 :=
  fun i j => (CTab.getD i.val []).getD j.val 0

theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨L, M, ?_, ?_, ?_⟩
  · show (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective fun i => L i j)
    decide
  · show (∀ i, Function.Injective (M i)) ∧ (∀ j, Function.Injective fun i => M i j)
    decide
  · show Function.Injective fun p : Fin 10 × Fin 10 => (L p.1 p.2, M p.1 p.2)
    decide
