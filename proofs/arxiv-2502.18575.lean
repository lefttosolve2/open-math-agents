import OMAStatements.S_arxiv_2502_18575
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp
  constructor <;>
    simp [OMA.S_arxiv_2502_18575.fundamentalGenerator,
      OMA.S_arxiv_2502_18575.adjointGenerator, Matrix.trace,
      Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_succ, pow_succ] <;>
    field_simp <;> ring
