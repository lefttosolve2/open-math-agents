import OMAStatements.S_arxiv_2609_08431
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  intro R _ A B h0 h1
  have hanti : Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by
    decide
  rw [PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, h1]
  simp
