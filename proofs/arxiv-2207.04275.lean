import OMAStatements.S_arxiv_2207_04275
import Mathlib

open OMA.S_arxiv_2207_04275

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_04275.main := by
  intro A _ l e₁ e₂ χ
  have hc : ∀ a b : Fin 7, changesSign a b = (changesSign a b) := fun _ _ => rfl
  rw [Fin.sum_univ_seven]
  fin_cases χ <;> simp [changesSign, branch, characterClass, Nat.testBit] <;> abel
