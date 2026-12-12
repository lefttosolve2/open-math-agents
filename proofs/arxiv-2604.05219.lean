import OMAStatements.S_arxiv_2604_05219
import Mathlib

open OMA.S_arxiv_2604_05219 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_05219.main := by
  intro n owned moves h1 h2 h3
  have : moves.toFinset ⊆ owned := fun x hx => h3 x (List.mem_toFinset.mp hx)
  have := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup h2] at this
  omega
