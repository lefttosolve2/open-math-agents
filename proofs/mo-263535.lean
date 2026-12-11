import OMAStatements.S_mo_263535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have h1 := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have : Even (3 * n) := ⟨G.edgeFinset.card, by omega⟩
  simpa [Nat.even_mul] using this