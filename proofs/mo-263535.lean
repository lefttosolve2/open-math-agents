import OMAStatements.S_mo_263535
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have h1 := G.even_card_odd_degree_vertices
  have e : (Finset.univ.filter fun v => Odd (G.degree v)) = Finset.univ := by
    ext v; simp [h v, Nat.odd_iff]
  rw [e] at h1
  simpa using h1
