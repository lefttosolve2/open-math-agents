import OMAStatements.S_arxiv_1901_03451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge h0 h1 h3 hA hB
  have d2 := h3 2
  have d3 := h3 3
  have d6 := h3 6
  simp only [Fin.sum_univ_seven] at d2 d3 d6
  have e02 := hB 2 (by decide)
  have e03 := hB 3 (by decide)
  have e06 := hB 6 (by decide)
  have z2 := h0 2
  have z3 := h0 3
  have z6 := h0 6
  have p23 := h1 2 3 (by decide)
  have p26 := h1 2 6 (by decide)
  have p36 := h1 3 6 (by decide)
  have hgoal : (∑ u ∈ ({1, 4, 5} : Finset (Fin 7)),
      ∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v)
      = (edge 1 2 + (edge 1 3 + edge 1 6)) + ((edge 4 2 + (edge 4 3 + edge 4 6))
        + (edge 5 2 + (edge 5 3 + edge 5 6))) := by
    simp only [Finset.sum_insert (show (1 : Fin 7) ∉ ({4, 5} : Finset (Fin 7)) by decide),
      Finset.sum_insert (show (4 : Fin 7) ∉ ({5} : Finset (Fin 7)) by decide),
      Finset.sum_insert (show (2 : Fin 7) ∉ ({3, 6} : Finset (Fin 7)) by decide),
      Finset.sum_insert (show (3 : Fin 7) ∉ ({6} : Finset (Fin 7)) by decide),
      Finset.sum_singleton]
  rw [hgoal]
  omega
