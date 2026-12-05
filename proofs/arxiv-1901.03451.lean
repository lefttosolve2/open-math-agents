import OMAStatements.S_arxiv_1901_03451
import Mathlib

/-!
Count the arcs entering the three vertices 2, 3, 6. Each has in-degree 3, so 9 arcs enter this
set. Three of them come from vertex 0 and three are the arcs between two of these vertices (one
for each pair). The remaining 3 come from the vertices 1, 4, 5.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge h0 h1 h3 _ hB
  have a2 := h3 2
  have a3 := h3 3
  have a6 := h3 6
  rw [Fin.sum_univ_seven] at a2 a3 a6
  have b2 := hB 2 (by decide)
  have b3 := hB 3 (by decide)
  have b6 := hB 6 (by decide)
  have c23 := h1 2 3 (by decide)
  have c26 := h1 2 6 (by decide)
  have c36 := h1 3 6 (by decide)
  have d2 := h0 2
  have d3 := h0 3
  have d6 := h0 6
  have eA : ∀ g : Fin 7 → ℕ, ∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), g u = g 1 + (g 4 + g 5) := by
    intro g
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have eB : ∀ g : Fin 7 → ℕ, ∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), g v = g 2 + (g 3 + g 6) := by
    intro g
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [eA]
  simp only [eB]
  omega
