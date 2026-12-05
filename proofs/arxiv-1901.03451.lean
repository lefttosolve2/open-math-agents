import OMAStatements.S_arxiv_1901_03451

namespace OMA.P_arxiv_1901_03451

open OMA.S_arxiv_1901_03451 Finset

theorem solution :
    ∀ (edge : Fin 7 → Fin 7 → ℕ),
      (∀ v, edge v v = 0) →
      (∀ u v, u ≠ v → edge u v + edge v u = 1) →
      (∀ v, (∑ u, edge u v) = 3) →
      (∀ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u 0 = 1) →
      (∀ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge 0 v = 1) →
      (∑ u ∈ ({1, 4, 5} : Finset (Fin 7)),
        ∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) = 3 := by
  intro edge hdiag htour hindeg _ hout
  have h2 := hindeg 2
  have h3 := hindeg 3
  have h6 := hindeg 6
  rw [Fin.sum_univ_seven] at h2 h3 h6
  have hd2 := hdiag 2
  have hd3 := hdiag 3
  have hd6 := hdiag 6
  have ht23 := htour 2 3 (by decide)
  have ht26 := htour 2 6 (by decide)
  have ht36 := htour 3 6 (by decide)
  have ho2 := hout 2 (by decide)
  have ho3 := hout 3 (by decide)
  have ho6 := hout 6 (by decide)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

end OMA.P_arxiv_1901_03451

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := OMA.P_arxiv_1901_03451.solution
