import OMAStatements.S_arxiv_1901_03451

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03451.main := by
  intro edge hdiag htour hindeg hin hout
  have hA_in : ∀ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge 0 u = 0 := by
    intro u hu
    have hne : u ≠ 0 := by
      fin_cases hu <;> decide
    have h1 := hin u hu
    have h2 := htour u 0 hne
    omega
  have htotal_in : ∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u : Fin 7, edge u v = 9 := by
    have : ∀ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u : Fin 7, edge u v = 3 := fun v _ => hindeg v
    rw [Finset.sum_congr rfl this]
    decide
  have hsplit_u : ∀ v : Fin 7, ∑ u : Fin 7, edge u v =
      edge 0 v + (∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u v) +
        (∑ u ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) := by
    intro v
    have h7 : ∑ u : Fin 7, edge u v =
        edge 0 v + edge 1 v + edge 2 v + edge 3 v + edge 4 v + edge 5 v + edge 6 v := by
      simp [Fin.sum_univ_succ]
      omega
    have h145 : ∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u v = edge 1 v + edge 4 v + edge 5 v := by
      simp [Finset.sum_insert, Finset.sum_singleton]
      omega
    have h236 : ∑ u ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v = edge 2 v + edge 3 v + edge 6 v := by
      simp [Finset.sum_insert, Finset.sum_singleton]
      omega
    omega
  have hAA : ∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u v = 3 := by
    have h14 : edge 1 4 + edge 4 1 = 1 := htour 1 4 (by decide)
    have h15 : edge 1 5 + edge 5 1 = 1 := htour 1 5 (by decide)
    have h45 : edge 4 5 + edge 5 4 = 1 := htour 4 5 (by decide)
    have hd1 := hdiag 1
    have hd4 := hdiag 4
    have hd5 := hdiag 5
    simp [Finset.sum_insert, Finset.sum_singleton]
    omega
  have hBA : ∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v = 6 := by
    have hsum : ∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u : Fin 7, edge u v =
        (∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), edge 0 v) +
        (∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), edge u v) +
        (∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) := by
      simp_rw [hsplit_u, Finset.sum_add_distrib]
    have h0A : ∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), edge 0 v = 0 :=
      Finset.sum_eq_zero hA_in
    omega
  have hAB_BA :
      (∑ u ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) +
      (∑ v ∈ ({1, 4, 5} : Finset (Fin 7)), ∑ u ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) = 9 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ u ∈ ({1, 4, 5} : Finset (Fin 7)),
        (∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v) +
        (∑ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge v u) = 3 := by
      intro u hu
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ v ∈ ({2, 3, 6} : Finset (Fin 7)), edge u v + edge v u = 1 := by
        intro v hv
        apply htour u v
        fin_cases hu <;> fin_cases hv <;> decide
      rw [Finset.sum_congr rfl h1]
      decide
    rw [Finset.sum_congr rfl hinner]
    decide
  omega
