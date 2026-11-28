import OMAReductions.R_erdos_811_R1
import Mathlib

theorem OMA.solution : OMA.R_erdos_811_R1.H1 := by
  intro n hn c hc
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun v w : Fin n => c s(v, w) = 0)
  have hdeg : ∀ v : Fin n, G.degree v = n / 6 := by
    intro v
    rw [← hc v 0, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, G,
      SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨h1.symm, h2⟩
      · exact ⟨h1.symm, by rw [Sym2.eq_swap]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, Or.inl h2⟩
  have h := G.even_card_odd_degree_vertices
  have hall : (Finset.univ.filter fun v : Fin n => Odd (G.degree v)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro v _
    rw [hdeg v]
    exact Nat.odd_iff.mpr (by omega)
  rw [hall, Finset.card_univ, Fintype.card_fin] at h
  exact absurd h (by rw [Nat.even_iff]; omega)
