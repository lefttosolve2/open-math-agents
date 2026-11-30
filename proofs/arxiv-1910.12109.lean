import OMAStatements.S_arxiv_1910_12109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_12109.main := by
  classical
  intro V G hD hC f hI
  have hinj := f.injective
  -- vertices adjacent to some vertex of the independent 4-set get colour `true`
  refine ⟨SimpleGraph.Coloring.mk (fun v => if ∃ i, G.Adj v (f i) then (1 : Fin 2) else 0) ?_⟩
  intro u v huv
  -- a vertex adjacent to one vertex of the set misses at most one other
  have three : ∀ w i, G.Adj w (f i) → ∀ j k, j ≠ k → G.Adj w (f j) ∨ G.Adj w (f k) := by
    intro w i hwi j k hjk
    by_contra! h
    have hij : i ≠ j := fun e => h.1 (e ▸ hwi)
    have hik : i ≠ k := fun e => h.2 (e ▸ hwi)
    exact hC w (f i) (f j) (f k) (fun e => hjk (hinj e)) hwi h.1 h.2 (hI i j) (hI i k) (hI j k)
  by_cases hu : ∃ i, G.Adj u (f i) <;> by_cases hv : ∃ i, G.Adj v (f i) <;>
    simp only [hu, hv, if_true, if_false, ne_eq, not_false_eq_true, zero_ne_one, one_ne_zero]
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    -- among the four vertices, two are adjacent to both u and v
    have miss : ∀ w i, G.Adj w (f i) →
        (Finset.univ.filter (fun j : Fin 4 => ¬ G.Adj w (f j))).card ≤ 1 := by
      intro w i hwi
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab
      rcases three w i hwi a b hab with h | h
      · exact ha h
      · exact hb h
    have key : ∃ a b : Fin 4, a ≠ b ∧ G.Adj u (f a) ∧ G.Adj v (f a) ∧ G.Adj u (f b) ∧ G.Adj v (f b) := by
      have hsub : Finset.univ.filter (fun j : Fin 4 => ¬ (G.Adj u (f j) ∧ G.Adj v (f j))) ⊆
          Finset.univ.filter (fun j : Fin 4 => ¬ G.Adj u (f j)) ∪
          Finset.univ.filter (fun j : Fin 4 => ¬ G.Adj v (f j)) := by
        intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
      have hbad := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hu1 := miss u i hi
      have hv1 := miss v j hj
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (fun j : Fin 4 => G.Adj u (f j) ∧ G.Adj v (f j))
      simp only [Finset.card_univ, Fintype.card_fin] at hsplit
      have hgood : 1 < (Finset.univ.filter (fun j : Fin 4 => G.Adj u (f j) ∧ G.Adj v (f j))).card := by
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgood
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact ⟨a, b, hab, ha.1, ha.2, hb.1, hb.2⟩
    obtain ⟨a, b, hab, ua, va, ub, vb⟩ := key
    exact fun _ => hD u v (f a) (f b) (fun e => hab (hinj e)) huv ua ub va vb (hI a b)
  · push Not at hu hv
    exact fun _ => hC u v (f 0) (f 1) (fun e => absurd (hinj e) (by decide)) huv (hu 0) (hu 1) (hv 0) (hv 1) (hI 0 1)
