import FormalConjectures.Wikipedia.RamseyNumbers

/-
Greenwood and Gleason, *Combinatorial Relations and Chromatic Graphs* (1955),
https://doi.org/10.4153/CJM-1955-001-4.

The upper bound uses the neighborhood and degree-parity argument from the
incumbent proof. For the lower bound, translations in the Paley graph move
every possible four-clique to one containing zero. The certificates rule
out such a clique in the graph and in its complement.
-/

open SimpleGraph Finset RamseyNumbers

namespace OMA.R44

private lemma r2 (m : ℕ) : IsGraphRamsey m 2 m := fun G ⟨h, hc⟩ => by
  rw [cliqueFree_two] at h
  subst G
  exact hc univ (by simp [isNClique_iff])

private lemma deg {n r k l : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : IsGraphRamsey r k l) (h : G.CliqueFree (k + 1)) (hc : Gᶜ.CliqueFree l)
    (v : Fin n) : G.degree v < r := by
  classical
  by_contra! hle
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (s := G.neighborFinset v) (α := Fin r) (by simpa using hle)
  refine hr (G.comap e) ⟨fun s hs => h _ ((hs.map.mono (map_comap_le e G)).insert (a := v) ?_), ?_⟩
  · simp only [forall_mem_map]
    exact fun i _ => (G.mem_neighborFinset v _).1 (he ⟨i, rfl⟩)
  · exact hc.comap (Embedding.complEquiv (Embedding.comap e G)).isContained

private lemma diagonal {r k : ℕ} (h : IsGraphRamsey (r + 1) k (k + 1)) :
    IsGraphRamsey (2 * r + 2) (k + 1) (k + 1) := fun G ⟨hG, hc⟩ => by
  classical
  have := deg G h hG hc 0
  have hd := deg Gᶜ h hc (by simpa using hG) 0
  rw [degree_compl, Fintype.card_fin] at hd
  omega

private lemma r34 : IsGraphRamsey 9 3 4 := fun G ⟨h, hc⟩ => by
  classical
  have d (v : Fin 9) : G.degree v = 3 := by
    have := deg G (r2 4) h hc v
    have hd := deg Gᶜ (diagonal (r := 2) (r2 3)) hc (by simpa using h) v
    rw [degree_compl, Fintype.card_fin] at hd
    omega
  have hh := G.sum_degrees_eq_twice_card_edges
  simp [d] at hh
  omega

private abbrev P : SimpleGraph (Fin 17) := circulantGraph {1, 2, 4, 8, 9, 13, 15, 16}

local instance : DecidableRel Pᶜ.Adj := Compl.adjDecidable _ P

private lemma anchored {G : SimpleGraph (Fin 17)}
    (move : ∀ x y a, G.Adj (x + a) (y + a) ↔ G.Adj x y)
    (cert : ∀ b c d, ¬ G.IsNClique 4 {0, b, c, d}) : G.CliqueFree 4 := by
  intro s hs
  obtain ⟨a, b, c, d, _, _, _, _, _, _, rfl⟩ := card_eq_four.mp hs.card_eq
  let e := (Equiv.addRight (-a)).toEmbedding
  have ht := (hs.map (f := e)).mono
    ((map_le_iff_le_comap e G G).2 fun x y => (move x y (-a)).2)
  exact cert (e b) (e c) (e d) (by simpa [e] using ht)

set_option maxRecDepth 10000 in
private lemma lower : ¬ IsGraphRamsey 17 4 4 := fun h =>
  h P ⟨anchored (fun _ _ _ => circulantGraph_adj_translate) (by decide +kernel),
    anchored (fun x y a => by
      simp only [compl_adj, ne_eq, add_left_inj, circulantGraph_adj_translate])
      (by decide +kernel)⟩

end OMA.R44

open OMA.R44 in
theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_four_four := by
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨diagonal (r := 8) r34, fun n hn => ?_⟩
  by_contra! h
  exact lower (monotone_nat_of_le_succ (f := fun n => IsGraphRamsey n 4 4)
    (fun n => IsGraphRamsey.succ n 4 4)
    (show n ≤ 17 by omega) hn)

