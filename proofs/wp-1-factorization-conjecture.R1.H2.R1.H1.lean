import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hall

open Finset

private theorem reg_hall {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (reg : G.IsRegularOfDegree k) :
    ∀ s : Set V, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  intro s
  let t := (Set.toFinite s).toFinset
  let u := t.biUnion (fun x => G.neighborFinset x)
  have htu : (u : Set V) = ⋃ x ∈ s, G.neighborSet x := by
    ext v
    simp [u, t]
  rw [← htu, Set.ncard_coe_finset]
  have hs : (t : Set V) = s := by ext x; simp [t]
  rw [← hs, Set.ncard_coe_finset]
  let A := t.sigma (fun x => G.neighborFinset x)
  let B := u.sigma (fun x => G.neighborFinset x)
  have hinj : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun a : Sigma (fun _ : V => V) => ⟨a.2, a.1⟩)
    · intro a ha
      obtain ⟨hat, hav⟩ := Finset.mem_sigma.mp ha
      exact Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨a.1, hat, hav⟩,
        G.mem_neighborFinset _ _ |>.mpr ((G.mem_neighborFinset _ _).mp hav).symm⟩
    · intro a _ b _ hab
      exact (congrArg (fun z : Sigma (fun _ : V => V) => (⟨z.2,z.1⟩ : Sigma (fun _ : V => V))) hab)
  have card : ∀ F : Finset V,
      (F.sigma (fun x => G.neighborFinset x)).card = F.card * k := by
    intro F
    simp only [Finset.card_sigma, SimpleGraph.card_neighborFinset_eq_degree, reg.degree_eq,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  exact Nat.le_of_mul_le_mul_right (by simpa only [A, B, card] using hinj) hk
private theorem perfect_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    (M : G.Subgraph) [DecidableRel M.spanningCoe.Adj] (hM : M.IsPerfectMatching) (v : V) :
    M.spanningCoe.degree v = 1 := by
  classical
  obtain ⟨w, hw, hu⟩ := hM.1 (hM.2 v)
  have he : M.spanningCoe.neighborFinset v = {w} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw,
      fun b hb => hu b ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_singleton]

private theorem matching_edges_apart {V : Type} {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) {e f : Sym2 V} (he : e ∈ M.spanningCoe.edgeSet)
    (hf : f ∈ M.spanningCoe.edgeSet) {v : V} (hv : v ∈ e) (hw : v ∈ f) : e = f := by
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp hw
  rw [hb, SimpleGraph.mem_edgeSet] at he
  rw [hc, SimpleGraph.mem_edgeSet] at hf
  rw [hb, hc, hM.eq_of_adj_left he hf]

private theorem add_matching_color {V : Type} {G : SimpleGraph V}
    (M : G.Subgraph) (hM : M.IsMatching) {k : ℕ}
    (d : (G \ M.spanningCoe).lineGraph.Coloring (Fin k)) :
    Nonempty (G.lineGraph.Coloring (Fin (k+1))) := by
  classical
  let rest (e : G.edgeSet) (h : e.val ∉ M.spanningCoe.edgeSet) : (G \ M.spanningCoe).edgeSet :=
    ⟨e.val, by rw [SimpleGraph.edgeSet_sdiff]; exact ⟨e.prop, h⟩⟩
  let col (e : G.edgeSet) : Fin (k+1) :=
    if h : e.val ∈ M.spanningCoe.edgeSet then 0 else (d (rest e h)).succ
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro e f h
  obtain ⟨hn, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
  intro hcol
  by_cases he : e.val ∈ M.spanningCoe.edgeSet <;> by_cases hf : f.val ∈ M.spanningCoe.edgeSet
  · exact hn (Subtype.ext (matching_edges_apart M hM he hf hv hw))
  · exact Fin.succ_ne_zero _ (by simpa only [col, he, hf, dite_true, dite_false] using hcol.symm)
  · exact Fin.succ_ne_zero _ (by simpa only [col, he, hf, dite_true, dite_false] using hcol)
  · have hadd := SimpleGraph.lineGraph_adj_iff_exists.mpr
      (show rest e he ≠ rest f hf ∧ ∃ x, x ∈ (rest e he).val ∧ x ∈ (rest f hf).val from
        ⟨fun h => hn (Subtype.ext (congrArg (fun x : (G \ M.spanningCoe).edgeSet => x.val) h)), v, hv, hw⟩)
    exact d.map_adj hadd ((Fin.succ_injective k) (by simpa only [col, he, hf, dite_false] using hcol))

private theorem regular_bip_colors {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] {p q : Set V} (bip : G.IsBipartiteWith p q) (reg : G.IsRegularOfDegree k) :
    Nonempty (G.lineGraph.Coloring (Fin k)) := by
  classical
  induction k generalizing G with
  | zero =>
    have he (z : Sym2 V) : z ∉ G.edgeSet := by
      refine Sym2.inductionOn z fun a b hab => ?_
      have hn : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr (G.mem_edgeSet.mp hab)
      have hh := Finset.card_pos.mpr ⟨b, hn⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, reg.degree_eq] at hh
      omega
    letI : IsEmpty G.edgeSet := ⟨fun e => he _ e.prop⟩
    exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := G.exists_isPerfectMatching_of_forall_ncard_le bip
      (reg_hall G (Nat.succ_pos k) reg)
    let G' := G \ M.spanningCoe
    have hb' : G'.IsBipartiteWith p q :=
      ⟨bip.1, fun {_ _} h => bip.2 h.1⟩
    have hr' : G'.IsRegularOfDegree k := by
      intro v
      have hs : M.spanningCoe.neighborFinset v ⊆ G.neighborFinset v := by
        intro w hw
        exact (G.mem_neighborFinset _ _).mpr (M.adj_sub ((M.spanningCoe.mem_neighborFinset _ _).mp hw))
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      change ((G \ M.spanningCoe).neighborFinset v).card = k
      rw [SimpleGraph.neighborFinset_sdiff, Finset.card_sdiff_of_subset hs,
        SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        reg.degree_eq, perfect_degree M hM]
      omega
    obtain ⟨d⟩ := ih G' hb' hr'
    exact add_matching_color M hM.1 d

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ _ _ G _ hr _ hb
  obtain ⟨p, q, hpq⟩ := SimpleGraph.IsBipartite.exists_isBipartiteWith hb
  exact regular_bip_colors k G hpq hr
