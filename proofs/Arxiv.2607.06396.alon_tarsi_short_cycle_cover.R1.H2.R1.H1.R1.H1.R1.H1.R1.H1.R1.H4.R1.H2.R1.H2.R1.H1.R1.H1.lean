import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-
# Two pentagons and a perfect matching

Credit: @chaselario

In a triangle-free graph a chord of a pentagon is impossible. Thus every
matching edge joins the two cycles. Number the first cycle in walk order,
rotate the second to put the mate of vertex zero at zero, then reflect it
if necessary so that the mate of vertex one has index one or two.

The twelve remaining permutations have explicit even covers below. The
certificates use the row checker and transport lemma of the small-snark
ancestor reduction. The cost is 20 except in the Petersen case (21).
-/

open private edgePairs cycleEdges CheckedRows EvenCover transportRows from
  OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1

open Finset SimpleGraph

namespace PentagonCover

variable {V : Type} {F : SimpleGraph V}

lemma pentagon {x : V} {p : F.Walk x x} (hp : p.IsCycle) (hl : p.length = 5) :
    ∃ u : Fin 5 → V, Function.Injective u ∧
      (∀ i, F.Adj (u i) (u (i+1))) ∧ Set.range u = p.toSubgraph.verts := by
  let u : Fin 5 → V := fun i => p.getVert i.val
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show j.val ≤ p.length - 1 by omega) hij)
  · intro i
    have ha := p.adj_getVert_succ (i := i.val) (by omega)
    have hw : p.getVert 5 = p.getVert 0 := by rw [← hl, p.getVert_length, p.getVert_zero]
    fin_cases i
    · exact ha
    · exact ha
    · exact ha
    · exact ha
    · change F.Adj (p.getVert 4) (p.getVert 5) at ha
      rw [hw] at ha
      exact ha
  · ext v
    rw [p.mem_verts_toSubgraph]
    constructor
    · rintro ⟨i, rfl⟩
      exact p.getVert_mem_support _
    · intro hv
      obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases hn.eq_or_lt with rfl | h
      · exact ⟨0, p.getVert_zero.trans p.getVert_length.symm⟩
      · exact ⟨⟨n, by omega⟩, rfl⟩

lemma no_diagonal [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (hFG : F ≤ G) {u : Fin 5 → V} (ha : ∀ i, F.Adj (u i) (u (i+1)))
    {i j : Fin 5} (hg : G.Adj (u i) (u j)) (hf : ¬F.Adj (u i) (u j)) : False := by
  have steps : ∀ i j : Fin 5,
      i = j ∨ i+1 = j ∨ j+1 = i ∨ i+1+1 = j ∨ j+1+1 = i := by decide
  rcases steps i j with rfl | rfl | rfl | rfl | rfl
  · exact hg.ne rfl
  · exact hf (ha i)
  · exact hf (ha j).symm
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha i), hg, hFG (ha (i+1))⟩)
  · exact htri _ (is3Clique_triple_iff.mpr ⟨hFG (ha j), hg.symm, hFG (ha (j+1))⟩)

lemma align (u v : Fin 5 → V) (mate : V → V)
    (hcross : ∀ i, ∃ j, mate (u i) = v j)
    (hv : Function.Injective v) (he : ∀ i, F.Adj (v i) (v (i+1))) :
    ∃ w : Fin 5 → V, Function.Injective w ∧ (∀ i, F.Adj (w i) (w (i+1))) ∧
      Set.range w = Set.range v ∧ ∃ σ : Fin 5 → Fin 5, σ 0 = 0 ∧
        σ 1 ≤ 2 ∧ ∀ i, mate (u i) = w (σ i) := by
  choose f hf using hcross
  let a := f 0
  by_cases h : f 1 - a ≤ 2
  · refine ⟨fun i => v (a+i), fun _ _ e => add_left_cancel (hv e), ?_, ?_,
      fun i => f i - a, sub_self _, h, ?_⟩
    · intro i
      simp only [← add_assoc]
      exact he _
    · ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i-a, by simp⟩
    · intro i
      simp [hf]
  · have h' : ∀ x y : Fin 5, ¬x-y ≤ 2 → y-x ≤ 2 := by decide
    refine ⟨fun i => v (a-i), fun _ _ e => sub_right_injective (hv e), ?_, ?_,
      fun i => a - f i, sub_self _, h' _ _ h, ?_⟩
    · intro i
      have h1 := he (a-(i+1))
      rw [← sub_sub, sub_add_cancel] at h1
      simpa only [← sub_sub] using h1.symm
    · ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨a-i, by simp⟩
    · intro i
      simp [hf]

lemma match_pentagons [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    (mate : V → V) (hinv : Function.Involutive mate)
    (hnon : ∀ x, ¬F.Adj x (mate x)) (hG : ∀ a b, G.Adj a b ↔ F.Adj a b ∨ mate a=b)
    (rs : List (Σ a : V, F.Walk a a))
    (hcyc : ∀ p ∈ rs, p.2.IsCycle)
    (hdis : rs.Pairwise (fun p q => Disjoint p.2.toSubgraph.verts q.2.toSubgraph.verts))
    (hspan : ∀ x, ∃ p ∈ rs, x ∈ p.2.toSubgraph.verts)
    (hrs : rs.map (fun p => p.2.length) = [5,5]) :
    ∃ (u v : Fin 5 → V) (σ : Fin 5 → Fin 5),
      Function.Bijective (Fin.append u v) ∧ Function.Injective σ ∧ σ 0 = 0 ∧ σ 1 ≤ 2 ∧
      (∀ i, G.Adj (u i) (u (i+1))) ∧ (∀ i, G.Adj (v i) (v (i+1))) ∧
      (∀ i, G.Adj (u i) (v (σ i))) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q, rs = [p,q] := by
    obtain _ | ⟨p, _ | ⟨q, _ | ⟨r,t⟩⟩⟩ := rs <;> simp_all
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrs
  obtain ⟨u, hu, hau, hru⟩ := pentagon (hcyc p (by simp)) hrs.1
  obtain ⟨v, hv, hav, hrv⟩ := pentagon (hcyc q (by simp)) hrs.2
  have hFG : F ≤ G := fun _ _ h => (hG _ _).mpr (.inl h)
  have hparts (x : V) : x ∈ Set.range u ∨ x ∈ Set.range v := by
    rw [hru, hrv]
    obtain ⟨r, hr, hx⟩ := hspan x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  have hcross (i : Fin 5) : ∃ j, mate (u i) = v j := by
    rcases hparts (mate (u i)) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h := hnon (u i)
      rw [← hj] at h
      exact (no_diagonal htri hFG hau ((hG _ _).mpr (.inr hj.symm)) h).elim
    · exact ⟨j,hj.symm⟩
  obtain ⟨w, hw, haw, hrw, σ, h0, h1, hσ⟩ := align u v mate hcross hv hav
  refine ⟨u, w, σ, ⟨Fin.append_injective_iff.mpr ⟨hu, hw, ?_⟩, ?_⟩, ?_, h0, h1,
    fun i => hFG (hau i), fun i => hFG (haw i), fun i => (hG _ _).mpr (.inr (hσ i))⟩
  · have hd : Disjoint (Set.range u) (Set.range w) := by
      rw [hru, hrw, hrv]
      exact (List.pairwise_cons.mp hdis).1 q (by simp)
    intro i j e
    exact Set.disjoint_left.mp hd ⟨i, e⟩ ⟨j,rfl⟩
  · intro x
    have hx := hparts x
    rw [← hrw] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨j,rfl⟩
    · exact ⟨Fin.castAdd 5 i, Fin.append_left ..⟩
    · exact ⟨Fin.natAdd 5 j, Fin.append_right ..⟩
  · intro i j e
    apply hu
    apply hinv.injective
    rw [hσ,hσ,e]

def layout (σ : Fin 5 → Fin 5) : Finset (Sym2 (Fin 10)) :=
  edgePairs ((List.finRange 5).flatMap fun i =>
    [ (Fin.castAdd 5 i, Fin.castAdd 5 (i+1)),
      (Fin.natAdd 5 i, Fin.natAdd 5 (i+1)), (Fin.castAdd 5 i, Fin.natAdd 5 (σ i)) ])

def Covered (σ : Fin 5 → Fin 5) : Prop :=
  (layout σ).card = 15 ∧ ∃ rows : Fin 4 → Finset (Sym2 (Fin 10)), CheckedRows (layout σ) rows

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1234 : Covered ![0, 1, 2, 3, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 6, 7, 8, 9, 4, 3, 2, 1],
      cycleEdges [0, 5, 9, 8, 3, 4],
      cycleEdges [1, 6, 7, 2],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1243 : Covered ![0, 1, 2, 4, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 8, 7, 6, 5, 9, 3, 2, 1],
      cycleEdges [0, 5, 9, 8, 4, 3, 2, 7, 6, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1324 : Covered ![0, 1, 3, 2, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 6, 7, 8, 9, 4, 3, 2, 1],
      cycleEdges [0, 5, 9, 8, 2, 1, 6, 7, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1342 : Covered ![0, 1, 3, 4, 2] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 3, 9, 5, 6, 7, 8, 2, 1],
      cycleEdges [0, 5, 9, 8, 2, 3, 4, 7, 6, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1423 : Covered ![0, 1, 4, 2, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 8, 9, 5, 6, 7, 3, 2, 1],
      cycleEdges [0, 5, 9, 2, 3, 4, 8, 7, 6, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case1432 : Covered ![0, 1, 4, 3, 2] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 7, 6, 5, 9, 8, 3, 2, 1],
      cycleEdges [0, 5, 9, 2, 1, 6, 7, 8, 3, 4],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2134 : Covered ![0, 2, 1, 3, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 6, 7, 8, 9, 4, 3, 2, 1],
      cycleEdges [0, 4, 9, 5, 6, 2, 3, 8, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2143 : Covered ![0, 2, 1, 4, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 4, 8, 7, 6, 5, 9, 3, 2, 1],
      cycleEdges [0, 5, 9, 8, 4, 3, 2, 6, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2314 : Covered ![0, 2, 3, 1, 4] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 6, 7, 8, 9, 4, 3, 2, 1],
      cycleEdges [0, 4, 9, 5, 6, 3, 2, 8, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2341 : Covered ![0, 2, 3, 4, 1] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 9, 8, 7, 6, 4, 3, 2, 1],
      cycleEdges [0, 4, 6, 5, 9, 3, 2, 8, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2413 : Covered ![0, 2, 4, 1, 3] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 6, 3, 2, 1],
      cycleEdges [3, 6, 7, 8, 4],
      cycleEdges [0, 5, 9, 8, 4],
      cycleEdges [1, 7, 8, 9, 2]], ?_⟩
  unfold CheckedRows
  decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem case2431 : Covered ![0, 2, 4, 3, 1] := by
  refine ⟨by decide,
    ![cycleEdges [0, 5, 9, 8, 7, 6, 4, 3, 2, 1],
      cycleEdges [0, 4, 6, 5, 9, 2, 3, 8, 7, 1],
      cycleEdges [],
      cycleEdges []], ?_⟩
  unfold CheckedRows
  decide

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 5000000 in
lemma all_layouts (σ : Fin 5 → Fin 5) (hσ : Function.Injective σ)
    (h0 : σ 0 = 0) (h1 : σ 1 ≤ 2) : Covered σ := by
  have hne (a b : Fin 5) (hab : a ≠ b) : σ a ≠ σ b := hσ.ne hab
  have h01 := hne 0 1 (by decide)
  have h02 := hne 0 2 (by decide)
  have h03 := hne 0 3 (by decide)
  have h04 := hne 0 4 (by decide)
  have h12 := hne 1 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have h14 := hne 1 4 (by decide)
  have h23 := hne 2 3 (by decide)
  have h24 := hne 2 4 (by decide)
  have h34 := hne 3 4 (by decide)
  have hx : σ = ![0, 1, 2, 3, 4] ∨
      σ = ![0, 1, 2, 4, 3] ∨
      σ = ![0, 1, 3, 2, 4] ∨
      σ = ![0, 1, 3, 4, 2] ∨
      σ = ![0, 1, 4, 2, 3] ∨
      σ = ![0, 1, 4, 3, 2] ∨
      σ = ![0, 2, 1, 3, 4] ∨
      σ = ![0, 2, 1, 4, 3] ∨
      σ = ![0, 2, 3, 1, 4] ∨
      σ = ![0, 2, 3, 4, 1] ∨
      σ = ![0, 2, 4, 1, 3] ∨
      σ = ![0, 2, 4, 3, 1] := by
    have aux : ∀ a b c d : Fin 5, a ≤ 2 → 0 ≠ a → 0 ≠ b → 0 ≠ c → 0 ≠ d →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ![0, a, b, c, d] = (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 2, 4, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 3, 2, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 3, 4, 2] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 4, 2, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 1, 4, 3, 2] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 1, 3, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 3, 1, 4] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 3, 4, 1] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 4, 1, 3] : Fin 5 → Fin 5) ∨
        ![0, a, b, c, d] = (![0, 2, 4, 3, 1] : Fin 5 → Fin 5) := by decide
    have he : σ = ![0, σ 1, σ 2, σ 3, σ 4] := by
      funext i
      fin_cases i <;> first | exact h0 | rfl
    rw [h0] at h01 h02 h03 h04
    have h := aux _ _ _ _ h1 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    exact he.symm ▸ h
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case1234
  · exact case1243
  · exact case1324
  · exact case1342
  · exact case1423
  · exact case1432
  · exact case2134
  · exact case2143
  · exact case2314
  · exact case2341
  · exact case2413
  · exact case2431

lemma realize [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : Fin 5 → V} {σ : Fin 5 → Fin 5}
    (hf : Function.Bijective (Fin.append u v)) (hσ : Function.Injective σ)
    (h0 : σ 0 = 0) (h1 : σ 1 ≤ 2)
    (ha : ∀ i, G.Adj (u i) (u (i+1))) (hb : ∀ i, G.Adj (v i) (v (i+1)))
    (hm : ∀ i, G.Adj (u i) (v (σ i))) (hreg : ∀ x, G.degree x = 3) :
    EvenCover G := by
  let f : Fin 10 ↪ V := ⟨Fin.append u v, hf.1⟩
  have hc : Fintype.card V = 10 := by
    simpa using Fintype.card_congr (Equiv.ofBijective (Fin.append u v) hf).symm
  have hedge := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, sum_const, card_univ, hc, smul_eq_mul] at hedge
  obtain ⟨hsize, rows, hcheck⟩ := all_layouts σ hσ h0 h1
  refine transportRows G f ?_ hcheck
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_map, hsize]; omega)
  intro e he
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp he
  simp only [layout, edgePairs, List.mem_toFinset, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at ha'
  obtain ⟨p, ⟨i, _, hi⟩, rfl⟩ := ha'
  change s(Fin.append u v p.1, Fin.append u v p.2) ∈ G.edgeFinset
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rcases hi with rfl | rfl | rfl
  · simpa only [Fin.append_left] using ha i
  · simpa only [Fin.append_right] using hb i
  · simpa only [Fin.append_left, Fin.append_right] using hm i

end PentagonCover

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V inst dec G F hdec mate rs hcyc hdis hspan _ hmate _ hnon hG htri hreg _ _ hrs
  obtain ⟨u, v, σ, hf, hσ, h0, h1, hu, hv, hm⟩ :=
    PentagonCover.match_pentagons htri mate hmate hnon hG rs hcyc hdis hspan hrs
  exact PentagonCover.realize hf hσ h0 h1 hu hv hm hreg
