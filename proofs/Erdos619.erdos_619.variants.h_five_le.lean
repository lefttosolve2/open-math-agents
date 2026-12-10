import FormalConjectures.ErdosProblems.«619»

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

private lemma indep_dominates (G : SimpleGraph V) (C : Finset V) :
    ∃ S ⊆ C, G.IsIndepSet (S : Set V) ∧ ∀ v ∈ C, v ∈ S ∨ ∃ x ∈ S, G.Adj v x := by
  classical
  obtain ⟨S, hS, h⟩ := exists_max_image (C.powerset.filter fun S : Finset V => G.IsIndepSet S)
    card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hS h
  refine ⟨S, hS.1, hS.2, fun v hv => ?_⟩
  by_contra! hn
  have := h _ ⟨insert_subset hv hS.1, by
    rw [coe_insert]; exact hS.2.insert fun b hb _ => ⟨hn.2 b hb, fun e => hn.2 b hb e.symm⟩⟩
  simpa [card_insert_of_notMem hn.1] using this

private lemma adj_le_one {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.edist x y ≤ 1 :=
  edist_le_one_iff_adj_or_eq.2 (.inl h)

private lemma via {G : SimpleGraph V} {x y z : V} {a b : ℕ∞}
    (hxy : G.edist x y ≤ a) (hyz : G.edist y z ≤ b) : G.edist x z ≤ a + b :=
  G.edist_triangle.trans (add_le_add hxy hyz)

private lemma small_dominating [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ C : Finset V, 2 * #C ≤ Fintype.card V + 1 ∧ ∀ v, ∃ c ∈ C, G.edist v c ≤ 1 := by
  obtain ⟨S, -, hi, hs⟩ := indep_dominates G univ
  have := card_add_card_compl S
  by_cases hc : 2 * #S ≤ Fintype.card V + 1
  · refine ⟨S, hc, fun v => ?_⟩
    rcases hs v (mem_univ _) with h | ⟨c, hc, h⟩
    · exact ⟨v, h, by simp⟩
    · exact ⟨c, hc, adj_le_one h⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine ⟨Sᶜ, by omega, fun v => ?_⟩
  by_cases hv : v ∈ S
  · obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, mem_compl.2 fun h => hi hv h hw.ne hw, adj_le_one hw⟩
  · exact ⟨v, mem_compl.2 hv, by simp⟩

private def starEdges (p : V) (S : Finset V) : Finset (Sym2 V) :=
  S.image fun x => s(p, x)

private def extend (G : SimpleGraph V) (F : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊔ fromEdgeSet F

private lemma star_cliqueFree {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {p : V} {S : Finset V} (hp : p ∉ S) (hi : G.IsIndepSet (S : Set V))
    (hfar : ∀ x ∈ S, 2 < G.edist p x) :
    (extend G (starEdges p S)).CliqueFree 3 := by
  intro T hT
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.1 hT
  have h3 a b c (h : G.Adj a b) (h' : G.Adj a c) (h'' : G.Adj b c) : False :=
    hG _ (is3Clique_triple_iff.2 ⟨h, h', h''⟩)
  have h2 a b (h : G.Adj p a) (h' : G.Adj a b) (hb : b ∈ S) : False :=
    (hfar b hb).not_ge (via (adj_le_one h) (adj_le_one h'))
  have h1 a b (ha : a ∈ S) (hb : b ∈ S) (h : G.Adj a b) : False := hi ha hb h.ne h
  simp only [extend, starEdges, sup_adj, fromEdgeSet_adj, coe_image] at hxy hxz hyz
  grind [SimpleGraph.adj_symm, SimpleGraph.irrefl, Sym2.eq_iff]

private lemma extend_union (G : SimpleGraph V) (E F : Finset (Sym2 V)) :
    extend G (E ∪ F) = extend (extend G E) F := by
  simp [extend, sup_assoc]

private lemma close_centers (C : Finset V) (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    ∃ F : Finset (Sym2 V), #F ≤ #C - 1 ∧ (extend G F).CliqueFree 3 ∧
      ∀ x ∈ C, ∀ y ∈ C, (extend G F).edist x y ≤ 3 := by
  induction C using strongInductionOn generalizing G with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | ⟨p, hpC⟩
    · exact ⟨∅, by simp, by simpa [extend], by simp⟩
    obtain ⟨S, hSA, hInd, hdom⟩ := indep_dominates G (C.filter fun x => 2 < G.edist p x)
    have hfar (x) (hx : x ∈ S) : 2 < G.edist p x := (mem_filter.1 (hSA hx)).2
    have hpS : p ∉ S := fun h => by simpa using hfar p h
    let H := extend G (starEdges p S)
    have hle : G ≤ H := le_sup_left
    have hstep (x) (hx : x ∈ S) : H.Adj p x := .inr ⟨mem_image_of_mem _ hx, by rintro rfl; exact hpS hx⟩
    have hnear (x) (hx : x ∈ C) : H.edist p x ≤ 2 := by
      by_cases hf : 2 < G.edist p x
      · rcases hdom x (mem_filter.2 ⟨hx, hf⟩) with hs | ⟨z, hz, hxz⟩
        · exact (adj_le_one (hstep x hs)).trans (by decide)
        · exact via (adj_le_one (hstep z hz)) (adj_le_one (hle hxz.symm))
      · exact (edist_anti hle).trans (not_lt.1 hf)
    have hD (x) (hx : x ∈ insert p S) : H.edist x p ≤ 1 := by
      rcases mem_insert.1 hx with rfl | h
      · simp
      · exact adj_le_one (hstep x h).symm
    have hDC : insert p S ⊆ C := insert_subset hpC (hSA.trans (filter_subset _ _))
    obtain ⟨F, hF, hFtri, hFdist⟩ :=
      ih _ (sdiff_ssubset hDC (insert_nonempty _ _)) H (star_cliqueFree hG hpS hInd hfar)
    refine ⟨starEdges p S ∪ F, ?_, by rwa [extend_union], ?_⟩
    · have := card_union_le (starEdges p S) F
      have : #(starEdges p S) ≤ #S := card_image_le
      have := card_sdiff_add_card_eq_card hDC
      rw [card_insert_of_notMem hpS] at this
      omega
    rw [extend_union]
    intro x hx y hy
    have hK : H ≤ extend H F := le_sup_left
    by_cases hxD : x ∈ insert p S
    · exact (edist_anti hK).trans (via (hD x hxD) (hnear y hy))
    by_cases hyD : y ∈ insert p S
    · rw [edist_comm]
      exact (edist_anti hK).trans (via (hD y hyD) (hnear x hx))
    exact hFdist x (mem_sdiff.2 ⟨hx, hxD⟩) y (mem_sdiff.2 ⟨hy, hyD⟩)

theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.h_five_le := by
  intro V _ G hG htri
  classical
  obtain ⟨C, hC, hdom⟩ := small_dominating G hG
  obtain ⟨F, hF, hFtri, hFdist⟩ := close_centers C G htri
  have hle : G ≤ extend G F := le_sup_left
  have : Erdos619.minNewEdges 5 G ≤ #F :=
    le_trans (Nat.sInf_le ⟨_, hle, hFtri, ediam_le_of_edist_le fun u v => ?_, rfl⟩)
      ((Set.ncard_le_ncard fun e he => by simp_all [extend]).trans_eq (Set.ncard_coe_finset F))
  · have := Fintype.card_pos_iff.2 hG.nonempty
    rw [le_div_iff₀ two_pos, le_sub_iff_add_le]
    norm_cast
    omega
  obtain ⟨x, hx, hux⟩ := hdom u
  obtain ⟨y, hy, hvy⟩ := hdom v
  rw [edist_comm] at hvy
  exact via (via ((edist_anti hle).trans hux) (hFdist x hx y hy)) ((edist_anti hle).trans hvy)

