import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

/-!
# Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1.H1`

In a bridgeless cubic graph `G` with a perfect matching `N` whose complementary 2-factor `H = G - N`
has exactly two odd cycles `C₁, C₂` joined by an edge `xy ∈ N`, pairing the remaining vertices of
`C₁` and `C₂` and all even cycles of `H` along consecutive edges together with `xy` yields a perfect
matching `M₁` meeting `N` only in `xy`. Plesník's theorem supplies a perfect matching `M₂` avoiding
`xy`, so `(N, M₁, M₂)` has no edge common to all three.
-/

open SimpleGraph
open OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

section Helper

variable {V : Type} [DecidableEq V]

private lemma odd_cycle_involution {H : SimpleGraph V} {u : V} {p : H.Walk u u}
    (hp : p.IsCycle) (hodd : Odd p.length) :
    ∃ f : V → V,
      (∀ v ∈ p.toSubgraph.verts, v ≠ u →
        f v ∈ p.toSubgraph.verts ∧ f v ≠ u ∧ f (f v) = v ∧ H.Adj v (f v)) := by
  classical
  let idx : V → ℕ := fun v =>
    if h : ∃ i, i < p.length ∧ p.getVert i = v then Nat.find h else 0
  have hidx_getVert : ∀ i, i < p.length → idx (p.getVert i) = i := by
    intro i hi
    have h : ∃ j, j < p.length ∧ p.getVert j = p.getVert i := ⟨i, hi, rfl⟩
    have hspec := Nat.find_spec h
    simp only [idx, dif_pos h]
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hspec.2
  have hmem_iff : ∀ v, v ∈ p.toSubgraph.verts ↔ ∃ i, i < p.length ∧ p.getVert i = v := by
    intro v
    rw [Walk.verts_toSubgraph, Set.mem_ofPred_eq]
    constructor
    · intro hv
      obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact ⟨i, hlt, hget⟩
      · exact ⟨0, hp.three_le_length.trans_lt' (by omega), by simpa using hget⟩
    · rintro ⟨i, _, rfl⟩
      exact Walk.getVert_mem_support p i
  let pairIdx : ℕ → ℕ := fun i => if i % 2 = 1 then i + 1 else i - 1
  let f : V → V := fun v => p.getVert (pairIdx (idx v))
  refine ⟨f, fun v hv hvu => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hmem_iff v).mp hv
  have hi0 : 0 < i := by
    by_contra h0
    have hiz : i = 0 := by omega
    subst hiz
    exact hvu (Walk.getVert_zero p)
  have hlen : 3 ≤ p.length := hp.three_le_length
  rcases hodd with ⟨k, hk⟩
  have hpi_lt : pairIdx i < p.length := by
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 1
    · rw [if_pos hpar]; omega
    · rw [if_neg hpar]; omega
  have hpi_ne0 : pairIdx i ≠ 0 := by
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 1
    · rw [if_pos hpar]; omega
    · rw [if_neg hpar]; omega
  have hpair_inv : pairIdx (pairIdx i) = i := by
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 1
    · rw [if_pos hpar, if_neg (by omega)]; omega
    · rw [if_neg hpar, if_pos (by omega)]; omega
  have hfv : f (p.getVert i) = p.getVert (pairIdx i) := by
    simp only [f, hidx_getVert i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfv]
    exact (hmem_iff _).mpr ⟨pairIdx i, hpi_lt, rfl⟩
  · rw [hfv]
    intro heq
    have h0 : p.getVert (pairIdx i) = p.getVert 0 := by simpa using heq
    exact hpi_ne0 (hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h0)
  · rw [hfv]
    simp only [f, hidx_getVert (pairIdx i) hpi_lt, hpair_inv]
  · rw [hfv]
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 1
    · rw [if_pos hpar]
      exact p.adj_getVert_succ hi
    · rw [if_neg hpar]
      have hlt : i - 1 < p.length := by omega
      have hsucc : i - 1 + 1 = i := by omega
      have hadj := p.adj_getVert_succ hlt
      rw [hsucc] at hadj
      exact hadj.symm

private lemma even_cycle_involution {H : SimpleGraph V} {u : V} {p : H.Walk u u}
    (hp : p.IsCycle) (heven : Even p.length) :
    ∃ f : V → V,
      (∀ v ∈ p.toSubgraph.verts, f v ∈ p.toSubgraph.verts ∧ f (f v) = v ∧ H.Adj v (f v)) := by
  classical
  let idx : V → ℕ := fun v =>
    if h : ∃ i, i < p.length ∧ p.getVert i = v then Nat.find h else 0
  have hidx_getVert : ∀ i, i < p.length → idx (p.getVert i) = i := by
    intro i hi
    have h : ∃ j, j < p.length ∧ p.getVert j = p.getVert i := ⟨i, hi, rfl⟩
    have hspec := Nat.find_spec h
    simp only [idx, dif_pos h]
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hspec.2
  have hmem_iff : ∀ v, v ∈ p.toSubgraph.verts ↔ ∃ i, i < p.length ∧ p.getVert i = v := by
    intro v
    rw [Walk.verts_toSubgraph, Set.mem_ofPred_eq]
    constructor
    · intro hv
      obtain ⟨i, hget, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact ⟨i, hlt, hget⟩
      · exact ⟨0, hp.three_le_length.trans_lt' (by omega), by simpa using hget⟩
    · rintro ⟨i, _, rfl⟩
      exact Walk.getVert_mem_support p i
  let pairIdx : ℕ → ℕ := fun i => if i % 2 = 0 then i + 1 else i - 1
  let f : V → V := fun v => p.getVert (pairIdx (idx v))
  refine ⟨f, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hmem_iff v).mp hv
  rcases heven with ⟨k, hk⟩
  have hpi_lt : pairIdx i < p.length := by
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 0
    · rw [if_pos hpar]; omega
    · rw [if_neg hpar]; omega
  have hpair_inv : pairIdx (pairIdx i) = i := by
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 0
    · rw [if_pos hpar, if_neg (by omega)]; omega
    · rw [if_neg hpar, if_pos (by omega)]; omega
  have hfv : f (p.getVert i) = p.getVert (pairIdx i) := by
    simp only [f, hidx_getVert i hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfv]
    exact (hmem_iff _).mpr ⟨pairIdx i, hpi_lt, rfl⟩
  · rw [hfv]
    simp only [f, hidx_getVert (pairIdx i) hpi_lt, hpair_inv]
  · rw [hfv]
    dsimp [pairIdx]
    by_cases hpar : i % 2 = 0
    · rw [if_pos hpar]
      exact p.adj_getVert_succ hi
    · rw [if_neg hpar]
      have hlt : i - 1 < p.length := by omega
      have hsucc : i - 1 + 1 = i := by omega
      have hadj := p.adj_getVert_succ hlt
      rw [hsucc] at hadj
      exact hadj.symm

end Helper

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ hcub hbr N hN hodd2 ⟨x, y, hNxy, hox, hoy, hne⟩
  set H := G.deleteEdges N.edgeSet with hHdef
  have hdeg : ∀ v, H.degree v = 2 := degree_deleteEdges_eq_two hcub hN
  have hcyc : H.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree, hdeg]
  have hnonempty_nb : ∀ v, (H.neighborSet v).Nonempty := by
    intro v
    have hcard : (H.neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree, hdeg]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
    exact ⟨w, (mem_neighborFinset H v w).mp hw⟩
  set cx := H.connectedComponentMk x
  set cy := H.connectedComponentMk y
  have hxy_ne : x ≠ y := fun h => hne (by simp [cx, cy, h])
  have heven_other : ∀ c : H.ConnectedComponent, c ≠ cx → c ≠ cy → Even c.supp.ncard := by
    intro c hcx hcy
    rw [← Nat.not_odd_iff_even]
    intro hoc
    let S : Set H.ConnectedComponent := {d | Odd d.supp.ncard}
    have hsub : ({cx, cy, c} : Set H.ConnectedComponent) ⊆ S := by
      intro d hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl
      · exact hox
      · exact hoy
      · exact hoc
    have hcard3 : ({cx, cy, c} : Set H.ConnectedComponent).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [hcy.symm]
      · simp [hne, hcx.symm]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    have hS : S.ncard = 2 := hodd2
    omega
  obtain ⟨px, hpx, hpx_verts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      ((ConnectedComponent.mem_supp_iff cx x).mpr rfl) (hnonempty_nb x)
  have hpx_odd : Odd px.length := by
    rw [← IsCycle_ncard_verts hpx, hpx_verts]; exact hox
  obtain ⟨fx, hfx⟩ := odd_cycle_involution hpx hpx_odd
  obtain ⟨py, hpy, hpy_verts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      ((ConnectedComponent.mem_supp_iff cy y).mpr rfl) (hnonempty_nb y)
  have hpy_odd : Odd py.length := by
    rw [← IsCycle_ncard_verts hpy, hpy_verts]; exact hoy
  obtain ⟨fy, hfy⟩ := odd_cycle_involution hpy hpy_odd
  have heven_f : ∀ c : H.ConnectedComponent, c ≠ cx → c ≠ cy →
      ∃ fc : V → V, ∀ v ∈ c.supp, fc v ∈ c.supp ∧ fc (fc v) = v ∧ H.Adj v (fc v) := by
    intro c hcx hcy
    obtain ⟨u, hu⟩ := c.nonempty_supp
    obtain ⟨pc, hpc, hpc_verts⟩ :=
      hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hu (hnonempty_nb u)
    have hpc_even : Even pc.length := by
      rw [← IsCycle_ncard_verts hpc, hpc_verts]; exact heven_other c hcx hcy
    obtain ⟨fc, hfc⟩ := even_cycle_involution hpc hpc_even
    refine ⟨fc, fun v hv => ?_⟩
    rw [← hpc_verts]
    exact hfc v (hpc_verts ▸ hv)
  let fe : H.ConnectedComponent → V → V := fun c =>
    if h : c ≠ cx ∧ c ≠ cy then (heven_f c h.1 h.2).choose else id
  have hfe : ∀ (c : H.ConnectedComponent) (hcx : c ≠ cx) (hcy : c ≠ cy) (v : V),
      v ∈ c.supp → fe c v ∈ c.supp ∧ fe c (fe c v) = v ∧ H.Adj v (fe c v) := by
    intro c hcx hcy v hv
    simp only [fe, dif_pos (And.intro hcx hcy)]
    exact (heven_f c hcx hcy).choose_spec v hv
  let f : V → V := fun v =>
    if v = x then y
    else if v = y then x
    else if H.connectedComponentMk v = cx then fx v
    else if H.connectedComponentMk v = cy then fy v
    else fe (H.connectedComponentMk v) v
  have hf_inv : ∀ v, f (f v) = v := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [f, ↓reduceIte, if_neg hxy_ne.symm]
    · by_cases hvy : v = y
      · subst hvy
        simp only [f, if_neg hxy_ne.symm, ↓reduceIte]
      · by_cases hvcx : H.connectedComponentMk v = cx
        · have hvmem : v ∈ px.toSubgraph.verts := by
            rw [hpx_verts, ConnectedComponent.mem_supp_iff]; exact hvcx
          obtain ⟨hmem', hne', hinv', -⟩ := hfx v hvmem hvx
          have hfv_eq : f v = fx v := by
            simp only [f, if_neg hvx, if_neg hvy, if_pos hvcx]
          have hfv_cx : H.connectedComponentMk (fx v) = cx :=
            (ConnectedComponent.mem_supp_iff cx (fx v)).mp (hpx_verts ▸ hmem')
          have hfv_ney : fx v ≠ y := fun h => hne (by rw [← hfv_cx, h])
          rw [hfv_eq]
          simp only [f, if_neg hne', if_neg hfv_ney, if_pos hfv_cx, hinv']
        · by_cases hvcy : H.connectedComponentMk v = cy
          · have hvmem : v ∈ py.toSubgraph.verts := by
              rw [hpy_verts, ConnectedComponent.mem_supp_iff]; exact hvcy
            obtain ⟨hmem', hne', hinv', -⟩ := hfy v hvmem hvy
            have hfv_eq : f v = fy v := by
              simp only [f, if_neg hvx, if_neg hvy, if_neg hvcx, if_pos hvcy]
            have hfv_cy : H.connectedComponentMk (fy v) = cy :=
              (ConnectedComponent.mem_supp_iff cy (fy v)).mp (hpy_verts ▸ hmem')
            have hfv_nex : fy v ≠ x := by
              intro h
              have hcyx : cy = cx := by rw [← hfv_cy, h]
              exact hne hcyx.symm
            have hfv_ncx : H.connectedComponentMk (fy v) ≠ cx := by
              rw [hfv_cy]; exact hne.symm
            rw [hfv_eq]
            simp only [f, if_neg hfv_nex, if_neg hne', if_neg hfv_ncx, if_pos hfv_cy, hinv']
          · set c := H.connectedComponentMk v with hcdef
            have hvmem : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr rfl
            obtain ⟨hmem', hinv', -⟩ := hfe c hvcx hvcy v hvmem
            have hfv_eq : f v = fe c v := by
              simp only [f, if_neg hvx, if_neg hvy, ← hcdef, if_neg hvcx, if_neg hvcy]
            have hfv_c : H.connectedComponentMk (fe c v) = c :=
              (ConnectedComponent.mem_supp_iff c (fe c v)).mp hmem'
            have hfv_nex : fe c v ≠ x := by
              intro h
              have hccx : c = cx := by rw [← hfv_c, h]
              exact hvcx hccx
            have hfv_ney : fe c v ≠ y := by
              intro h
              have hccy : c = cy := by rw [← hfv_c, h]
              exact hvcy hccy
            rw [hfv_eq]
            simp only [f, if_neg hfv_nex, if_neg hfv_ney, hfv_c, if_neg hvcx, if_neg hvcy, hinv']
  have hf_edge : ∀ v, s(v, f v) = s(x, y) ∨ H.Adj v (f v) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      left; simp only [f, ↓reduceIte]
    · by_cases hvy : v = y
      · subst hvy
        left; simp only [f, if_neg hxy_ne.symm, ↓reduceIte, Sym2.eq_swap]
      · right
        by_cases hvcx : H.connectedComponentMk v = cx
        · simp only [f, if_neg hvx, if_neg hvy, if_pos hvcx]
          have hvmem : v ∈ px.toSubgraph.verts := by
            rw [hpx_verts, ConnectedComponent.mem_supp_iff]; exact hvcx
          exact (hfx v hvmem hvx).2.2.2
        · by_cases hvcy : H.connectedComponentMk v = cy
          · simp only [f, if_neg hvx, if_neg hvy, if_neg hvcx, if_pos hvcy]
            have hvmem : v ∈ py.toSubgraph.verts := by
              rw [hpy_verts, ConnectedComponent.mem_supp_iff]; exact hvcy
            exact (hfy v hvmem hvy).2.2.2
          · simp only [f, if_neg hvx, if_neg hvy, if_neg hvcx, if_neg hvcy]
            set c := H.connectedComponentMk v
            have hvmem : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr rfl
            exact (hfe c hvcx hvcy v hvmem).2.2
  have hf_adj : ∀ v, G.Adj v (f v) := by
    intro v
    rcases hf_edge v with hxy | hH
    · rcases Sym2.eq_iff.mp hxy with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · rw [h2]; exact N.adj_sub hNxy
      · rw [h2]; exact (N.adj_sub hNxy).symm
    · exact (deleteEdges_adj.mp hH).1
  let M₁ : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => v = f u
      adj_sub := by rintro u v rfl; exact hf_adj u
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by rintro u v rfl; exact (hf_inv u).symm⟩ }
  have hM₁ : M₁.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    exact ⟨f v, rfl, fun w hw => hw⟩
  obtain ⟨M₂, hM₂, hM₂_avoid⟩ := plesnik hcub hbr {s(x, y)} (by simp)
  refine ⟨![N, M₁, M₂], fun i => by fin_cases i <;> simp [hN, hM₁, hM₂], fun e he => ?_⟩
  obtain ⟨heN, heM₁, heM₂⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Subgraph.mem_edgeSet] at heN heM₁ heM₂
    have hbf : b = f a := heM₁
    subst hbf
    rcases hf_edge a with hxy | hH
    · exact hM₂_avoid s(x, y) (Finset.mem_singleton_self _) (hxy ▸ Subgraph.mem_edgeSet.mpr heM₂)
    · exact (deleteEdges_adj.mp hH).2 (Subgraph.mem_edgeSet.mpr heN)
