import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R2

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R2.H1
-- Credit: @zhongyuhaole

namespace OMA.R2H1Proof

open SimpleGraph Finset OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section FinHelpers

private lemma fin_one_ne_zero {r : ℕ} [NeZero r] (hr : 3 ≤ r) : (1 : Fin r) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < r)] at hval
  omega

private lemma fin_two_ne_zero {r : ℕ} [NeZero r] (hr : 3 ≤ r) : (1 + 1 : Fin r) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < r),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < r)] at hval
  omega

private lemma fin_add_one_ne {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) : i ≠ i + 1 := by
  intro h
  have h0 : (1 : Fin r) = 0 := by
    rw [← add_sub_cancel_left i 1, ← h, sub_self]
  exact fin_one_ne_zero hr h0

private lemma fin_add_one_add_one_ne {r : ℕ} [NeZero r] (hr : 3 ≤ r) (i : Fin r) :
    i + 1 + 1 ≠ i := by
  intro h
  have h0 : (1 + 1 : Fin r) = 0 := by
    rw [← add_sub_cancel_left i (1 + 1), ← add_assoc, h, sub_self]
  exact fin_two_ne_zero hr h0

private lemma fin_pair_inj {r : ℕ} [NeZero r] (hr : 3 ≤ r) {i j : Fin r}
    (h : s(i, i + 1) = s(j, j + 1)) : i = j := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have h2' : j + 1 + 1 = j := by rw [← h1, h2]
    exact fin_add_one_add_one_ne hr j h2'

end FinHelpers

section GraphHelpers

private lemma edgeSet_fromEdgeSet_of_sub {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa using G.not_isDiag_of_mem_edgeSet (hS h)⟩⟩

private lemma edgeSet_fromEdgeSet_insert_of_sub {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) {u v : V} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) S)).edgeSet = insert s(u, v) S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with rfl | he
  · simpa [Sym2.mk_isDiag_iff] using huv
  · simpa using G.not_isDiag_of_mem_edgeSet (hS he)

private lemma walk_preserves_reach_or {V : Type*} {F : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b) :
    ((SimpleGraph.fromEdgeSet F).Reachable u a ∨ (SimpleGraph.fromEdgeSet F).Reachable v a) →
    ((SimpleGraph.fromEdgeSet F).Reachable u b ∨ (SimpleGraph.fromEdgeSet F).Reachable v b) := by
  induction w with
  | nil => exact id
  | @cons x y z hxy w' ih =>
    intro hx
    apply ih
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl y)
      · exact Or.inl (SimpleGraph.Reachable.refl y)
    · have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
      exact hx.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))

private lemma walk_reachable_of_not_mem_edges {V : Type*} {F : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b)
    (hnot : s(u, v) ∉ w.edges) :
    (SimpleGraph.fromEdgeSet F).Reachable a b := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    have hmem : s(x, y) ∈ F := by
      rcases hxy.1 with heq | hmem
      · exact (hnot.1 heq.symm).elim
      · exact hmem
    have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
    exact hadj.reachable.trans (ih hnot.2)

private def liftWalkAvoid {V : Type*} {F : Set (Sym2 V)} {u v : V} :
    ∀ {a b : V} (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b),
    s(u, v) ∉ w.edges → (SimpleGraph.fromEdgeSet F).Walk a b
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := y) hxy w', hnot =>
    have hnot' : s(u, v) ≠ s(x, y) ∧ s(u, v) ∉ w'.edges := by
      rwa [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
      rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
      refine ⟨?_, hxy.2⟩
      rcases hxy.1 with heq | hmem
      · exact (hnot'.1 heq.symm).elim
      · exact hmem
    .cons hadj (liftWalkAvoid w' hnot'.2)

private lemma liftWalkAvoid_support {V : Type*} {F : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b)
    (hnot : s(u, v) ∉ w.edges) :
    (liftWalkAvoid w hnot).support = w.support := by
  induction w with
  | nil => rfl
  | @cons x y z hxy w' ih =>
    simp only [liftWalkAvoid, SimpleGraph.Walk.support_cons]
    congr 1
    exact ih _

private lemma liftWalkAvoid_edges {V : Type*} {F : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b)
    (hnot : s(u, v) ∉ w.edges) :
    (liftWalkAvoid w hnot).edges = w.edges := by
  induction w with
  | nil => rfl
  | @cons x y z hxy w' ih =>
    simp only [liftWalkAvoid, SimpleGraph.Walk.edges_cons]
    congr 1
    exact ih _

private lemma nodup_walk_split {V : Type*} {F : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b)
    (hnodup : w.edges.Nodup) (hmem : s(u, v) ∈ w.edges) :
    ((SimpleGraph.fromEdgeSet F).Reachable a u ∧ (SimpleGraph.fromEdgeSet F).Reachable v b) ∨
    ((SimpleGraph.fromEdgeSet F).Reachable a v ∧ (SimpleGraph.fromEdgeSet F).Reachable u b) := by
  induction w with
  | nil => simp at hmem
  | @cons x y z hxy w' ih =>
    rw [SimpleGraph.Walk.edges_cons] at hnodup hmem
    rw [List.nodup_cons] at hnodup
    rw [List.mem_cons] at hmem
    by_cases heq : s(x, y) = s(u, v)
    · have hnot' : s(u, v) ∉ w'.edges := fun h => hnodup.1 (by rwa [heq])
      have hreach_yz : (SimpleGraph.fromEdgeSet F).Reachable y z :=
        walk_reachable_of_not_mem_edges w' hnot'
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hreach_yz⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hreach_yz⟩
    · have hmem' : s(u, v) ∈ w'.edges := hmem.resolve_left (Ne.symm heq)
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      have hxyF : (SimpleGraph.fromEdgeSet F).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨hxy.1.resolve_left heq, hxy.2⟩
      rcases ih hnodup.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hxyF.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hxyF.reachable.trans h1, h2⟩

private lemma isAcyclic_insert_of_not_reachable {V : Type*} {F : Set (Sym2 V)} {u v : V}
    (hacyc : (SimpleGraph.fromEdgeSet F).IsAcyclic)
    (hnr : ¬ (SimpleGraph.fromEdgeSet F).Reachable u v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsAcyclic := by
  intro a c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · rcases nodup_walk_split c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnr (h1.symm.trans h2.symm)
    · exact hnr (h2.trans h1)
  · let c0 := liftWalkAvoid c hmem
    have hsup : c0.support = c.support := liftWalkAvoid_support c hmem
    have hedg : c0.edges = c.edges := liftWalkAvoid_edges c hmem
    have hc0 : c0.IsCycle :=
      { edges_nodup := by rw [hedg]; exact hc.edges_nodup
        ne_nil := by
          intro hnil
          have : c0.edges = [] := by rw [hnil]; rfl
          rw [hedg] at this
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at this
        support_nodup := by
          have htail : c0.support.tail = c.support.tail := congrArg List.tail hsup
          rw [htail]; exact hc.support_nodup }
    exact hacyc c0 hc0

private lemma isAcyclic_of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro a c hc
  exact hH (c.map f) (hc.map hf)

private lemma isTree_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTree ↔ H.IsTree := by
  constructor
  · intro hG
    have : Nonempty W := hG.connected.nonempty.map e
    refine ⟨?_, ?_⟩
    · refine ⟨fun x y => ?_⟩
      obtain ⟨w⟩ := hG.connected (e.symm x) (e.symm y)
      simpa using (w.map e.toHom).reachable
    · exact isAcyclic_of_inj_hom e.symm.toHom e.symm.injective hG.isAcyclic
  · intro hH
    have : Nonempty V := hH.connected.nonempty.map e.symm
    refine ⟨?_, ?_⟩
    · refine ⟨fun x y => ?_⟩
      obtain ⟨w⟩ := hH.connected (e x) (e y)
      simpa using (w.map e.symm.toHom).reachable
    · exact isAcyclic_of_inj_hom e.toHom e.injective hH.isAcyclic

end GraphHelpers

section CycleBlocks

variable {r : ℕ} [NeZero r]

/-- Vertex type of the cycle of `r` two-terminal blocks: `r` hub vertices (`Sum.inl i`)
together with all non-terminal interior vertices of each block `i`. -/
abbrev CycleV (r : ℕ) (k : Fin r → ℕ) (u v : ∀ i : Fin r, Fin (k i)) :=
  Fin r ⊕ (Σ i : Fin r, {x : Fin (k i) // x ≠ u i ∧ x ≠ v i})

/-- Embedding of block `i` into the glued cycle graph, sending `u i ↦ Sum.inl i` and
`v i ↦ Sum.inl (i + 1)`. -/
def blockEmb (k : Fin r → ℕ) (u v : ∀ i : Fin r, Fin (k i)) (i : Fin r) (x : Fin (k i)) :
    CycleV r k u v :=
  if h1 : x = u i then Sum.inl i
  else if h2 : x = v i then Sum.inl (i + 1)
  else Sum.inr ⟨i, ⟨x, h1, h2⟩⟩

/-- The simple graph obtained by gluing the `r` two-terminal graphs `(G i, u i, v i)` in a cycle. -/
def cycleBlockGraph (k : Fin r → ℕ) (G : ∀ i : Fin r, SimpleGraph (Fin (k i)))
    (u v : ∀ i : Fin r, Fin (k i)) : SimpleGraph (CycleV r k u v) :=
  SimpleGraph.fromEdgeSet (⋃ i : Fin r, Sym2.map (blockEmb k u v i) '' (G i).edgeSet)

/-- Map a family of block edge subsets to their union in `cycleBlockGraph`. -/
def edgeUnion (k : Fin r → ℕ) (u v : ∀ i : Fin r, Fin (k i))
    (S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))) : Set (Sym2 (CycleV r k u v)) :=
  ⋃ i : Fin r, Sym2.map (blockEmb k u v i) '' (S i)

/-- Spanning trees of `G i`. -/
def BlockTrees (k : Fin r → ℕ) (G : ∀ i : Fin r, SimpleGraph (Fin (k i))) (i : Fin r) :
    Set (Set (Sym2 (Fin (k i)))) :=
  {T : Set (Sym2 (Fin (k i))) | T ⊆ (G i).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}

/-- Spanning 2-forests of `G i` separating `u i` and `v i`. -/
def BlockTwoF (k : Fin r → ℕ) (G : ∀ i : Fin r, SimpleGraph (Fin (k i)))
    (u v : ∀ i : Fin r, Fin (k i)) (i : Fin r) : Set (Set (Sym2 (Fin (k i)))) :=
  {F : Set (Sym2 (Fin (k i))) | F ⊆ (G i).edgeSet ∧ s(u i, v i) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u i, v i) F)).IsTree}

variable {k : Fin r → ℕ} {G : ∀ i : Fin r, SimpleGraph (Fin (k i))}
variable {u v : ∀ i : Fin r, Fin (k i)}

private lemma blockEmb_u (i : Fin r) : blockEmb k u v i (u i) = Sum.inl i := by
  simp [blockEmb]

private lemma blockEmb_v (huv : ∀ i : Fin r, u i ≠ v i) (i : Fin r) :
    blockEmb k u v i (v i) = Sum.inl (i + 1) := by
  have hne : v i ≠ u i := (huv i).symm
  simp [blockEmb, hne]

private lemma blockEmb_inj (hr : 3 ≤ r) (i : Fin r) :
    Function.Injective (blockEmb k u v i) := by
  intro x y h
  unfold blockEmb at h
  by_cases hx1 : x = u i <;> by_cases hy1 : y = u i
  · rw [hx1, hy1]
  · rw [dif_pos hx1, dif_neg hy1] at h
    by_cases hy2 : y = v i
    · rw [dif_pos hy2] at h
      exact (fin_add_one_ne hr i (Sum.inl.inj h)).elim
    · rw [dif_neg hy2] at h
      exact (Sum.inl_ne_inr h).elim
  · rw [dif_neg hx1, dif_pos hy1] at h
    by_cases hx2 : x = v i
    · rw [dif_pos hx2] at h
      exact (fin_add_one_ne hr i (Sum.inl.inj h).symm).elim
    · rw [dif_neg hx2] at h
      exact (Sum.inr_ne_inl h).elim
  · rw [dif_neg hx1, dif_neg hy1] at h
    by_cases hx2 : x = v i <;> by_cases hy2 : y = v i
    · rw [hx2, hy2]
    · rw [dif_pos hx2, dif_neg hy2] at h
      exact (Sum.inl_ne_inr h).elim
    · rw [dif_neg hx2, dif_pos hy2] at h
      exact (Sum.inr_ne_inl h).elim
    · rw [dif_neg hx2, dif_neg hy2] at h
      have hsig := Sum.inr.inj h
      have hsub := eq_of_heq (Sigma.ext_iff.mp hsig).2
      exact congrArg Subtype.val hsub

private lemma sym2_blockEmb_inj (hr : 3 ≤ r) (i : Fin r) :
    Function.Injective (Sym2.map (blockEmb k u v i)) :=
  Sym2.map.injective (blockEmb_inj hr i)

private lemma blockEmb_eq_inr_iff {i j : Fin r} {x : Fin (k i)}
    {y : {z : Fin (k j) // z ≠ u j ∧ z ≠ v j}} :
    blockEmb k u v i x = Sum.inr ⟨j, y⟩ ↔ ∃ h : i = j, h ▸ x = y.1 := by
  constructor
  · intro heq
    unfold blockEmb at heq
    split_ifs at heq with h1 h2
    have hsig := Sum.inr.inj heq
    obtain ⟨hij, hval⟩ := Sigma.ext_iff.mp hsig
    subst hij
    refine ⟨rfl, ?_⟩
    exact congrArg Subtype.val (eq_of_heq hval)
  · rintro ⟨rfl, rfl⟩
    unfold blockEmb
    rw [dif_neg y.2.1, dif_neg y.2.2]

private lemma blockEdge_disjoint (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i)
    {i j : Fin r} (hij : i ≠ j)
    {e1 : Sym2 (Fin (k i))} {e2 : Sym2 (Fin (k j))}
    (h1 : ¬ e1.IsDiag) (h2 : ¬ e2.IsDiag) :
    Sym2.map (blockEmb k u v i) e1 ≠ Sym2.map (blockEmb k u v j) e2 := by
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      intro heq
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using h1
      have hcd : c ≠ d := by simpa [Sym2.mk_isDiag_iff] using h2
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      have hpair : ∀ x y : Fin (k i), ∀ p q : Fin (k j),
          x ≠ y → blockEmb k u v i x = blockEmb k u v j p →
          blockEmb k u v i y = blockEmb k u v j q → False := by
        intro x y p q hxy hx hy
        by_cases hx1 : x = u i
        · by_cases hy2 : y = v i
          · rw [hx1, blockEmb_u] at hx
            rw [hy2, blockEmb_v huv] at hy
            have hp_inl : p = u j ∨ p = v j := by
              unfold blockEmb at hx
              split_ifs at hx with hp1 hp2
              · exact Or.inl hp1
              · exact Or.inr hp2
            have hq_inl : q = u j ∨ q = v j := by
              unfold blockEmb at hy
              split_ifs at hy with hq1 hq2
              · exact Or.inl hq1
              · exact Or.inr hq2
            have hs : s(i, i + 1) = s(j, j + 1) := by
              rcases hp_inl with rfl | rfl <;> rcases hq_inl with rfl | rfl
              · rw [blockEmb_u] at hx hy
                have := (Sum.inl.inj hx).trans (Sum.inl.inj hy).symm
                exact (fin_add_one_ne hr i this).elim
              · rw [blockEmb_u] at hx; rw [blockEmb_v huv] at hy
                exact congrArg₂ (fun a b => s(a, b)) (Sum.inl.inj hx) (Sum.inl.inj hy)
              · rw [blockEmb_v huv] at hx; rw [blockEmb_u] at hy
                exact (congrArg₂ (fun a b => s(a, b)) (Sum.inl.inj hx) (Sum.inl.inj hy)).trans Sym2.eq_swap
              · rw [blockEmb_v huv] at hx hy
                have := (Sum.inl.inj hx).trans (Sum.inl.inj hy).symm
                exact (fin_add_one_ne hr i this).elim
            exact hij (fin_pair_inj hr hs)
          · have hy1 : y ≠ u i := by intro h; exact hxy (hx1.trans h.symm)
            have : blockEmb k u v i y = Sum.inr ⟨i, ⟨y, hy1, hy2⟩⟩ := by
              unfold blockEmb; rw [dif_neg hy1, dif_neg hy2]
            rw [this] at hy
            obtain ⟨hji, _⟩ := blockEmb_eq_inr_iff.mp hy.symm
            exact hij hji.symm
        · by_cases hx2 : x = v i
          · by_cases hy1 : y = u i
            · rw [hx2, blockEmb_v huv] at hx
              rw [hy1, blockEmb_u] at hy
              have hp_inl : p = u j ∨ p = v j := by
                unfold blockEmb at hx
                split_ifs at hx with hp1 hp2
                · exact Or.inl hp1
                · exact Or.inr hp2
              have hq_inl : q = u j ∨ q = v j := by
                unfold blockEmb at hy
                split_ifs at hy with hq1 hq2
                · exact Or.inl hq1
                · exact Or.inr hq2
              have hs : s(i, i + 1) = s(j, j + 1) := by
                rcases hp_inl with rfl | rfl <;> rcases hq_inl with rfl | rfl
                · rw [blockEmb_u] at hx hy
                  have := (Sum.inl.inj hy).trans (Sum.inl.inj hx).symm
                  exact (fin_add_one_ne hr i this).elim
                · rw [blockEmb_u] at hx; rw [blockEmb_v huv] at hy
                  exact (congrArg₂ (fun a b => s(a, b)) (Sum.inl.inj hy) (Sum.inl.inj hx)).trans Sym2.eq_swap
                · rw [blockEmb_v huv] at hx; rw [blockEmb_u] at hy
                  exact congrArg₂ (fun a b => s(a, b)) (Sum.inl.inj hy) (Sum.inl.inj hx)
                · rw [blockEmb_v huv] at hx hy
                  have := (Sum.inl.inj hy).trans (Sum.inl.inj hx).symm
                  exact (fin_add_one_ne hr i this).elim
              exact hij (fin_pair_inj hr hs)
            · have hy2 : y ≠ v i := by intro h; exact hxy (hx2.trans h.symm)
              have : blockEmb k u v i y = Sum.inr ⟨i, ⟨y, hy1, hy2⟩⟩ := by
                unfold blockEmb; rw [dif_neg hy1, dif_neg hy2]
              rw [this] at hy
              obtain ⟨hji, _⟩ := blockEmb_eq_inr_iff.mp hy.symm
              exact hij hji.symm
          · have : blockEmb k u v i x = Sum.inr ⟨i, ⟨x, hx1, hx2⟩⟩ := by
              unfold blockEmb; rw [dif_neg hx1, dif_neg hx2]
            rw [this] at hx
            obtain ⟨hji, _⟩ := blockEmb_eq_inr_iff.mp hx.symm
            exact hij hji.symm
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hpair a b c d hab ha hb
      · exact hpair a b d c hab ha hb

private lemma cycleBlockGraph_edgeSet (hr : 3 ≤ r) :
    (cycleBlockGraph k G u v).edgeSet =
      ⋃ i : Fin r, Sym2.map (blockEmb k u v i) '' (G i).edgeSet := by
  ext e
  simp only [cycleBlockGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Set.mem_iUnion] at h
  obtain ⟨i, e0, he0, rfl⟩ := h
  induction e0 using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (G i).ne_of_adj he0
    have hne : blockEmb k u v i a ≠ blockEmb k u v i b :=
      fun h => hab (blockEmb_inj hr i h)
    simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using hne

omit [NeZero r] in
private lemma two_le_k (huv : ∀ i : Fin r, u i ≠ v i) (i : Fin r) : 2 ≤ k i := by
  have h1 : 1 < Fintype.card (Fin (k i)) :=
    Fintype.one_lt_card_iff.mpr ⟨u i, v i, huv i⟩
  rw [Fintype.card_fin] at h1
  omega

omit [NeZero r] in
open Classical in
private lemma card_interior (huv : ∀ i : Fin r, u i ≠ v i) (i : Fin r) :
    Fintype.card {x : Fin (k i) // x ≠ u i ∧ x ≠ v i} = k i - 2 := by
  have hsub : Fintype.card {x : Fin (k i) // x ≠ u i ∧ x ≠ v i} =
      (Finset.univ.filter (fun x : Fin (k i) => x ≠ u i ∧ x ≠ v i)).card :=
    Fintype.card_subtype _
  rw [hsub]
  have heq : Finset.univ.filter (fun x : Fin (k i) => x ≠ u i ∧ x ≠ v i) =
      Finset.univ \ ({u i, v i} : Finset (Fin (k i))) := by
    ext x; simp
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair (huv i)]

omit [NeZero r] in
open Classical in
private lemma card_cycleV (huv : ∀ i : Fin r, u i ≠ v i) :
    Fintype.card (CycleV r k u v) = ∑ i : Fin r, (k i - 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  have hsum : (∑ i : Fin r, Fintype.card {x : Fin (k i) // x ≠ u i ∧ x ≠ v i}) =
      ∑ i : Fin r, (k i - 2) :=
    Finset.sum_congr rfl (fun i _ => card_interior huv i)
  rw [hsum]
  calc
    r + ∑ i : Fin r, (k i - 2) = (∑ _i : Fin r, 1) + ∑ i : Fin r, (k i - 2) := by simp
    _ = ∑ i : Fin r, (1 + (k i - 2)) := by rw [← Finset.sum_add_distrib]
    _ = ∑ i : Fin r, (k i - 1) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hk := two_le_k huv i
      omega

omit [NeZero r] in
open Classical in
private lemma card_cycleV_le (huv : ∀ i : Fin r, u i ≠ v i) :
    Fintype.card (CycleV r k u v) ≤ ∑ i : Fin r, k i := by
  rw [card_cycleV huv]
  exact Finset.sum_le_sum (fun i _ => Nat.sub_le (k i) 1)

private lemma edgeUnion_subset (hr : 3 ≤ r) {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet) :
    edgeUnion k u v S ⊆ (cycleBlockGraph k G u v).edgeSet := by
  rw [cycleBlockGraph_edgeSet hr]
  intro e he
  rw [edgeUnion, Set.mem_iUnion] at he
  rw [Set.mem_iUnion]
  obtain ⟨i, e0, he0, rfl⟩ := he
  exact ⟨i, e0, hS i he0, rfl⟩

private lemma edgeUnion_preimage (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i)
    {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet) (i : Fin r) :
    Sym2.map (blockEmb k u v i) ⁻¹' edgeUnion k u v S = S i := by
  ext e
  simp only [Set.mem_preimage, edgeUnion, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨j, e0, he0, heq⟩
    by_cases hij : i = j
    · subst hij
      have := sym2_blockEmb_inj hr i heq
      rwa [← this]
    · exfalso
      have hnd0 : ¬ e0.IsDiag := (G j).not_isDiag_of_mem_edgeSet (hS j he0)
      have hnd : ¬ e.IsDiag := by
        intro hd
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hd
          subst hd
          rw [Sym2.map_mk] at heq
          induction e0 using Sym2.ind with
          | _ c d =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            have hcd : blockEmb k u v j c = blockEmb k u v j d := by
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
            exact hnd0 (by simpa [Sym2.mk_isDiag_iff] using blockEmb_inj hr j hcd)
      exact blockEdge_disjoint hr huv hij hnd hnd0 heq.symm
  · intro he
    exact ⟨i, e, he, rfl⟩

private lemma edgeUnion_decomp (hr : 3 ≤ r) {T : Set (Sym2 (CycleV r k u v))}
    (hT : T ⊆ (cycleBlockGraph k G u v).edgeSet) :
    edgeUnion k u v (fun i => Sym2.map (blockEmb k u v i) ⁻¹' T) = T := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨i, e0, he0, rfl⟩
    exact he0
  · intro he
    have he' := hT he
    rw [cycleBlockGraph_edgeSet hr, Set.mem_iUnion] at he'
    obtain ⟨i, e0, _, rfl⟩ := he'
    exact ⟨i, e0, he, rfl⟩

open Classical in
private lemma edgeUnion_ncard (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i)
    {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet) :
    (edgeUnion k u v S).ncard = ∑ i : Fin r, (S i).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hrhs : (∑ i : Fin r, (S i).ncard) = Fintype.card (Σ i : Fin r, S i) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hrhs]
  let f : (Σ i : Fin r, S i) → edgeUnion k u v S := fun ⟨i, e⟩ =>
    ⟨Sym2.map (blockEmb k u v i) e.1, by
      rw [edgeUnion, Set.mem_iUnion]
      exact ⟨i, e.1, e.2, rfl⟩⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
  · rintro ⟨i, ⟨e1, he1⟩⟩ ⟨j, ⟨e2, he2⟩⟩ heq
    have hm : Sym2.map (blockEmb k u v i) e1 = Sym2.map (blockEmb k u v j) e2 :=
      congrArg Subtype.val heq
    by_cases hij : i = j
    · subst hij
      have h12 : e1 = e2 := sym2_blockEmb_inj hr i hm
      subst h12; rfl
    · exfalso
      exact blockEdge_disjoint hr huv hij
        ((G i).not_isDiag_of_mem_edgeSet (hS i he1))
        ((G j).not_isDiag_of_mem_edgeSet (hS j he2)) hm
  · rintro ⟨e, he⟩
    rw [edgeUnion, Set.mem_iUnion] at he
    obtain ⟨i, e0, he0, rfl⟩ := he
    exact ⟨⟨i, ⟨e0, he0⟩⟩, rfl⟩

private def blockHom (hr : 3 ≤ r) {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))} (i : Fin r) :
    SimpleGraph.fromEdgeSet (S i) →g SimpleGraph.fromEdgeSet (edgeUnion k u v S) where
  toFun := blockEmb k u v i
  map_rel' := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
    refine ⟨?_, fun h => hab.2 (blockEmb_inj hr i h)⟩
    rw [edgeUnion, Set.mem_iUnion]
    exact ⟨i, s(a, b), hab.1, by simp [Sym2.map_mk]⟩

private lemma adj_of_inr {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet)
    {i : Fin r} {x : Fin (k i)} (hx1 : x ≠ u i) (hx2 : x ≠ v i)
    {y : CycleV r k u v}
    (hadj : (SimpleGraph.fromEdgeSet (edgeUnion k u v S)).Adj (Sum.inr ⟨i, ⟨x, hx1, hx2⟩⟩) y) :
    ∃ z : Fin (k i), y = blockEmb k u v i z ∧ (SimpleGraph.fromEdgeSet (S i)).Adj x z := by
  rw [SimpleGraph.fromEdgeSet_adj] at hadj
  obtain ⟨hmem, hne⟩ := hadj
  rw [edgeUnion, Set.mem_iUnion] at hmem
  obtain ⟨j, e0, he0, heq⟩ := hmem
  induction e0 using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (G j).ne_of_adj (hS j he0)
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨hji, hax⟩ := blockEmb_eq_inr_iff.mp ha
      subst hji
      dsimp at hax
      subst hax
      refine ⟨b, hb.symm, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨he0, hab⟩
    · obtain ⟨hji, hbx⟩ := blockEmb_eq_inr_iff.mp hb
      subst hji
      dsimp at hbx
      subst hbx
      refine ⟨a, ha.symm, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simpa [Sym2.eq_swap] using he0, hab.symm⟩

private lemma walk_exit_block {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet)
    (i : Fin r) {a b : CycleV r k u v}
    (w : (SimpleGraph.fromEdgeSet (edgeUnion k u v S)).Walk a b)
    (hb : ∀ z : {t : Fin (k i) // t ≠ u i ∧ t ≠ v i}, b ≠ Sum.inr ⟨i, z⟩) :
    ∀ x : Fin (k i), a = blockEmb k u v i x →
      (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) x ∨
      (SimpleGraph.fromEdgeSet (S i)).Reachable (v i) x := by
  induction w with
  | @nil p =>
    intro x hx
    by_cases hx1 : x = u i
    · subst hx1; exact Or.inl (SimpleGraph.Reachable.refl _)
    · by_cases hx2 : x = v i
      · subst hx2; exact Or.inr (SimpleGraph.Reachable.refl _)
      · exfalso
        have h' : blockEmb k u v i x = Sum.inr ⟨i, ⟨x, hx1, hx2⟩⟩ := by
          unfold blockEmb; rw [dif_neg hx1, dif_neg hx2]
        exact hb ⟨x, hx1, hx2⟩ (hx.trans h')
  | @cons p q c hpq w' ih =>
    intro x hx
    by_cases hx1 : x = u i
    · subst hx1; exact Or.inl (SimpleGraph.Reachable.refl _)
    · by_cases hx2 : x = v i
      · subst hx2; exact Or.inr (SimpleGraph.Reachable.refl _)
      · have hp : p = Sum.inr ⟨i, ⟨x, hx1, hx2⟩⟩ := by
          rw [hx]; unfold blockEmb; rw [dif_neg hx1, dif_neg hx2]
        rw [hp] at hpq
        obtain ⟨z, hq, hxz⟩ := adj_of_inr hS hx1 hx2 hpq
        rcases ih hb z hq with h | h
        · exact Or.inl (h.trans hxz.symm.reachable)
        · exact Or.inr (h.trans hxz.symm.reachable)

omit [NeZero r] in
private lemma blockTrees_ncard_eq {i : Fin r} {T : Set (Sym2 (Fin (k i)))}
    (hT : T ∈ BlockTrees k G i) : T.ncard = k i - 1 := by
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT.2).2
  rw [edgeSet_fromEdgeSet_of_sub hT.1, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

omit [NeZero r] in
private lemma blockTwoF_ncard_eq (huv : ∀ i : Fin r, u i ≠ v i)
    {i : Fin r} {F : Set (Sym2 (Fin (k i)))}
    (hF : F ∈ BlockTwoF k G u v i) : F.ncard = k i - 2 := by
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hF.2.2).2
  rw [edgeSet_fromEdgeSet_insert_of_sub hF.1 (huv i), Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem hF.2.1 (Set.toFinite _),
    Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

omit [NeZero r] in
private lemma blockTwoF_not_reachable (huv : ∀ i : Fin r, u i ≠ v i)
    {i : Fin r} {F : Set (Sym2 (Fin (k i)))}
    (hF : F ∈ BlockTwoF k G u v i) :
    ¬ (SimpleGraph.fromEdgeSet F).Reachable (u i) (v i) := by
  intro hreach
  let H := SimpleGraph.fromEdgeSet F
  let H' := SimpleGraph.fromEdgeSet (insert s(u i, v i) F)
  have hle : H ≤ H' := fun a b hab => by
    rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
    exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hadj' : H'.Adj (u i) (v i) := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv i⟩
  have hp1 : (p.mapLe hle).IsPath := hp.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h)
  have hp2 : (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv i])
  have heq : p.mapLe hle = SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil :=
    (hF.2.2.existsUnique_path (u i) (v i)).unique hp1 hp2
  have hmem : s(u i, v i) ∈ (p.mapLe hle).edges := by rw [heq]; simp
  have hmem' : s(u i, v i) ∈ p.edges := by simpa [SimpleGraph.Walk.edges_map] using hmem
  exact hF.2.1 ((SimpleGraph.edgeSet_fromEdgeSet F ▸ p.edges_subset_edgeSet hmem').1)

private lemma isTree_of_decomp (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i)
    {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (j : Fin r) (hj : S j ∈ BlockTwoF k G u v j)
    (hother : ∀ i : Fin r, i ≠ j → S i ∈ BlockTrees k G i) :
    (SimpleGraph.fromEdgeSet (edgeUnion k u v S)).IsTree := by
  classical
  have hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet := fun i =>
    if h : i = j then h ▸ hj.1 else (hother i h).1
  let H := SimpleGraph.fromEdgeSet (edgeUnion k u v S)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hhub_step : ∀ i : Fin r, i ≠ j → H.Reachable (Sum.inl i) (Sum.inl (i + 1)) := by
      intro i hij
      obtain ⟨w⟩ := (hother i hij).2.connected (u i) (v i)
      have hreach : H.Reachable (blockEmb k u v i (u i)) (blockEmb k u v i (v i)) :=
        (w.map (blockHom (u := u) (v := v) hr i)).reachable
      rwa [blockEmb_u, blockEmb_v huv] at hreach
    have hhub_chain : ∀ t : ℕ, ∀ ht : t < r,
        H.Reachable (Sum.inl (j + 1)) (Sum.inl (j + 1 + ⟨t, ht⟩)) := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hz : (⟨0, ht⟩ : Fin r) = 0 := Fin.ext rfl
        rw [hz, add_zero]
      | succ t ih =>
        intro ht
        have hstep_ne : j + 1 + ⟨t, by omega⟩ ≠ j := by
          intro heq
          have h0 : (1 + (⟨t, by omega⟩ : Fin r)) = 0 := by
            rw [← add_sub_cancel_left j (1 + (⟨t, by omega⟩ : Fin r)), ← add_assoc, heq, sub_self]
          have hval := congrArg Fin.val h0
          rw [Fin.val_add, Fin.val_one', Fin.val_zero,
            Nat.mod_eq_of_lt (by omega : 1 < r),
            Nat.mod_eq_of_lt (by omega : 1 + t < r)] at hval
          omega
        have h1 := ih (by omega)
        have h2 := hhub_step (j + 1 + ⟨t, by omega⟩) hstep_ne
        have heq_fin : (j + 1 + ⟨t, by omega⟩) + 1 = j + 1 + ⟨t + 1, ht⟩ := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r),
            Nat.mod_eq_of_lt (by omega : t + 1 < r)]
        rw [heq_fin] at h2
        exact h1.trans h2
    have hhub_all : ∀ a : Fin r, H.Reachable (Sum.inl (j + 1)) (Sum.inl a) := by
      intro a
      let t : ℕ := (a - (j + 1)).val
      have ht : t < r := (a - (j + 1)).isLt
      have h := hhub_chain t ht
      have heq_a : j + 1 + ⟨t, ht⟩ = a := by
        have hcast : (⟨t, ht⟩ : Fin r) = a - (j + 1) := Fin.eta _ _
        rw [hcast]; abel
      rwa [heq_a] at h
    have hall : ∀ x : CycleV r k u v, H.Reachable (Sum.inl (j + 1)) x := by
      intro x
      rcases x with a | ⟨i, ⟨z, hz1, hz2⟩⟩
      · exact hhub_all a
      · have hzx : blockEmb k u v i z = Sum.inr ⟨i, ⟨z, hz1, hz2⟩⟩ := by
          unfold blockEmb; rw [dif_neg hz1, dif_neg hz2]
        by_cases hij : i = j
        · subst hij
          obtain ⟨w⟩ := hj.2.2.connected (u i) z
          have hor := walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl (u i)))
          rcases hor with hu | hv
          · obtain ⟨w'⟩ := hu
            have hr1 : H.Reachable (blockEmb k u v i (u i)) (blockEmb k u v i z) :=
              (w'.map (blockHom (u := u) (v := v) hr i)).reachable
            rw [blockEmb_u, hzx] at hr1
            exact (hhub_all i).trans hr1
          · obtain ⟨w'⟩ := hv
            have hr1 : H.Reachable (blockEmb k u v i (v i)) (blockEmb k u v i z) :=
              (w'.map (blockHom (u := u) (v := v) hr i)).reachable
            rw [blockEmb_v huv, hzx] at hr1
            exact hr1
        · obtain ⟨w⟩ := (hother i hij).2.connected (u i) z
          have hr1 : H.Reachable (blockEmb k u v i (u i)) (blockEmb k u v i z) :=
            (w.map (blockHom (u := u) (v := v) hr i)).reachable
          rw [blockEmb_u, hzx] at hr1
          exact (hhub_all i).trans hr1
    exact ⟨fun x y => (hall x).symm.trans (hall y)⟩
  · rw [edgeSet_fromEdgeSet_of_sub (edgeUnion_subset hr hS),
      Nat.card_coe_set_eq, edgeUnion_ncard hr huv hS,
      Nat.card_eq_fintype_card, card_cycleV huv]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin r => (S i).ncard) (Finset.mem_univ j)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun i : Fin r => k i - 1) (Finset.mem_univ j)
    have hsum_eq : ∑ i ∈ Finset.univ.erase j, (S i).ncard =
        ∑ i ∈ Finset.univ.erase j, (k i - 1) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact blockTrees_ncard_eq (hother i (Finset.ne_of_mem_erase hi))
    have hj_card : (S j).ncard = k j - 2 := blockTwoF_ncard_eq huv hj
    have hkj : 2 ≤ k j := two_le_k huv j
    omega

private lemma decomp_of_isTree (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i)
    {S : ∀ i : Fin r, Set (Sym2 (Fin (k i)))}
    (hS : ∀ i : Fin r, S i ⊆ (G i).edgeSet)
    (hT : (SimpleGraph.fromEdgeSet (edgeUnion k u v S)).IsTree) :
    ∃! j : Fin r, S j ∈ BlockTwoF k G u v j ∧
      ∀ i : Fin r, i ≠ j → S i ∈ BlockTrees k G i := by
  classical
  have hacyc : ∀ i : Fin r, (SimpleGraph.fromEdgeSet (S i)).IsAcyclic :=
    fun i => isAcyclic_of_inj_hom (blockHom hr i) (blockEmb_inj hr i) hT.isAcyclic
  have hcov : ∀ i : Fin r, ∀ x : Fin (k i),
      (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) x ∨
      (SimpleGraph.fromEdgeSet (S i)).Reachable (v i) x := by
    intro i x
    obtain ⟨w⟩ := hT.connected (blockEmb k u v i x) (Sum.inl i)
    exact walk_exit_block hS i w (fun _ => Sum.inl_ne_inr) x rfl
  have hcase : ∀ i : Fin r,
      ((SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i) → S i ∈ BlockTrees k G i) ∧
      (¬ (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i) → S i ∈ BlockTwoF k G u v i) := by
    intro i
    have : Nonempty (Fin (k i)) := ⟨u i⟩
    constructor
    · intro hreach
      refine ⟨hS i, ⟨⟨fun x y => ?_⟩, hacyc i⟩⟩
      have hall : ∀ z : Fin (k i), (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) z := by
        intro z
        rcases hcov i z with h | h
        · exact h
        · exact hreach.trans h
      exact (hall x).symm.trans (hall y)
    · intro hnr
      have hnot : s(u i, v i) ∉ S i := by
        intro hmem
        have hadj : (SimpleGraph.fromEdgeSet (S i)).Adj (u i) (v i) := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, huv i⟩
        exact hnr hadj.reachable
      refine ⟨hS i, hnot, ⟨⟨fun x y => ?_⟩, isAcyclic_insert_of_not_reachable (hacyc i) hnr⟩⟩
      let H := SimpleGraph.fromEdgeSet (S i)
      let H' := SimpleGraph.fromEdgeSet (insert s(u i, v i) (S i))
      have hle : H ≤ H' := fun a b hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
      have huv' : H'.Adj (u i) (v i) := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv i⟩
      have hall : ∀ z : Fin (k i), H'.Reachable (u i) z := by
        intro z
        rcases hcov i z with h | h
        · exact h.mono hle
        · exact huv'.reachable.trans (h.mono hle)
      exact (hall x).symm.trans (hall y)
  let B : Finset (Fin r) :=
    Finset.univ.filter (fun i : Fin r => ¬ (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i))
  have hsum_add : (∑ i : Fin r, (S i).ncard) + B.card = ∑ i : Fin r, (k i - 1) := by
    have hB : B.card = ∑ i : Fin r, if i ∈ B then 1 else 0 := by
      simp [Finset.sum_ite_mem]
    rw [hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hki := two_le_k huv i
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      have hnr : ¬ (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i) := (Finset.mem_filter.mp hi).2
      have hcard := blockTwoF_ncard_eq huv ((hcase i).2 hnr)
      omega
    · rw [if_neg hi]
      have hreach : (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i) := by
        by_contra hnr
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnr⟩)
      have hcard := blockTrees_ncard_eq ((hcase i).1 hreach)
      omega
  have htree_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [edgeSet_fromEdgeSet_of_sub (edgeUnion_subset hr hS),
    Nat.card_coe_set_eq, edgeUnion_ncard hr huv hS,
    Nat.card_eq_fintype_card, card_cycleV huv] at htree_card
  have hB_one : B.card = 1 := by omega
  obtain ⟨j, hjB⟩ := Finset.card_eq_one.mp hB_one
  refine ⟨j, ⟨?_, ?_⟩, ?_⟩
  · have hmem : j ∈ B := by rw [hjB]; exact Finset.mem_singleton_self j
    exact (hcase j).2 (Finset.mem_filter.mp hmem).2
  · intro i hij
    have hnot : i ∉ B := by rw [hjB]; exact Finset.notMem_singleton.mpr hij
    have hreach : (SimpleGraph.fromEdgeSet (S i)).Reachable (u i) (v i) := by
      by_contra hnr
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnr⟩)
    exact (hcase i).1 hreach
  · intro j' ⟨hj'2, _⟩
    have hnr : ¬ (SimpleGraph.fromEdgeSet (S j')).Reachable (u j') (v j') :=
      blockTwoF_not_reachable huv hj'2
    have hmem : j' ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hnr⟩
    rw [hjB, Finset.mem_singleton] at hmem
    exact hmem

open Classical in
private lemma cycleBlockGraph_spanning_trees_ncard (hr : 3 ≤ r) (huv : ∀ i : Fin r, u i ≠ v i) :
    {T : Set (Sym2 (CycleV r k u v)) | T ⊆ (cycleBlockGraph k G u v).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
    ∑ j : Fin r, (BlockTwoF k G u v j).ncard *
      ∏ i ∈ Finset.univ.erase j, (BlockTrees k G i).ncard := by
  let AllT := {T : Set (Sym2 (CycleV r k u v)) | T ⊆ (cycleBlockGraph k G u v).edgeSet ∧
    (SimpleGraph.fromEdgeSet T).IsTree}
  let RHS := Σ j : Fin r, (BlockTwoF k G u v j) ×
    (∀ i : {i : Fin r // i ≠ j}, BlockTrees k G i.1)
  have hcard_lhs : AllT.ncard = Fintype.card AllT := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcard_rhs : Fintype.card RHS =
      ∑ j : Fin r, (BlockTwoF k G u v j).ncard *
        ∏ i ∈ Finset.univ.erase j, (BlockTrees k G i).ncard := by
    dsimp [RHS]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.card_prod, Fintype.card_pi]
    congr 1
    · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    · have heq_prod : (∏ i : {i : Fin r // i ≠ j}, Fintype.card (BlockTrees k G i.1)) =
          ∏ i ∈ Finset.univ.erase j, Fintype.card (BlockTrees k G i) := by
        refine Finset.prod_nbij (fun i => i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro i hi
          exact ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩
        · intro i _; rfl
      rw [heq_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hcard_lhs, ← hcard_rhs]
  let toFun : RHS → AllT := fun ⟨j, F, f⟩ =>
    let S : ∀ i : Fin r, Set (Sym2 (Fin (k i))) :=
      fun i => if h : i = j then h ▸ F.1 else (f ⟨i, h⟩).1
    have hS_sub : ∀ i : Fin r, S i ⊆ (G i).edgeSet := by
      intro i; dsimp [S]; split_ifs with h
      · subst h; exact F.2.1
      · exact (f ⟨i, h⟩).2.1
    have hSj : S j ∈ BlockTwoF k G u v j := by simp [S, F.2]
    have hSother : ∀ i : Fin r, i ≠ j → S i ∈ BlockTrees k G i := by
      intro i hi; simp [S, hi, (f ⟨i, hi⟩).2]
    ⟨edgeUnion k u v S, edgeUnion_subset hr hS_sub,
      isTree_of_decomp hr huv j hSj hSother⟩
  refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
  · rintro ⟨j1, F1, f1⟩ ⟨j2, F2, f2⟩ heq
    have hT_eq : (toFun ⟨j1, F1, f1⟩).1 = (toFun ⟨j2, F2, f2⟩).1 := congrArg Subtype.val heq
    let S1 : ∀ i : Fin r, Set (Sym2 (Fin (k i))) :=
      fun i => if h : i = j1 then h ▸ F1.1 else (f1 ⟨i, h⟩).1
    let S2 : ∀ i : Fin r, Set (Sym2 (Fin (k i))) :=
      fun i => if h : i = j2 then h ▸ F2.1 else (f2 ⟨i, h⟩).1
    have hS1_sub : ∀ i : Fin r, S1 i ⊆ (G i).edgeSet := fun i => by
      dsimp [S1]; split_ifs with h
      · subst h; exact F1.2.1
      · exact (f1 ⟨i, h⟩).2.1
    have hS2_sub : ∀ i : Fin r, S2 i ⊆ (G i).edgeSet := fun i => by
      dsimp [S2]; split_ifs with h
      · subst h; exact F2.2.1
      · exact (f2 ⟨i, h⟩).2.1
    have hS_eq : ∀ i : Fin r, S1 i = S2 i := by
      intro i
      have h1 := edgeUnion_preimage hr huv hS1_sub i
      have h2 := edgeUnion_preimage hr huv hS2_sub i
      rw [← h1, ← h2]
      exact congrArg (fun T => Sym2.map (blockEmb k u v i) ⁻¹' T) hT_eq
    have hj_eq : j1 = j2 := by
      by_contra hne
      have h1 : S1 j1 ∈ BlockTwoF k G u v j1 := by simp [S1, F1.2]
      have h2 : S2 j1 ∈ BlockTrees k G j1 := by simp [S2, hne, (f2 ⟨j1, hne⟩).2]
      rw [← hS_eq j1] at h2
      exact blockTwoF_not_reachable huv h1 (h2.2.connected (u j1) (v j1))
    subst hj_eq
    have hF_eq : F1 = F2 := by
      apply Subtype.ext
      have := hS_eq j1
      simpa [S1, S2] using this
    subst hF_eq
    have hf_eq : f1 = f2 := by
      funext ⟨i, hi⟩
      apply Subtype.ext
      have := hS_eq i
      simpa [S1, S2, hi] using this
    subst hf_eq
    rfl
  · rintro ⟨T, hT_sub, hT_tree⟩
    let S : ∀ i : Fin r, Set (Sym2 (Fin (k i))) := fun i => Sym2.map (blockEmb k u v i) ⁻¹' T
    have hS_sub : ∀ i : Fin r, S i ⊆ (G i).edgeSet := by
      intro i e he
      have hmem : Sym2.map (blockEmb k u v i) e ∈ (cycleBlockGraph k G u v).edgeSet := hT_sub he
      rw [cycleBlockGraph_edgeSet hr] at hmem
      have hpre := edgeUnion_preimage hr huv (G := G) (fun j => Set.Subset.rfl) i
      have : e ∈ Sym2.map (blockEmb k u v i) ⁻¹' edgeUnion k u v (fun j => (G j).edgeSet) := hmem
      rwa [hpre] at this
    have hTeq : edgeUnion k u v S = T := edgeUnion_decomp hr hT_sub
    have hT_tree' : (SimpleGraph.fromEdgeSet (edgeUnion k u v S)).IsTree := by
      rwa [hTeq]
    obtain ⟨j, ⟨hj2, hother⟩, _⟩ := decomp_of_isTree hr huv hS_sub hT_tree'
    refine ⟨⟨j, ⟨S j, hj2⟩, fun i => ⟨S i.1, hother i.1 i.2⟩⟩, Subtype.ext ?_⟩
    show edgeUnion k u v (fun i => if h : i = j then h ▸ S j else S i) = T
    have hfun : (fun i : Fin r => if h : i = j then h ▸ S j else S i) = S := by
      funext i
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hfun, hTeq]

open Classical in
private lemma numSpanningTrees_transfer {V : Type*} [Fintype V] (C : SimpleGraph V) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)),
      numSpanningTrees G' =
        {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := C.comap e.symm
  refine ⟨G', ?_⟩
  unfold numSpanningTrees
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hmem_map : ∀ T : Set (Sym2 V), T ⊆ C.edgeSet →
      Sym2.map e '' T ⊆ G'.edgeSet := by
    intro T hT x hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with
    | _ a b =>
      have hab : C.Adj a b := hT hy
      show C.Adj (e.symm (e a)) (e.symm (e b))
      simpa using hab
  have hiso : ∀ T : Set (Sym2 V),
      SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' T) := by
    intro T
    refine
      { toEquiv := e
        map_rel_iff' := ?_ }
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
    constructor
    · rintro ⟨⟨y, hy, hy_eq⟩, hne⟩
      have hye : y = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hy_eq)
      subst hye
      exact ⟨hy, fun h => hne (congrArg e h)⟩
    · rintro ⟨hab, hne⟩
      exact ⟨⟨s(a, b), hab, by simp⟩, fun h => hne (e.injective h)⟩
  let toFun : {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} →
      {T : Set (Sym2 (Fin (Fintype.card V))) | T ⊆ G'.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} :=
    fun ⟨T, hT, hTr⟩ => ⟨Sym2.map e '' T, hmem_map T hT, (isTree_iso (hiso T)).mp hTr⟩
  refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
  · rintro ⟨T1, _, _⟩ ⟨T2, _, _⟩ h
    apply Subtype.ext
    have himg : Sym2.map e '' T1 = Sym2.map e '' T2 := congrArg Subtype.val h
    exact (Set.image_injective.mpr (Sym2.map.injective e.injective)) himg
  · rintro ⟨T', hT', hTr'⟩
    let T : Set (Sym2 V) := Sym2.map e.symm '' T'
    have hmap : Sym2.map e '' T = T' := by
      ext x
      simp only [T, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa [Sym2.map_map] using hy
      · intro hx
        exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
    have hT_sub : T ⊆ C.edgeSet := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      induction y using Sym2.ind with
      | _ a b => exact hT' hy
    have hT_tree : (SimpleGraph.fromEdgeSet T).IsTree := by
      rw [isTree_iso (hiso T), hmap]
      exact hTr'
    exact ⟨⟨T, hT_sub, hT_tree⟩, Subtype.ext hmap⟩

end CycleBlocks

end OMA.R2H1Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R2.H1 := by
  classical
  intro r hr k G u v huv
  have : NeZero r := ⟨by omega⟩
  obtain ⟨G', hG'⟩ := OMA.R2H1Proof.numSpanningTrees_transfer (OMA.R2H1Proof.cycleBlockGraph k G u v)
  have hcount := OMA.R2H1Proof.cycleBlockGraph_spanning_trees_ncard (G := G) hr huv
  rw [hcount] at hG'
  have hle : OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.α
      (∑ j : Fin r,
        {F : Set (Sym2 (Fin (k j))) | F ⊆ (G j).edgeSet ∧ s(u j, v j) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u j, v j) F)).IsTree}.ncard *
        ∏ i ∈ Finset.univ.erase j,
          OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees (G i)) ≤
      Fintype.card (OMA.R2H1Proof.CycleV r k u v) := by
    exact Nat.sInf_le ⟨G', hG'⟩
  exact le_trans hle (OMA.R2H1Proof.card_cycleV_le huv)
