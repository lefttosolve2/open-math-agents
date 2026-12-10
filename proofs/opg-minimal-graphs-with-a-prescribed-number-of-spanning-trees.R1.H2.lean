import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2
-- Credit: @zhongyuhaole

namespace OMA.Cayley

open SimpleGraph Finset

lemma isAcyclic_sup_fromEdgeSet {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {u v : V} (huv : ¬ G.Reachable u v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsAcyclic := by
  have hadj_or : ∀ {a b : V}, (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b →
      G.Adj a b ∨ s(a, b) = s(u, v) := by
    intro a b h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hwalk_no_edge : ∀ {a b : V} (p : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b),
      s(u, v) ∉ p.edges → G.Reachable a b := by
    intro a b p hp
    induction p with
    | nil => exact Reachable.refl _
    | @cons a c b h q ih =>
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hp
      rcases hadj_or h with hGac | heq
      · exact (Adj.reachable hGac).trans (ih hp.2)
      · exact False.elim (hp.1 heq.symm)
  have htrail_edge : ∀ {a b : V} (p : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Walk a b),
      p.IsTrail → s(u, v) ∈ p.edges →
      (G.Reachable a u ∧ G.Reachable v b) ∨ (G.Reachable a v ∧ G.Reachable u b) := by
    intro a b p hp hmem
    induction p with
    | nil => simp at hmem
    | @cons a c b h q ih =>
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      have hq : q.IsTrail := hp.of_cons
      rcases hmem with heq | hmem_q
      · have hnot : s(u, v) ∉ q.edges := by
          have hnodup := hp.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnodup
          simpa [heq] using hnodup.1
        have hcb := hwalk_no_edge q hnot
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨Reachable.refl _, hcb⟩
        · exact Or.inr ⟨Reachable.refl _, hcb⟩
      · rcases hadj_or h with hGac | heq
        · rcases ih hq hmem_q with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(Adj.reachable hGac).trans h1, h2⟩
          · exact Or.inr ⟨(Adj.reachable hGac).trans h1, h2⟩
        · have hnot : s(u, v) ∉ q.edges := by
            have hnodup := hp.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnodup
            simpa [heq] using hnodup.1
          exact False.elim (hnot hmem_q)
  intro w c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · rcases htrail_edge c hc.isTrail hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (h1.symm.trans h2.symm)
    · exact huv (h2.trans h1)
  · refine hG _ (hc.transfer fun e he => ?_)
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet]
      rcases hadj_or (c.adj_of_mem_edges he) with hG_ab | heq
      · exact hG_ab
      · rw [heq] at he
        exact False.elim (hmem he)

lemma card_edgeSet_add_card_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have hcomp_card : ∀ c : G.ConnectedComponent,
      Fintype.card c.toSimpleGraph.edgeSet + 1 = Fintype.card c := fun c => by
    have hT := hG.isTree_connectedComponent c
    have h := hT.card_edgeFinset
    simpa [SimpleGraph.edgeFinset_card] using h
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset G.ConnectedComponent) = Finset.univ)
    (fun c _ => hcomp_card c)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  have hV : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card V := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨_, v⟩ => v.1
        invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
        left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by subst hv; rfl
        right_inv := fun _ => rfl }
  have hE : ∑ c : G.ConnectedComponent, Fintype.card c.toSimpleGraph.edgeSet =
      Fintype.card G.edgeSet := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_of_bijective (f := fun (x : Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) =>
        (⟨x.2.1.map Subtype.val, by
          obtain ⟨c, ⟨e, he⟩⟩ := x
          induction e using Sym2.ind with | _ a b => exact he⟩ : G.edgeSet)) ⟨?_, ?_⟩
    · rintro ⟨c₁, ⟨e₁, he₁⟩⟩ ⟨c₂, ⟨e₂, he₂⟩⟩ h
      have h' : e₁.map Subtype.val = e₂.map Subtype.val := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at h'
          have hc : c₁ = c₂ := by
            rcases h' with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact a₁.2.symm.trans (ha ▸ a₂.2)
            · exact a₁.2.symm.trans (ha ▸ b₂.2)
          subst hc
          congr 1
          apply Subtype.ext
          exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hcomp : G.connectedComponentMk b = G.connectedComponentMk a :=
          ConnectedComponent.eq.mpr (Adj.reachable he).symm
        refine ⟨⟨G.connectedComponentMk a, ⟨s(⟨a, rfl⟩, ⟨b, hcomp⟩), he⟩⟩, ?_⟩
        apply Subtype.ext
        simp
  linarith

def graphOf {k m : ℕ} (f : Fin m → Fin k × Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromEdgeSet (Set.range (fun i => s((f i).1, (f i).2)))

def IsGoodSeq {k m : ℕ} (f : Fin m → Fin k × Fin k) : Prop :=
  (∀ i, (f i).1 ≠ (f i).2) ∧
  Function.Injective (fun i => (f i).2) ∧
  Function.Injective (fun i => s((f i).1, (f i).2)) ∧
  (graphOf f).IsAcyclic

abbrev GoodSeq (k m : ℕ) := { f : Fin m → Fin k × Fin k // IsGoodSeq f }

lemma edgeSet_graphOf {k m : ℕ} {f : Fin m → Fin k × Fin k} (hf : ∀ i, (f i).1 ≠ (f i).2) :
    (graphOf f).edgeSet = Set.range (fun i => s((f i).1, (f i).2)) := by
  ext e
  simp only [graphOf, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_range]
  constructor
  · exact fun h => h.1
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, rfl⟩, by simp [hf i]⟩

open Classical in
lemma card_edgeSet_graphOf {k m : ℕ} (f : GoodSeq k m) :
    Fintype.card (graphOf f.1).edgeSet = m := by
  have heq := edgeSet_graphOf f.2.1
  refine (Fintype.card_of_bijective (f := fun i : Fin m =>
      (⟨s((f.1 i).1, (f.1 i).2), by rw [heq]; exact ⟨i, rfl⟩⟩ : (graphOf f.1).edgeSet)) ⟨?_, ?_⟩).symm.trans (Fintype.card_fin m)
  · intro i j h
    exact f.2.2.2.1 (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    rw [heq] at he
    obtain ⟨i, rfl⟩ := he
    exact ⟨i, rfl⟩

lemma exists_unique_root_in_component {k m : ℕ} (f : GoodSeq k m)
    (c : (graphOf f.1).ConnectedComponent) :
    ∃! v : Fin k, (graphOf f.1).connectedComponentMk v = c ∧ v ∉ Set.range (fun i => (f.1 i).2) := by
  classical
  let G := graphOf f.1
  let R : Set (Fin k) := Set.range (fun i => (f.1 i).2)
  have hinj_comp : ∀ c' : G.ConnectedComponent, Fintype.card c'.toSimpleGraph.edgeSet ≤
      Fintype.card { v : Fin k // G.connectedComponentMk v = c' ∧ v ∈ R } := fun c' => by
    let toRoot : c'.toSimpleGraph.edgeSet → { v : Fin k // G.connectedComponentMk v = c' ∧ v ∈ R } :=
      fun ⟨e, he⟩ =>
        let e' : G.edgeSet := ⟨e.map Subtype.val, by
          induction e using Sym2.ind with | _ a b => exact he⟩
        have hmem_range : e'.1 ∈ Set.range (fun i => s((f.1 i).1, (f.1 i).2)) := by
          rw [← edgeSet_graphOf f.2.1]; exact e'.2
        let i := Classical.choose hmem_range
        ⟨(f.1 i).2, by
          have hi : s((f.1 i).1, (f.1 i).2) = e'.1 := Classical.choose_spec hmem_range
          have hmem : (f.1 i).2 ∈ e'.1 := hi ▸ Sym2.mem_mk_right _ _
          obtain ⟨⟨v, hv⟩, _, hval⟩ := Sym2.mem_map.mp hmem
          exact ⟨hval ▸ hv, i, rfl⟩⟩
    refine Fintype.card_le_of_injective toRoot ?_
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hφ
    have hval := congrArg Subtype.val hφ
    dsimp [toRoot] at hval
    have hi_eq := f.2.2.1 hval
    have h1_mem : (e₁.map Subtype.val) ∈ Set.range (fun i => s((f.1 i).1, (f.1 i).2)) := by
      rw [← edgeSet_graphOf f.2.1]; induction e₁ using Sym2.ind with | _ a b => exact he₁
    have h2_mem : (e₂.map Subtype.val) ∈ Set.range (fun i => s((f.1 i).1, (f.1 i).2)) := by
      rw [← edgeSet_graphOf f.2.1]; induction e₂ using Sym2.ind with | _ a b => exact he₂
    have h1 := Classical.choose_spec h1_mem
    have h2 := Classical.choose_spec h2_mem
    have he'_eq : e₁.map Subtype.val = e₂.map Subtype.val := by
      rw [← h1, ← h2]
      exact congrArg (fun i => s((f.1 i).1, (f.1 i).2)) hi_eq
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective he'_eq)
  have hsum_R : ∑ c' : G.ConnectedComponent,
      Fintype.card { v : Fin k // G.connectedComponentMk v = c' ∧ v ∈ R } = m := by
    rw [← Fintype.card_sigma]
    refine (Fintype.card_of_bijective (f := fun (x : Σ c' : G.ConnectedComponent,
        { v : Fin k // G.connectedComponentMk v = c' ∧ v ∈ R }) =>
        Classical.choose (show ∃ i, (f.1 i).2 = x.2.1 from x.2.2.2)) ⟨?_, ?_⟩).trans (Fintype.card_fin m)
    · rintro ⟨c₁, ⟨v₁, hc₁, hv₁⟩⟩ ⟨c₂, ⟨v₂, hc₂, hv₂⟩⟩ h
      have h1 : (f.1 _).2 = v₁ := Classical.choose_spec (show ∃ i, (f.1 i).2 = v₁ from hv₁)
      have h2 : (f.1 _).2 = v₂ := Classical.choose_spec (show ∃ i, (f.1 i).2 = v₂ from hv₂)
      dsimp at h
      have hv : v₁ = v₂ := by rw [← h1, ← h2, h]
      subst hv
      have hc : c₁ = c₂ := hc₁.symm.trans hc₂
      subst hc
      rfl
    · intro i
      refine ⟨⟨G.connectedComponentMk (f.1 i).2, ⟨(f.1 i).2, rfl, i, rfl⟩⟩, ?_⟩
      exact f.2.2.1 (Classical.choose_spec (show ∃ j, (f.1 j).2 = (f.1 i).2 from ⟨i, rfl⟩))
  have hsum_E : ∑ c' : G.ConnectedComponent, Fintype.card c'.toSimpleGraph.edgeSet = m := by
    have h1 := card_edgeSet_add_card_connectedComponent (G := G) f.2.2.2.2
    have h2 : Fintype.card G.edgeSet = m := by convert card_edgeSet_graphOf f
    have hcomp_card : ∀ c' : G.ConnectedComponent,
        Fintype.card c'.toSimpleGraph.edgeSet + 1 = Fintype.card c' := fun c' => by
      have hT' := f.2.2.2.2.isTree_connectedComponent c'
      have h := hT'.card_edgeFinset
      simpa [SimpleGraph.edgeFinset_card] using h
    have hcomp := Finset.sum_congr (rfl : (Finset.univ : Finset G.ConnectedComponent) = Finset.univ)
      (fun c' _ => hcomp_card c')
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hcomp
    have hV : ∑ c' : G.ConnectedComponent, Fintype.card c' = Fintype.card (Fin k) := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun ⟨_, v⟩ => v.1
          invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
          left_inv := fun ⟨c', ⟨v, hv⟩⟩ => by subst hv; rfl
          right_inv := fun _ => rfl }
    have h1' : m + Fintype.card G.ConnectedComponent = Fintype.card (Fin k) := by
      rw [← h2]; convert h1
    omega
  have heq_c : Fintype.card c.toSimpleGraph.edgeSet =
      Fintype.card { v : Fin k // G.connectedComponentMk v = c ∧ v ∈ R } := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hinj_comp c) hne
    have hsum_lt := Finset.sum_lt_sum (fun c' _ => hinj_comp c') ⟨c, Finset.mem_univ c, hlt⟩
    omega
  have hcard_c : Fintype.card c.toSimpleGraph.edgeSet + 1 = Fintype.card c := by
    have hT := f.2.2.2.2.isTree_connectedComponent c
    simpa [SimpleGraph.edgeFinset_card] using hT.card_edgeFinset
  have hsplit : Fintype.card { v : Fin k // G.connectedComponentMk v = c ∧ v ∈ R } +
      Fintype.card { v : Fin k // G.connectedComponentMk v = c ∧ v ∉ R } = Fintype.card c := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun x => match x with
          | Sum.inl v => ⟨v.1, v.2.1⟩
          | Sum.inr v => ⟨v.1, v.2.1⟩
        invFun := fun v => if hv : v.1 ∈ R then Sum.inl ⟨v.1, v.2, hv⟩ else Sum.inr ⟨v.1, v.2, hv⟩
        left_inv := fun x => by
          rcases x with ⟨v, hv1, hv2⟩ | ⟨v, hv1, hv2⟩ <;> simp [hv2]
        right_inv := fun ⟨v, hv⟩ => by
          by_cases h : v ∈ R <;> simp [h] }
  have hone : Fintype.card { v : Fin k // G.connectedComponentMk v = c ∧ v ∉ R } = 1 := by omega
  obtain ⟨⟨r, hr1, hr2⟩, hr_uniq⟩ := Fintype.card_eq_one_iff.mp hone
  refine ⟨r, ⟨hr1, hr2⟩, fun v ⟨hv1, hv2⟩ => ?_⟩
  exact congrArg Subtype.val (hr_uniq ⟨v, hv1, hv2⟩)

open Classical in
lemma card_connectedComponent_graphOf {k m : ℕ} (f : GoodSeq k m) :
    Fintype.card (graphOf f.1).ConnectedComponent = k - m := by
  have h1 := card_edgeSet_add_card_connectedComponent (G := graphOf f.1) f.2.2.2.2
  have h2 : Fintype.card (graphOf f.1).edgeSet = m := by convert card_edgeSet_graphOf f
  have hm_le : m ≤ k := by
    simpa using Fintype.card_le_of_injective _ f.2.2.1
  rw [Fintype.card_fin] at h1
  have h1' : Fintype.card (graphOf f.1).edgeSet + Fintype.card (graphOf f.1).ConnectedComponent = k := by
    convert h1
  rw [h2] at h1'
  omega

open Classical in
lemma card_goodSeq_succ (k m : ℕ) (_hm : m < k) :
    Fintype.card (GoodSeq k (m + 1)) = k * (k - m - 1) * Fintype.card (GoodSeq k m) := by
  have hequiv : GoodSeq k (m + 1) ≃ Σ f : GoodSeq k m, Σ u : Fin k,
      { v : Fin k // v ∉ Set.range (fun i => (f.1 i).2) ∧ ¬ (graphOf f.1).Reachable u v } :=
    { toFun := fun g =>
        let f' : GoodSeq k m := ⟨Fin.init g.1,
          fun i => g.2.1 i.castSucc,
          fun i j h => Fin.castSucc_injective m (g.2.2.1 h),
          fun i j h => Fin.castSucc_injective m (g.2.2.2.1 h),
          g.2.2.2.2.anti (SimpleGraph.fromEdgeSet_mono (by
            rintro e ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩))⟩
        let u := (g.1 (Fin.last m)).1
        let v := (g.1 (Fin.last m)).2
        ⟨f', u, ⟨v, by
          rintro ⟨i, hi⟩
          exact (Fin.castSucc_lt_last i).ne (g.2.2.1 hi), by
          intro hreach
          obtain ⟨w⟩ := hreach
          let p := w.toPath
          have hp : p.1.IsPath := p.2
          have hnot_adj : ¬ (graphOf f'.1).Adj u v := by
            intro hadj
            have hmem : s(u, v) ∈ (graphOf f'.1).edgeSet := hadj
            rw [edgeSet_graphOf f'.2.1] at hmem
            obtain ⟨i, hi⟩ := hmem
            exact (Fin.castSucc_lt_last i).ne (g.2.2.2.1 hi)
          have hvu_adj : (graphOf g.1).Adj v u := by
            rw [← mem_edgeSet, edgeSet_graphOf g.2.1]
            exact ⟨Fin.last m, Sym2.eq_swap⟩
          have hp_le : graphOf f'.1 ≤ graphOf g.1 := SimpleGraph.fromEdgeSet_mono (by
            rintro e ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
          let q : (graphOf g.1).Walk u v := p.1.map (Hom.ofLE hp_le)
          have hq_path : q.IsPath := hp.map (fun _ _ h => h)
          have hnot_mem : s(v, u) ∉ q.edges := by
            intro hmem
            have : s(v, u) ∈ p.1.edges.map (Sym2.map id) := by simpa [q] using hmem
            simp only [Sym2.map_id, List.mem_map, id_eq, exists_eq_right] at this
            have hadj : (graphOf f'.1).Adj v u := p.1.adj_of_mem_edges this
            exact hnot_adj hadj.symm
          have hcyc : (Walk.cons hvu_adj q).IsCycle :=
            (Walk.cons_isCycle_iff q hvu_adj).mpr ⟨hq_path, hnot_mem⟩
          exact g.2.2.2.2 _ hcyc⟩⟩
      invFun := fun ⟨f, u, ⟨v, hvR, huv⟩⟩ =>
        ⟨Fin.snoc f.1 (u, v),
          by
            intro i
            induction i using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last]
              intro h
              exact huv (h ▸ Reachable.refl u)
            | cast i =>
              simp only [Fin.snoc_castSucc]
              exact f.2.1 i,
          by
            intro i j hij
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => rfl
              | cast j =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact False.elim (hvR ⟨j, hij.symm⟩)
            | cast i =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact False.elim (hvR ⟨i, hij⟩)
              | cast j =>
                simp only [Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (f.2.2.1 hij),
          by
            intro i j hij
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => rfl
              | cast j =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exfalso
                apply huv
                apply Adj.reachable
                rw [← mem_edgeSet, edgeSet_graphOf f.2.1]
                exact ⟨j, hij.symm⟩
            | cast i =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exfalso
                apply huv
                apply Adj.reachable
                rw [← mem_edgeSet, edgeSet_graphOf f.2.1]
                exact ⟨i, hij⟩
              | cast j =>
                simp only [Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (f.2.2.2.1 hij),
          by
            have hgraph : graphOf (Fin.snoc f.1 (u, v)) =
                graphOf f.1 ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
              ext a b
              simp only [graphOf, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_range,
                Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨i, hi⟩, hab⟩
                induction i using Fin.lastCases with
                | last =>
                  simp only [Fin.snoc_last] at hi
                  exact Or.inr ⟨hi.symm, hab⟩
                | cast i =>
                  simp only [Fin.snoc_castSucc] at hi
                  exact Or.inl ⟨⟨i, hi⟩, hab⟩
              · rintro (⟨⟨i, hi⟩, hab⟩ | ⟨hi, hab⟩)
                · exact ⟨⟨i.castSucc, by simp [hi]⟩, hab⟩
                · exact ⟨⟨Fin.last m, by simp [hi]⟩, hab⟩
            rw [hgraph]
            exact isAcyclic_sup_fromEdgeSet f.2.2.2.2 huv⟩
      left_inv := fun g => by
        apply Subtype.ext
        exact Fin.snoc_init_self g.1
      right_inv := fun ⟨f, u, ⟨v, hvR, huv⟩⟩ => by
        have hfn : Fin.init (Fin.snoc (α := fun _ => Fin k × Fin k) f.1 (u, v)) = f.1 := by
          funext i; simp [Fin.init]
        have hu' : (Fin.snoc (α := fun _ => Fin k × Fin k) f.1 (u, v) (Fin.last m)).1 = u := by simp
        have hv' : (Fin.snoc (α := fun _ => Fin k × Fin k) f.1 (u, v) (Fin.last m)).2 = v := by simp
        have hsig : ∀ {α : Type} {β : α → Type} {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂},
            a₁ = a₂ → HEq b₁ b₂ → (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
          rintro α β a₁ _ b₁ b₂ rfl h; cases h; rfl
        have hsig_heq : ∀ {α : Type} {β₁ β₂ : α → Type} (hβ : β₁ = β₂) {a₁ a₂ : α}
            {b₁ : β₁ a₁} {b₂ : β₂ a₂}, a₁ = a₂ → HEq b₁ b₂ →
            HEq (⟨a₁, b₁⟩ : Σ a, β₁ a) (⟨a₂, b₂⟩ : Σ a, β₂ a) := by
          rintro α β₁ _ rfl a₁ _ b₁ b₂ rfl h; cases h; rfl
        have hβ := congrArg (fun (f0 : GoodSeq k m) (u0 : Fin k) =>
            { v : Fin k // v ∉ Set.range (fun i => (f0.1 i).2) ∧ ¬ (graphOf f0.1).Reachable u0 v })
            (Subtype.ext hfn : (⟨Fin.init (Fin.snoc (α := fun _ => Fin k × Fin k) f.1 (u, v)),
              by intro i; simp [Fin.init]; exact f.2.1 i,
              by intro i j hij; simp [Fin.init] at hij; exact f.2.2.1 hij,
              by rw [hfn]; exact f.2.2.2.1,
              by rw [hfn]; exact f.2.2.2.2⟩ : GoodSeq k m) = f)
        dsimp
        refine hsig (Subtype.ext hfn) (hsig_heq hβ hu' ?_)
        exact (Subtype.heq_iff_coe_eq (fun x => by simp [hfn])).mpr hv' }
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  have hfiber : ∀ (f : GoodSeq k m) (u : Fin k),
      Fintype.card { v : Fin k // v ∉ Set.range (fun i => (f.1 i).2) ∧ ¬ (graphOf f.1).Reachable u v } =
        k - m - 1 := fun f u => by
    let G := graphOf f.1
    let R := Set.range (fun i => (f.1 i).2)
    have heq_comp : { v : Fin k // v ∉ R ∧ ¬ G.Reachable u v } ≃
        { c : G.ConnectedComponent // c ≠ G.connectedComponentMk u } :=
      { toFun := fun ⟨v, hvR, huv⟩ => ⟨G.connectedComponentMk v,
          fun h => huv (ConnectedComponent.eq.mp h.symm)⟩
        invFun := fun ⟨c, hc⟩ =>
          let r := Classical.choose (exists_unique_root_in_component f c).exists
          have hr := Classical.choose_spec (exists_unique_root_in_component f c).exists
          ⟨r, hr.2, fun hreach => hc (hr.1.symm.trans (ConnectedComponent.eq.mpr hreach.symm))⟩
        left_inv := fun ⟨v, hvR, huv⟩ => by
          apply Subtype.ext
          exact ((exists_unique_root_in_component f (G.connectedComponentMk v)).unique
            (Classical.choose_spec (exists_unique_root_in_component f (G.connectedComponentMk v)).exists)
            ⟨rfl, hvR⟩)
        right_inv := fun ⟨c, hc⟩ => by
          apply Subtype.ext
          exact (Classical.choose_spec (exists_unique_root_in_component f c).exists).1 }
    rw [Fintype.card_congr heq_comp]
    have hsplit := Fintype.card_subtype_compl (fun c : G.ConnectedComponent => c = G.connectedComponentMk u)
    have huniq : Fintype.card { c : G.ConnectedComponent // c = G.connectedComponentMk u } = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨G.connectedComponentMk u, rfl⟩, fun ⟨_, h⟩ => Subtype.ext h⟩
    have hcc : Fintype.card G.ConnectedComponent = k - m := by
      convert card_connectedComponent_graphOf f
    rw [hsplit, huniq, hcc]
  simp_rw [Fintype.card_sigma, hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

open Classical in
lemma card_goodSeq (k : ℕ) (hk : 1 ≤ k) : ∀ m ≤ k - 1,
    Fintype.card (GoodSeq k m) * Nat.factorial (k - 1 - m) = k ^ m * Nat.factorial (k - 1) := by
  intro m hm
  induction m with
  | zero =>
    have huniq : Fintype.card (GoodSeq k 0) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, by
          have : graphOf (Fin.elim0 : Fin 0 → Fin k × Fin k) = ⊥ := by
            ext a b; simp [graphOf]
          rw [this]; exact isAcyclic_bot⟩, fun ⟨f, _⟩ => by
        apply Subtype.ext; funext i; exact i.elim0⟩
    simp [huniq]
  | succ m ih =>
    have hm' : m ≤ k - 1 := by omega
    have hlt : m < k := by omega
    have hih := ih hm'
    rw [card_goodSeq_succ k m hlt]
    have hfac : Nat.factorial (k - 1 - m) = (k - m - 1) * Nat.factorial (k - 1 - (m + 1)) := by
      have : k - 1 - m = (k - 1 - (m + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
      congr 1; omega
    calc (k * (k - m - 1) * Fintype.card (GoodSeq k m)) * Nat.factorial (k - 1 - (m + 1))
        = k * (Fintype.card (GoodSeq k m) * ((k - m - 1) * Nat.factorial (k - 1 - (m + 1)))) := by ring
      _ = k * (Fintype.card (GoodSeq k m) * Nat.factorial (k - 1 - m)) := by rw [← hfac]
      _ = k * (k ^ m * Nat.factorial (k - 1)) := by rw [hih]
      _ = k ^ (m + 1) * Nat.factorial (k - 1) := by rw [pow_succ']; ring

lemma exists_unique_orient {k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree) (r : Fin k)
    (e : T.edgeSet) :
    ∃! p : Fin k × Fin k, s(p.1, p.2) = e.1 ∧ T.dist r p.2 = T.dist r p.1 + 1 := by
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ a b =>
    have hadj : T.Adj a b := he
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h
    · refine ⟨(b, a), ⟨Sym2.eq_swap, h⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hs, hdist⟩
      dsimp at hdist hs
      simp only [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · rfl
    · refine ⟨(a, b), ⟨rfl, h⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hs, hdist⟩
      dsimp at hdist hs
      simp only [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · omega

lemma getVert_concat_length {V : Type*} {G : SimpleGraph V} {a b c : V}
    (w : G.Walk a b) (h : G.Adj b c) : (w.concat h).getVert w.length = b := by
  induction w with
  | nil => simp
  | @cons a x b hx q ih =>
    simp only [Walk.concat_cons, Walk.length_cons]
    exact ih h

lemma eq_of_adj_of_dist_eq {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree) (r a b y : Fin k)
    (ha : T.Adj a y) (hb : T.Adj b y)
    (hda : T.dist r y = T.dist r a + 1) (hdb : T.dist r y = T.dist r b + 1) : a = b := by
  have hpath : ∀ (u : Fin k) (hu : T.Adj u y) (hdu : T.dist r y = T.dist r u + 1),
      ∃ p : T.Walk r y, p.IsPath ∧ p.getVert (T.dist r u) = u := by
    intro u hu hdu
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist r u
    have hwp : w.IsPath := w.isPath_of_length_eq_dist hw
    have hy_not : y ∉ w.support := by
      intro hy
      have hle := SimpleGraph.dist_le (w.takeUntil y hy)
      have hlen : (w.takeUntil y hy).length ≤ w.length := Walk.length_takeUntil_le_length w hy
      omega
    refine ⟨w.concat hu, hwp.concat hy_not hu, ?_⟩
    rw [← hw]
    exact getVert_concat_length w hu
  obtain ⟨pa, hpa, hga⟩ := hpath a ha hda
  obtain ⟨pb, hpb, hgb⟩ := hpath b hb hdb
  have heq := (hT.existsUnique_path r y).unique hpa hpb
  have hdist_eq : T.dist r a = T.dist r b := by omega
  rw [← hga, ← hgb, heq, hdist_eq]

private lemma walk_ne_nil_last {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) :
    ∃ z, G.Adj b z ∧ ∃ w1 : G.Walk z a, w1.length + 1 = w.length := by
  cases hwr : w.reverse with
  | nil =>
    have hlen0 : w.reverse.length = 0 := by rw [hwr, Walk.length_nil]
    rw [Walk.length_reverse] at hlen0
    exact absurd (Walk.eq_of_length_eq_zero hlen0) hne
  | @cons _ z _ h1 w1 =>
    refine ⟨z, h1, w1, ?_⟩
    have := congrArg Walk.length hwr
    rw [Walk.length_reverse, Walk.length_cons] at this
    exact this.symm

private lemma sigma_eq {α : Type} {β : α → Type} {a₁ a₂ : α}
    {b₁ : β a₁} {b₂ : β a₂} (ha : a₁ = a₂) (hb : HEq b₁ b₂) :
    (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst ha; cases hb; rfl

private lemma prod_heq {α : Type} {β₁ β₂ : Type} (h : β₁ = β₂) (a₁ a₂ : α)
    (b₁ : β₁) (b₂ : β₂) (ha : a₁ = a₂) (hb : HEq b₁ b₂) : HEq (a₁, b₁) (a₂, b₂) := by
  subst ha; cases h; cases hb; rfl

private lemma equiv_set_heq {ι : Type*} {γ : Type*} {S₁ S₂ : Set γ} (hS : S₁ = S₂)
    (σ₁ : ι ≃ S₁) (σ₂ : ι ≃ S₂) (h : ∀ i, (σ₁ i).1 = (σ₂ i).1) : HEq σ₁ σ₂ := by
  cases hS
  exact heq_of_eq (Equiv.ext fun i => Subtype.ext (h i))

open Classical in
lemma card_goodSeq_eq_tree_mul_factorial (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (GoodSeq k (k - 1)) =
      Fintype.card { T : SimpleGraph (Fin k) // T.IsTree } * Nat.factorial k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let orient (T : SimpleGraph (Fin k)) (hT : T.IsTree) (r : Fin k) (e : T.edgeSet) : Fin k × Fin k :=
    Classical.choose (exists_unique_orient T hT r e).exists
  have horient_spec : ∀ T hT r e, s((orient T hT r e).1, (orient T hT r e).2) = e.1 ∧
      T.dist r (orient T hT r e).2 = T.dist r (orient T hT r e).1 + 1 :=
    fun T hT r e => Classical.choose_spec (exists_unique_orient T hT r e).exists
  have hequiv : GoodSeq k (k - 1) ≃
      Σ T : { T : SimpleGraph (Fin k) // T.IsTree }, Fin k × (Fin (k - 1) ≃ T.1.edgeSet) :=
    { toFun := fun f =>
        let G := graphOf f.1
        have hcc : Fintype.card G.ConnectedComponent = 1 := by
          have hcc' : Fintype.card G.ConnectedComponent = k - (k - 1) := by
            convert card_connectedComponent_graphOf f
          omega
        have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcc.le
        have hconn : G.Connected :=
          ⟨fun u v => ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
        have hT : G.IsTree := ⟨hconn, f.2.2.2.2⟩
        let c0 := G.connectedComponentMk ⟨0, hk⟩
        let r := Classical.choose (exists_unique_root_in_component f c0).exists
        let σ : Fin (k - 1) ≃ G.edgeSet :=
          Equiv.ofBijective (fun i => ⟨s((f.1 i).1, (f.1 i).2), by
            rw [edgeSet_graphOf f.2.1]; exact ⟨i, rfl⟩⟩) ⟨fun i j h => f.2.2.2.1 (congrArg Subtype.val h),
              fun ⟨e, he⟩ => by
                rw [edgeSet_graphOf f.2.1] at he
                obtain ⟨i, rfl⟩ := he
                exact ⟨i, rfl⟩⟩
        ⟨⟨G, hT⟩, r, σ⟩
      invFun := fun ⟨⟨T, hT⟩, r, σ⟩ =>
        ⟨fun i => orient T hT r (σ i),
          fun i => by
            have h := (horient_spec T hT r (σ i)).2
            intro heq
            dsimp at h heq
            rw [heq] at h
            omega,
          fun i j hij => by
            have hi := horient_spec T hT r (σ i)
            have hj := horient_spec T hT r (σ j)
            dsimp at hij
            have hadji : T.Adj (orient T hT r (σ i)).1 (orient T hT r (σ i)).2 := by
              rw [← mem_edgeSet, hi.1]; exact (σ i).2
            have hadjj : T.Adj (orient T hT r (σ j)).1 (orient T hT r (σ j)).2 := by
              rw [← mem_edgeSet, hj.1]; exact (σ j).2
            rw [← hij] at hadjj
            have hfst : (orient T hT r (σ i)).1 = (orient T hT r (σ j)).1 :=
              eq_of_adj_of_dist_eq hT r _ _ _ hadji hadjj hi.2 (hij ▸ hj.2)
            have he_eq : (σ i).1 = (σ j).1 := by
              rw [← hi.1, ← hj.1, hfst, hij]
            exact σ.injective (Subtype.ext he_eq),
          fun i j hij => by
            have hi := horient_spec T hT r (σ i)
            have hj := horient_spec T hT r (σ j)
            dsimp at hij
            exact σ.injective (Subtype.ext (hi.1.symm.trans (hij.trans hj.1))),
          by
            have hgraph : graphOf (fun i => orient T hT r (σ i)) = T := by
              ext a b
              simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
              constructor
              · rintro ⟨⟨i, hi⟩, _⟩
                have hspec := (horient_spec T hT r (σ i)).1
                rw [← mem_edgeSet, ← hi, hspec]
                exact (σ i).2
              · intro hab
                obtain ⟨i, hi⟩ := σ.surjective ⟨s(a, b), hab⟩
                refine ⟨⟨i, ?_⟩, hab.ne⟩
                rw [(horient_spec T hT r (σ i)).1, hi]
            rw [hgraph]
            exact hT.isAcyclic⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        let G := graphOf f.1
        have hcc : Fintype.card G.ConnectedComponent = 1 := by
          have hcc' : Fintype.card G.ConnectedComponent = k - (k - 1) := by
            convert card_connectedComponent_graphOf f
          omega
        have hsub : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp hcc.le
        have hconn : G.Connected := ⟨fun u v => ConnectedComponent.eq.mp (Subsingleton.elim _ _)⟩
        have hT : G.IsTree := ⟨hconn, f.2.2.2.2⟩
        let r := Classical.choose (exists_unique_root_in_component f (G.connectedComponentMk ⟨0, hk⟩)).exists
        have hr_not : r ∉ Set.range (fun j => (f.1 j).2) :=
          (Classical.choose_spec (exists_unique_root_in_component f (G.connectedComponentMk ⟨0, hk⟩)).exists).2
        have hdist_dir : ∀ d : ℕ, ∀ j : Fin (k - 1), G.dist r (f.1 j).2 = d →
            G.dist r (f.1 j).2 = G.dist r (f.1 j).1 + 1 := by
          intro d
          induction d using Nat.strong_induction_on with
          | h d ih =>
            intro j hd
            have hadj : G.Adj (f.1 j).1 (f.1 j).2 := by
              rw [← mem_edgeSet, edgeSet_graphOf f.2.1]; exact ⟨j, rfl⟩
            rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h
            · exfalso
              have hne : r ≠ (f.1 j).2 := fun h0 => hr_not ⟨j, h0.symm⟩
              obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r (f.1 j).2
              obtain ⟨z, h1, w1, hlen1⟩ := walk_ne_nil_last w hne
              rw [hw, hd] at hlen1
              have hdz : G.dist r z ≤ d - 1 := by
                have := SimpleGraph.dist_le w1.reverse
                rw [Walk.length_reverse] at this
                omega
              have he_mem : s(z, (f.1 j).2) ∈ G.edgeSet := h1.symm
              rw [edgeSet_graphOf f.2.1] at he_mem
              obtain ⟨m, hm⟩ := he_mem
              rw [Sym2.eq_iff] at hm
              rcases hm with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩
              · have hmj : m = j := f.2.2.1 hm2
                subst hmj
                rw [hm1] at h
                omega
              · have hih := ih (G.dist r z) (by omega) m (by rw [hm2])
                rw [hm1, hm2] at hih
                omega
            · exact h
        exact (exists_unique_orient G hT r ⟨s((f.1 i).1, (f.1 i).2),
          by rw [edgeSet_graphOf f.2.1]; exact ⟨i, rfl⟩⟩).unique
          (horient_spec G hT r _) ⟨rfl, hdist_dir _ i rfl⟩
      right_inv := fun ⟨⟨T, hT⟩, r, σ⟩ => by
        have hgraph : graphOf (fun i => orient T hT r (σ i)) = T := by
          ext a b
          simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
          constructor
          · rintro ⟨⟨i, hi⟩, _⟩
            have hspec := (horient_spec T hT r (σ i)).1
            rw [← mem_edgeSet, ← hi, hspec]
            exact (σ i).2
          · intro hab
            obtain ⟨i, hi⟩ := σ.surjective ⟨s(a, b), hab⟩
            refine ⟨⟨i, ?_⟩, hab.ne⟩
            rw [(horient_spec T hT r (σ i)).1, hi]
        have hr_not : r ∉ Set.range (fun i => (orient T hT r (σ i)).2) := by
          rintro ⟨i, hi⟩
          have h := (horient_spec T hT r (σ i)).2
          dsimp at hi h
          rw [hi, SimpleGraph.dist_self] at h
          omega
        let f' : GoodSeq k (k - 1) := ⟨fun i => orient T hT r (σ i),
          fun i => by
            have h := (horient_spec T hT r (σ i)).2
            intro heq; dsimp at h heq; rw [heq] at h; omega,
          fun i j hij => by
            have hi := horient_spec T hT r (σ i)
            have hj := horient_spec T hT r (σ j)
            dsimp at hij
            have hadji : T.Adj (orient T hT r (σ i)).1 (orient T hT r (σ i)).2 := by
              rw [← mem_edgeSet, hi.1]; exact (σ i).2
            have hadjj : T.Adj (orient T hT r (σ j)).1 (orient T hT r (σ j)).2 := by
              rw [← mem_edgeSet, hj.1]; exact (σ j).2
            rw [← hij] at hadjj
            have hfst := eq_of_adj_of_dist_eq hT r _ _ _ hadji hadjj hi.2 (hij ▸ hj.2)
            exact σ.injective (Subtype.ext (hi.1.symm.trans (by rw [hfst, hij]; exact hj.1))),
          fun i j hij => by
            dsimp at hij
            exact σ.injective (Subtype.ext ((horient_spec T hT r (σ i)).1.symm.trans
              (hij.trans (horient_spec T hT r (σ j)).1))),
          by rw [hgraph]; exact hT.isAcyclic⟩
        refine sigma_eq (Subtype.ext hgraph) ?_
        apply prod_heq (congrArg (fun X : SimpleGraph (Fin k) => Fin (k - 1) ≃ X.edgeSet) hgraph)
        · dsimp
          exact (exists_unique_root_in_component f' ((graphOf f'.1).connectedComponentMk ⟨0, hk⟩)).unique
            (Classical.choose_spec (exists_unique_root_in_component f'
              ((graphOf f'.1).connectedComponentMk ⟨0, hk⟩)).exists)
            ⟨by rw [hgraph]; exact ConnectedComponent.eq.mpr (hT.connected r ⟨0, hk⟩), hr_not⟩
        · dsimp
          exact equiv_set_heq (congrArg SimpleGraph.edgeSet hgraph) _ σ
            (fun i => (horient_spec T hT r (σ i)).1) }
  rw [Fintype.card_congr hequiv, Fintype.card_sigma]
  have hterm : ∀ T : { T : SimpleGraph (Fin k) // T.IsTree },
      Fintype.card (Fin k × (Fin (k - 1) ≃ T.1.edgeSet)) = Nat.factorial k := fun T => by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hcard_e : Fintype.card T.1.edgeSet = k - 1 := by
      have h := T.2.card_edgeFinset
      rw [Fintype.card_fin] at h
      have h' : Fintype.card T.1.edgeSet + 1 = k := by simpa [SimpleGraph.edgeFinset_card] using h
      omega
    have heq : (Fin (k - 1) ≃ T.1.edgeSet) ≃ Equiv.Perm (Fin (k - 1)) :=
      Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hcard_e)
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, Nat.factorial_succ, ← hk_eq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

open Classical in
lemma cayley_formula (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card { T : SimpleGraph (Fin k) // T.IsTree } = k ^ (k - 2) := by
  have h1 := card_goodSeq k (by omega) (k - 1) (le_refl _)
  simp only [Nat.sub_self, Nat.factorial_zero, mul_one] at h1
  rw [card_goodSeq_eq_tree_mul_factorial k (by omega)] at h1
  have hk_eq : k = (k - 1) + 1 := by omega
  have hpow : k ^ (k - 1) = k ^ (k - 2) * k := by
    have : k - 1 = (k - 2) + 1 := by omega
    rw [this, pow_succ]
  have hfac : Nat.factorial k = k * Nat.factorial (k - 1) := by
    conv_lhs => rw [hk_eq, Nat.factorial_succ, ← hk_eq]
  rw [hpow, mul_assoc, ← hfac] at h1
  exact Nat.mul_right_cancel (Nat.factorial_pos k) h1

end OMA.Cayley

open Classical in
private lemma numSpanningTrees_top_eq (k : ℕ) :
    OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees
      (⊤ : SimpleGraph (Fin k)) = Fintype.card { T : SimpleGraph (Fin k) // T.IsTree } := by
  unfold OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun T => ⟨SimpleGraph.fromEdgeSet T.1, T.2.2⟩
      invFun := fun T => ⟨T.1.edgeSet, fun _ h => by simpa using T.1.not_isDiag_of_mem_edgeSet h,
        by simpa [SimpleGraph.fromEdgeSet_edgeSet] using T.2⟩
      left_inv := fun T => by
        ext e
        simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
        exact ⟨fun h => h.1, fun h => ⟨h, by simpa using T.2.1 h⟩⟩
      right_inv := fun T => by
        ext a b
        simp [SimpleGraph.fromEdgeSet_edgeSet] }

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H2 := by
  intro k hk
  rw [numSpanningTrees_top_eq k]
  exact OMA.Cayley.cayley_formula k hk
