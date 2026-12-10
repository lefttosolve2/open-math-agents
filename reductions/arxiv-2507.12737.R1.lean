import OMAStatements.S_arxiv_2507_12737

/-!
# Planar maximum-degree-six total 8-coloring: combinatorial reduction

Unconditionally proves:
1. Induced-subgraph heredity of `Planar` along order-preserving embeddings `Fin k ↪o Fin n`.
2. Greedy total 8-coloring for every finite simple graph with `G.maxDegree ≤ 3`.
3. Deletion and color-extension of vertices of degree at most `2` in any graph with `G.maxDegree ≤ 6`.
4. Connected-component assembly for total 8-colorings.

Combining these reduces the planar `Δ = 6` total 8-coloring problem to three hypotheses:
- `H1`: Euler's edge bound `|E(G)| ≤ 3 n - 6` for planar graphs on `n ≥ 3` vertices (the sole
  topological hypothesis).
- `H2`: Purely combinatorial total 8-coloring of connected graphs with `4 ≤ Δ ≤ 5`, minimum
  degree `≥ 3`, and hereditary edge density `|E(G[S])| ≤ 3 |S| - 6`.
- `H3`: Purely combinatorial total 8-coloring of connected graphs with `Δ = 6`, minimum
  degree `≥ 3`, and hereditary edge density `|E(G[S])| ≤ 3 |S| - 6`.
-/

namespace OMA.R_arxiv_2507_12737_R1

open Classical OMA.S_arxiv_2507_12737 SimpleGraph

private lemma sym2_eq_of_mem {α : Type*} {a b : α} (hab : a ≠ b) {e : Sym2 α}
    (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hab

private lemma planar_comap {k n : ℕ} {G : SimpleGraph (Fin n)} (f : Fin k ↪o Fin n)
    (hP : Planar G) : Planar (G.comap f) := by
  rcases hP with ⟨pos, hpos, arc, harc, havoid, hdisj⟩
  let mapEdge : DrawingEdge (G.comap f) → DrawingEdge G :=
    fun e => ⟨(f e.1.1, f e.1.2), f.strictMono e.2.1, e.2.2⟩
  have hmap_inj : Function.Injective mapEdge := by
    intro e₁ e₂ h
    apply Subtype.ext
    apply Prod.ext
    · exact f.injective (congrArg (fun x => x.1.1) h)
    · exact f.injective (congrArg (fun x => x.1.2) h)
  refine ⟨pos ∘ f, hpos.comp f.injective, fun e => arc (mapEdge e), ?_, ?_, ?_⟩
  · intro e
    exact harc (mapEdge e)
  · intro e v
    exact havoid (mapEdge e) (f v)
  · intro e₁ e₂ hne
    exact hdisj (mapEdge e₁) (mapEdge e₂) (fun h => hne (hmap_inj h))

private lemma comap_maxDegree_le {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin k ↪o Fin n) [DecidableRel (G.comap f).Adj] :
    (G.comap f).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hle : (G.comap f).degree v ≤ G.degree (f v) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
      exact hw
    · intro a _ b _ hab
      exact f.injective hab
  exact hle.trans (G.degree_le_maxDegree (f v))

private lemma card_incident_edges_le_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  have hmap : ∀ e ∈ Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))),
      ∃ w ∈ G.neighborFinset v, (e : Sym2 (Fin n)) = s(v, w) := by
    intro e he
    have hv : v ∈ (e : Sym2 (Fin n)) := (Finset.mem_filter.mp he).2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
    refine ⟨w, ?_, hw⟩
    rw [mem_neighborFinset]
    have hadj := e.2
    rw [hw] at hadj
    exact hadj
  choose g hg_mem hg_eq using hmap
  let S := Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))
  change S.card ≤ (G.neighborFinset v).card
  calc S.card = S.attach.card := Finset.card_attach.symm
    _ = (S.attach.image (fun e => g e.1 e.2)).card := by
          symm
          refine Finset.card_image_of_injective _ ?_
          intro e₁ e₂ heq
          dsimp only at heq
          apply Subtype.ext; apply Subtype.ext
          rw [hg_eq e₁.1 e₁.2, hg_eq e₂.1 e₂.2, heq]
    _ ≤ (G.neighborFinset v).card := by
          refine Finset.card_le_card fun w hw => ?_
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hw
          exact hg_mem e.1 e.2

private lemma card_incident_edges_erase_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (huv : G.Adj u v) :
    (Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)) ∧ v ∉ (e : Sym2 (Fin n)))).card ≤
      G.degree u - 1 := by
  have hsub : Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)) ∧ v ∉ (e : Sym2 (Fin n))) ⊆
      (Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)))).erase ⟨s(u, v), huv⟩ := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at he ⊢
    refine ⟨?_, he.1⟩
    intro hEq
    apply he.2
    rw [hEq]
    exact Sym2.mem_mk_right u v
  have hmem : (⟨s(u, v), huv⟩ : G.edgeSet) ∈ Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n))) := by
    simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at h1
  have h2 := card_incident_edges_le_degree G u
  omega

private lemma greedy_total_coloring_le_three {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 3) :
    ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color := by
  let conf : Fin n ⊕ G.edgeSet → Fin n ⊕ G.edgeSet → Prop := fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 (Fin n))
    | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 (Fin n))
    | Sum.inr e, Sum.inr f => e ≠ f ∧ ∃ v, v ∈ (e : Sym2 (Fin n)) ∧ v ∈ (f : Sym2 (Fin n))
  have hconf_symm : ∀ x y, conf x y → conf y x := by
    intro x y h
    cases x <;> cases y <;> dsimp [conf] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩
  have hconf_irrefl : ∀ x, ¬ conf x x := by
    intro x
    cases x <;> dsimp [conf]
    · exact G.loopless.irrefl _
    · intro h; exact h.1 rfl
  have hconf_card : ∀ x : Fin n ⊕ G.edgeSet, (Finset.univ.filter (conf x)).card ≤ 6 := by
    intro x
    cases x with
    | inl v =>
      let A : Finset (Fin n ⊕ G.edgeSet) := (G.neighborFinset v).image Sum.inl
      let B : Finset (Fin n ⊕ G.edgeSet) :=
        (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).image Sum.inr
      have hsub : Finset.univ.filter (conf (Sum.inl v)) ⊆ A ∪ B := by
        intro y hy
        have hxy : conf (Sum.inl v) y := (Finset.mem_filter.mp hy).2
        cases y with
        | inl u =>
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, (mem_neighborFinset G v u).mpr hxy, rfl⟩)
        | inr e =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩)
      have hA : A.card ≤ G.degree v := (Finset.card_image_le).trans (by rw [G.card_neighborFinset_eq_degree])
      have hB : B.card ≤ G.degree v := (Finset.card_image_le).trans (card_incident_edges_le_degree G v)
      have hdeg := (G.degree_le_maxDegree v).trans hΔ
      calc (Finset.univ.filter (conf (Sum.inl v))).card
          ≤ (A ∪ B).card := Finset.card_le_card hsub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ 6 := by omega
    | inr e =>
      rcases e with ⟨eVal, he⟩
      induction eVal using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        let A : Finset (Fin n ⊕ G.edgeSet) := {Sum.inl u, Sum.inl v}
        let B₁ : Finset (Fin n ⊕ G.edgeSet) :=
          (Finset.univ.filter (fun f : G.edgeSet => u ∈ (f : Sym2 (Fin n)) ∧ v ∉ (f : Sym2 (Fin n)))).image Sum.inr
        let B₂ : Finset (Fin n ⊕ G.edgeSet) :=
          (Finset.univ.filter (fun f : G.edgeSet => v ∈ (f : Sym2 (Fin n)) ∧ u ∉ (f : Sym2 (Fin n)))).image Sum.inr
        have hsub : Finset.univ.filter (conf (Sum.inr ⟨s(u, v), he⟩)) ⊆ A ∪ (B₁ ∪ B₂) := by
          intro y hy
          have hxy : conf (Sum.inr ⟨s(u, v), he⟩) y := (Finset.mem_filter.mp hy).2
          cases y with
          | inl w =>
            dsimp [conf] at hxy
            rw [Sym2.mem_iff] at hxy
            rcases hxy with rfl | rfl
            · exact Finset.mem_union_left _ (by simp [A])
            · exact Finset.mem_union_left _ (by simp [A])
          | inr f =>
            dsimp [conf] at hxy
            rcases hxy with ⟨hne, w, hw1, hw2⟩
            rw [Sym2.mem_iff] at hw1
            rcases hw1 with rfl | rfl
            · have hvnot : v ∉ (f : Sym2 (Fin n)) := by
                intro hvf
                apply hne
                apply Subtype.ext
                exact (sym2_eq_of_mem huv.ne hw2 hvf).symm
              exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hvnot⟩, rfl⟩))
            · have hunot : u ∉ (f : Sym2 (Fin n)) := by
                intro huf
                apply hne
                apply Subtype.ext
                exact (sym2_eq_of_mem huv.ne huf hw2).symm
              exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, hunot⟩, rfl⟩))
        have hA : A.card ≤ 2 := Finset.card_le_two
        have hB₁ : B₁.card ≤ G.degree u - 1 :=
          (Finset.card_image_le).trans (card_incident_edges_erase_le G u v huv)
        have hB₂ : B₂.card ≤ G.degree v - 1 :=
          (Finset.card_image_le).trans (card_incident_edges_erase_le G v u huv.symm)
        have hdu := (G.degree_le_maxDegree u).trans hΔ
        have hdv := (G.degree_le_maxDegree v).trans hΔ
        calc (Finset.univ.filter (conf (Sum.inr ⟨s(u, v), he⟩))).card
            ≤ (A ∪ (B₁ ∪ B₂)).card := Finset.card_le_card hsub
          _ ≤ A.card + (B₁ ∪ B₂).card := Finset.card_union_le _ _
          _ ≤ A.card + (B₁.card + B₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ 6 := by omega
  have hS : ∀ S : Finset (Fin n ⊕ G.edgeSet), ∃ color : Fin n ⊕ G.edgeSet → Fin 8,
      ∀ x ∈ S, ∀ y ∈ S, conf x y → color x ≠ color y := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let used : Finset (Fin 8) := (s.filter (conf a)).image c
      have hused : used.card < (Finset.univ : Finset (Fin 8)).card := by
        have h1 : used.card ≤ (Finset.univ.filter (conf a)).card :=
          (Finset.card_image_le).trans (Finset.card_le_card (fun y hy =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩))
        have h2 := hconf_card a
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun x => if x = a then col else c x, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (hconf_irrefl _)
      · have hya : y ≠ x := fun h => ha (h ▸ hy)
        simp only [↓reduceIte, if_neg hya]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
      · have hxa : x ≠ y := fun h => ha (h ▸ hx)
        simp only [if_neg hxa, ↓reduceIte]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hconf_symm x y hxy⟩, heq⟩)
      · have hxa : x ≠ a := fun h => ha (h ▸ hx)
        have hya : y ≠ a := fun h => ha (h ▸ hy)
        simp only [if_neg hxa, if_neg hya]
        exact hc x hx y hy hxy
  obtain ⟨c, hc⟩ := hS Finset.univ
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v huv
    exact hc (Sum.inl u) (Finset.mem_univ _) (Sum.inl v) (Finset.mem_univ _) huv
  · intro e f hne hshare
    exact hc (Sum.inr e) (Finset.mem_univ _) (Sum.inr f) (Finset.mem_univ _) ⟨hne, hshare⟩
  · intro v e hv
    exact hc (Sum.inl v) (Finset.mem_univ _) (Sum.inr e) (Finset.mem_univ _) hv

private lemma extend_from_delete_low_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 6) (v : Fin n) (hdv : G.degree v ≤ 2)
    (hdel : ∀ (f : Fin (Finset.univ.erase v).card ↪o Fin n),
      (Set.range f = {w : Fin n | w ≠ v}) →
      ∃ c' : Fin (Finset.univ.erase v).card ⊕ (G.comap f).edgeSet → Fin 8,
        IsTotalColoring (G.comap f) c') :
    ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color := by
  let S : Finset (Fin n) := Finset.univ.erase v
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let f : Fin S.card ↪o Fin n := eS.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hrange : Set.range f = {w : Fin n | w ≠ v} := by
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_erase.mp (eS i).2).1
    · intro hw
      refine ⟨eS.symm ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩, ?_⟩
      simp
  obtain ⟨c', hc'⟩ := hdel f hrange
  let invV : ∀ w : Fin n, w ≠ v → Fin S.card :=
    fun w hw => eS.symm ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩
  have hinvV_eq : ∀ w (hw : w ≠ v), f (invV w hw) = w := by
    intro w hw
    simp [invV, f]
  have hinvV_inj : ∀ w₁ hw₁ w₂ hw₂, invV w₁ hw₁ = invV w₂ hw₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ h
    have := congrArg f h
    rwa [hinvV_eq w₁ hw₁, hinvV_eq w₂ hw₂] at this
  have hliftEdge : ∀ (e : G.edgeSet), v ∉ (e : Sym2 (Fin n)) →
      ∃ e' : (G.comap f).edgeSet, (e' : Sym2 (Fin S.card)).map f = (e : Sym2 (Fin n)) := by
    intro e hvnot
    rcases e with ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ a b =>
      have ha : a ≠ v := fun h => hvnot (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v := fun h => hvnot (h ▸ Sym2.mem_mk_right a b)
      have hadj' : (G.comap f).Adj (invV a ha) (invV b hb) := by
        change G.Adj (f (invV a ha)) (f (invV b hb))
        rwa [hinvV_eq a ha, hinvV_eq b hb]
      refine ⟨⟨s(invV a ha, invV b hb), hadj'⟩, ?_⟩
      simp [hinvV_eq]
  choose liftEdge hliftEdge_eq using hliftEdge
  have hliftEdge_inj : ∀ e₁ h₁ e₂ h₂, liftEdge e₁ h₁ = liftEdge e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ h
    apply Subtype.ext
    rw [← hliftEdge_eq e₁ h₁, ← hliftEdge_eq e₂ h₂, h]
  have hliftEdge_mem : ∀ (e : G.edgeSet) (he : v ∉ (e : Sym2 (Fin n))) (w : Fin n) (hw : w ≠ v),
      invV w hw ∈ (liftEdge e he : Sym2 (Fin S.card)) ↔ w ∈ (e : Sym2 (Fin n)) := by
    intro e he w hw
    rw [← hliftEdge_eq e he, Sym2.mem_map]
    constructor
    · intro hmem
      exact ⟨invV w hw, hmem, hinvV_eq w hw⟩
    · rintro ⟨x, hx, hxw⟩
      have hxeq : x = invV w hw := f.injective (hxw.trans (hinvV_eq w hw).symm)
      exact hxeq ▸ hx
  -- Forbidden colors from G' for an edge {v, u}
  let forbFromG' : ∀ u : Fin n, G.Adj v u → Finset (Fin 8) := fun u huv =>
    let hu : u ≠ v := huv.ne.symm
    insert (c' (Sum.inl (invV u hu)))
      ((Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)) ∧ v ∉ (e : Sym2 (Fin n)))).attach.image
        (fun e => c' (Sum.inr (liftEdge e.1 (Finset.mem_filter.mp e.2).2.2))))
  have hforb_card : ∀ u (huv : G.Adj v u), (forbFromG' u huv).card ≤ 6 := by
    intro u huv
    dsimp [forbFromG']
    let E_u := Finset.univ.filter (fun e : G.edgeSet => u ∈ (e : Sym2 (Fin n)) ∧ v ∉ (e : Sym2 (Fin n)))
    let img := E_u.attach.image (fun e => c' (Sum.inr (liftEdge e.1 (Finset.mem_filter.mp e.2).2.2)))
    have h1 : (insert (c' (Sum.inl (invV u huv.ne.symm))) img).card ≤ 1 + E_u.card := by
      have h_ins := Finset.card_insert_le (c' (Sum.inl (invV u huv.ne.symm))) img
      have h_img : img.card ≤ E_u.attach.card := Finset.card_image_le
      rw [Finset.card_attach] at h_img
      omega
    have h2 : E_u.card ≤ G.degree u - 1 := card_incident_edges_erase_le G u v huv.symm
    have hdu := (G.degree_le_maxDegree u).trans hΔ
    change (insert (c' (Sum.inl (invV u huv.ne.symm))) img).card ≤ 6
    omega
  -- Color the <= 2 edges incident to v
  have hinc_color : ∀ T : Finset (Fin n), T ⊆ G.neighborFinset v →
      ∃ ce : Fin n → Fin 8,
        (∀ u ∈ T, ∀ huv : G.Adj v u, ce u ∉ forbFromG' u huv) ∧
        (∀ u₁ ∈ T, ∀ u₂ ∈ T, u₁ ≠ u₂ → ce u₁ ≠ ce u₂) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a t ha ih =>
      have ht : t ⊆ G.neighborFinset v := (Finset.subset_insert a t).trans hT
      obtain ⟨ce, hce1, hce2⟩ := ih ht
      have hav : G.Adj v a := (mem_neighborFinset G v a).mp (hT (Finset.mem_insert_self a t))
      have ht_card : t.card ≤ 1 := by
        have hlt : t.card < (insert a t).card := by rw [Finset.card_insert_of_notMem ha]; omega
        have hle : (insert a t).card ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card hT
        omega
      let bad : Finset (Fin 8) := forbFromG' a hav ∪ t.image ce
      have hbad : bad.card < (Finset.univ : Finset (Fin 8)).card := by
        have h1 : bad.card ≤ (forbFromG' a hav).card + (t.image ce).card := Finset.card_union_le _ _
        have h2 := hforb_card a hav
        have h3 : (t.image ce).card ≤ t.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
      refine ⟨fun x => if x = a then col else ce x, ?_, ?_⟩
      · intro u hu huv
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · simp only [↓reduceIte]
          intro hm
          exact hcol (Finset.mem_union_left _ hm)
        · have hua : u ≠ a := fun h => ha (h ▸ hu)
          simp only [if_neg hua]
          exact hce1 u hu huv
      · intro u₁ hu₁ u₂ hu₂ hne
        rw [Finset.mem_insert] at hu₁ hu₂
        rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
        · exact absurd rfl hne
        · have h2a : u₂ ≠ u₁ := hne.symm
          simp only [↓reduceIte, if_neg h2a]
          intro heq
          exact hcol (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₂, hu₂, heq.symm⟩))
        · simp only [if_neg hne, ↓reduceIte]
          intro heq
          exact hcol (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₁, hu₁, heq⟩))
        · have h1a : u₁ ≠ a := fun h => ha (h ▸ hu₁)
          have h2a : u₂ ≠ a := fun h => ha (h ▸ hu₂)
          simp only [if_neg h1a, if_neg h2a]
          exact hce2 u₁ hu₁ u₂ hu₂ hne
  obtain ⟨ce, hce_forb, hce_inj⟩ := hinc_color (G.neighborFinset v) (Finset.Subset.refl _)
  -- Pick a color for vertex v avoiding neighbors' colors and incident edges' colors
  let badV : Finset (Fin 8) :=
    (G.neighborFinset v).attach.image (fun u => c' (Sum.inl (invV u.1 ((mem_neighborFinset G v u.1).mp u.2).ne.symm))) ∪
    (G.neighborFinset v).image ce
  have hbadV : badV.card < (Finset.univ : Finset (Fin 8)).card := by
    have h1 : badV.card ≤ ((G.neighborFinset v).attach.image _).card + ((G.neighborFinset v).image ce).card :=
      Finset.card_union_le _ _
    have h2 : ((G.neighborFinset v).attach.image
        (fun u => c' (Sum.inl (invV u.1 ((mem_neighborFinset G v u.1).mp u.2).ne.symm)))).card ≤ G.degree v := by
      calc _ ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = (G.neighborFinset v).card := Finset.card_attach
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    have h3 : ((G.neighborFinset v).image ce).card ≤ G.degree v := by
      calc _ ≤ (G.neighborFinset v).card := Finset.card_image_le
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨colV, _, hcolV⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadV
  -- Extract the other endpoint of an edge incident to v
  have hother : ∀ (e : G.edgeSet), v ∈ (e : Sym2 (Fin n)) →
      ∃ u : Fin n, G.Adj v u ∧ (e : Sym2 (Fin n)) = s(v, u) := by
    intro e hv
    obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv
    have hadj := e.2
    rw [hu] at hadj
    exact ⟨u, hadj, hu⟩
  choose otherEnd hother_adj hother_eq using hother
  let color : Fin n ⊕ G.edgeSet → Fin 8 := fun x =>
    match x with
    | Sum.inl w => if hw : w = v then colV else c' (Sum.inl (invV w hw))
    | Sum.inr e => if he : v ∈ (e : Sym2 (Fin n)) then ce (otherEnd e he) else c' (Sum.inr (liftEdge e he))
  refine ⟨color, ?_, ?_, ?_⟩
  · -- Vertex-vertex
    intro x y hxy
    by_cases hx : x = v
    · subst hx
      have hy : y ≠ x := hxy.ne.symm
      simp only [color, ↓reduceDIte, dif_neg hy]
      intro heq
      apply hcolV
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
      exact ⟨⟨y, (mem_neighborFinset G x y).mpr hxy⟩, Finset.mem_attach _ _, heq.symm⟩
    · by_cases hy : y = v
      · subst hy
        simp only [color, dif_neg hx, ↓reduceDIte]
        intro heq
        apply hcolV
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        exact ⟨⟨x, (mem_neighborFinset G y x).mpr hxy.symm⟩, Finset.mem_attach _ _, heq⟩
      · simp only [color, dif_neg hx, dif_neg hy]
        have hadj' : (G.comap f).Adj (invV x hx) (invV y hy) := by
          change G.Adj (f (invV x hx)) (f (invV y hy))
          rwa [hinvV_eq x hx, hinvV_eq y hy]
        exact hc'.1 _ _ hadj'
  · -- Edge-edge
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    by_cases h1 : v ∈ (e₁ : Sym2 (Fin n)) <;> by_cases h2 : v ∈ (e₂ : Sym2 (Fin n))
    · simp only [color, dif_pos h1, dif_pos h2]
      have hu1 := hother_adj e₁ h1
      have hu2 := hother_adj e₂ h2
      have hne_u : otherEnd e₁ h1 ≠ otherEnd e₂ h2 := by
        intro heq
        apply hne
        apply Subtype.ext
        rw [hother_eq e₁ h1, hother_eq e₂ h2, heq]
      exact hce_inj _ ((mem_neighborFinset G v _).mpr hu1) _ ((mem_neighborFinset G v _).mpr hu2) hne_u
    · simp only [color, dif_pos h1, dif_neg h2]
      have hw_ne : w ≠ v := fun h => h2 (h ▸ hw2)
      have hw_eq : w = otherEnd e₁ h1 := by
        rw [hother_eq e₁ h1, Sym2.mem_iff] at hw1
        rcases hw1 with rfl | rfl
        · exact absurd rfl hw_ne
        · rfl
      subst hw_eq
      intro heq
      have hforb := hce_forb (otherEnd e₁ h1) ((mem_neighborFinset G v _).mpr (hother_adj e₁ h1)) (hother_adj e₁ h1)
      apply hforb
      rw [heq]
      dsimp [forbFromG']
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      refine ⟨⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2, h2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · simp only [color, dif_neg h1, dif_pos h2]
      have hw_ne : w ≠ v := fun h => h1 (h ▸ hw1)
      have hw_eq : w = otherEnd e₂ h2 := by
        rw [hother_eq e₂ h2, Sym2.mem_iff] at hw2
        rcases hw2 with rfl | rfl
        · exact absurd rfl hw_ne
        · rfl
      subst hw_eq
      intro heq
      have hforb := hce_forb (otherEnd e₂ h2) ((mem_neighborFinset G v _).mpr (hother_adj e₂ h2)) (hother_adj e₂ h2)
      apply hforb
      rw [← heq]
      dsimp [forbFromG']
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      refine ⟨⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, h1⟩⟩, Finset.mem_attach _ _, rfl⟩
    · simp only [color, dif_neg h1, dif_neg h2]
      have hw_ne : w ≠ v := fun h => h1 (h ▸ hw1)
      have hne' : liftEdge e₁ h1 ≠ liftEdge e₂ h2 := fun h => hne (hliftEdge_inj e₁ h1 e₂ h2 h)
      exact hc'.2.1 _ _ hne' ⟨invV w hw_ne,
        (hliftEdge_mem e₁ h1 w hw_ne).mpr hw1,
        (hliftEdge_mem e₂ h2 w hw_ne).mpr hw2⟩
  · -- Vertex-edge
    intro w e hw
    by_cases hwv : w = v
    · subst hwv
      simp only [color, ↓reduceDIte, dif_pos hw]
      intro heq
      apply hcolV
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨otherEnd e hw, (mem_neighborFinset G w _).mpr (hother_adj e hw), heq.symm⟩)
    · by_cases hev : v ∈ (e : Sym2 (Fin n))
      · simp only [color, dif_neg hwv, dif_pos hev]
        have hw_eq : w = otherEnd e hev := by
          rw [hother_eq e hev, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact absurd rfl hwv
          · rfl
        subst hw_eq
        intro heq
        have hforb := hce_forb (otherEnd e hev) ((mem_neighborFinset G v _).mpr (hother_adj e hev)) (hother_adj e hev)
        apply hforb
        rw [← heq]
        dsimp [forbFromG']
        exact Finset.mem_insert_self _ _
      · simp only [color, dif_neg hwv, dif_neg hev]
        exact hc'.2.2 (invV w hwv) (liftEdge e hev) ((hliftEdge_mem e hev w hwv).mpr hw)

private lemma connected_components_total_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcomp : ∀ (C : G.ConnectedComponent) (S : Finset (Fin n)),
      (∀ v : Fin n, v ∈ S ↔ G.connectedComponentMk v = C) →
      ∃ c : Fin S.card ⊕ (G.comap ((S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))).edgeSet → Fin 8,
        IsTotalColoring (G.comap ((S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))) c) :
    ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color := by
  let compSet : G.ConnectedComponent → Finset (Fin n) :=
    fun C => Finset.univ.filter (fun v => G.connectedComponentMk v = C)
  have hcompSet : ∀ C v, v ∈ compSet C ↔ G.connectedComponentMk v = C := by
    intro C v; simp [compSet]
  let fC : ∀ C : G.ConnectedComponent, Fin (compSet C).card ↪o Fin n :=
    fun C => ((compSet C).orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hcol : ∀ C : G.ConnectedComponent,
      ∃ c : Fin (compSet C).card ⊕ (G.comap (fC C)).edgeSet → Fin 8,
        IsTotalColoring (G.comap (fC C)) c := fun C => hcomp C (compSet C) (hcompSet C)
  choose cC hcC using hcol
  let idxV : ∀ v : Fin n, Fin (compSet (G.connectedComponentMk v)).card :=
    fun v => ((compSet (G.connectedComponentMk v)).orderIsoOfFin rfl).symm
      ⟨v, (hcompSet _ v).mpr rfl⟩
  have hfC_idxV : ∀ v : Fin n, fC (G.connectedComponentMk v) (idxV v) = v := by
    intro v; simp [fC, idxV]
  have hedge_comp : ∀ e : G.edgeSet, ∃ C : G.ConnectedComponent,
      ∀ v ∈ (e : Sym2 (Fin n)), G.connectedComponentMk v = C := by
    intro e
    rcases e with ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      refine ⟨G.connectedComponentMk u, ?_⟩
      intro w hw
      rw [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (ConnectedComponent.sound he.reachable).symm
  choose eComp heComp using hedge_comp
  have hlC : ∀ e : G.edgeSet,
      ∃ e' : (G.comap (fC (eComp e))).edgeSet,
        (e' : Sym2 (Fin (compSet (eComp e)).card)).map (fC (eComp e)) = (e : Sym2 (Fin n)) := by
    intro e
    rcases e with ⟨eVal, he⟩
    induction eVal using Sym2.ind with
    | _ u v =>
      have hu : G.connectedComponentMk u = eComp ⟨s(u, v), he⟩ := heComp ⟨s(u, v), he⟩ u (Sym2.mem_mk_left u v)
      have hv : G.connectedComponentMk v = eComp ⟨s(u, v), he⟩ := heComp ⟨s(u, v), he⟩ v (Sym2.mem_mk_right u v)
      let iu := ((compSet (eComp ⟨s(u, v), he⟩)).orderIsoOfFin rfl).symm ⟨u, (hcompSet _ u).mpr hu⟩
      let iv := ((compSet (eComp ⟨s(u, v), he⟩)).orderIsoOfFin rfl).symm ⟨v, (hcompSet _ v).mpr hv⟩
      have hadj' : (G.comap (fC (eComp ⟨s(u, v), he⟩))).Adj iu iv := by
        change G.Adj (fC _ iu) (fC _ iv)
        simpa [fC, iu, iv] using he
      refine ⟨⟨s(iu, iv), hadj'⟩, ?_⟩
      simp [fC, iu, iv]
  choose liftE hliftE using hlC
  let color : Fin n ⊕ G.edgeSet → Fin 8 := fun x =>
    match x with
    | Sum.inl v => cC (G.connectedComponentMk v) (Sum.inl (idxV v))
    | Sum.inr e => cC (eComp e) (Sum.inr (liftE e))
  refine ⟨color, ?_, ?_, ?_⟩
  · intro u v huv
    have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    dsimp [color]
    let iu := ((compSet (G.connectedComponentMk u)).orderIsoOfFin rfl).symm ⟨u, (hcompSet _ u).mpr rfl⟩
    let iv := ((compSet (G.connectedComponentMk u)).orderIsoOfFin rfl).symm ⟨v, (hcompSet _ v).mpr hC.symm⟩
    have hcast : ∀ C₁ C₂ (h : C₁ = C₂) (x : Fin n) (hx₁ : G.connectedComponentMk x = C₁)
        (hx₂ : G.connectedComponentMk x = C₂),
        cC C₂ (Sum.inl (((compSet C₂).orderIsoOfFin rfl).symm ⟨x, (hcompSet _ x).mpr hx₂⟩)) =
        cC C₁ (Sum.inl (((compSet C₁).orderIsoOfFin rfl).symm ⟨x, (hcompSet _ x).mpr hx₁⟩)) := by
      intro C₁ C₂ h x hx₁ hx₂; subst h; rfl
    change cC (G.connectedComponentMk u) (Sum.inl iu) ≠ cC (G.connectedComponentMk v) (Sum.inl (idxV v))
    rw [hcast (G.connectedComponentMk u) (G.connectedComponentMk v) hC v hC.symm rfl]
    have hadj' : (G.comap (fC (G.connectedComponentMk u))).Adj iu iv := by
      change G.Adj (fC _ iu) (fC _ iv)
      simpa [fC, iu, iv] using huv
    exact (hcC (G.connectedComponentMk u)).1 iu iv hadj'
  · intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    have hC1 : G.connectedComponentMk w = eComp e₁ := heComp e₁ w hw1
    have hC2 : G.connectedComponentMk w = eComp e₂ := heComp e₂ w hw2
    have hC : eComp e₁ = eComp e₂ := hC1.symm.trans hC2
    dsimp [color]
    have hcast : ∀ C₁ C₂ (h : C₁ = C₂)
        (e₁' : (G.comap (fC C₁)).edgeSet) (e₂' : (G.comap (fC C₂)).edgeSet),
        (e₁' : Sym2 _).map (fC C₁) = (e₁ : Sym2 (Fin n)) →
        (e₂' : Sym2 _).map (fC C₂) = (e₂ : Sym2 (Fin n)) →
        G.connectedComponentMk w = C₁ →
        cC C₁ (Sum.inr e₁') ≠ cC C₂ (Sum.inr e₂') := by
      intro C₁ C₂ h
      subst h
      intro e₁' e₂' h1' h2' hwC
      have hne' : e₁' ≠ e₂' := by
        intro heq
        apply hne
        apply Subtype.ext
        rw [← h1', ← h2', heq]
      let iw := ((compSet C₁).orderIsoOfFin rfl).symm ⟨w, (hcompSet _ w).mpr hwC⟩
      have hmem1 : iw ∈ (e₁' : Sym2 _) := by
        have hm : w ∈ (e₁' : Sym2 _).map (fC C₁) := by rwa [h1']
        rw [Sym2.mem_map] at hm
        rcases hm with ⟨x, hx, hxw⟩
        have hxiw : x = iw := (fC C₁).injective (by simpa [fC, iw] using hxw)
        exact hxiw ▸ hx
      have hmem2 : iw ∈ (e₂' : Sym2 _) := by
        have hm : w ∈ (e₂' : Sym2 _).map (fC C₁) := by rwa [h2']
        rw [Sym2.mem_map] at hm
        rcases hm with ⟨x, hx, hxw⟩
        have hxiw : x = iw := (fC C₁).injective (by simpa [fC, iw] using hxw)
        exact hxiw ▸ hx
      exact (hcC C₁).2.1 e₁' e₂' hne' ⟨iw, hmem1, hmem2⟩
    exact hcast (eComp e₁) (eComp e₂) hC (liftE e₁) (liftE e₂) (hliftE e₁) (hliftE e₂) hC1
  · intro v e hv
    have hC : G.connectedComponentMk v = eComp e := heComp e v hv
    dsimp [color]
    let iv := ((compSet (eComp e)).orderIsoOfFin rfl).symm ⟨v, (hcompSet _ v).mpr hC⟩
    have hcast : ∀ C₁ C₂ (h : C₁ = C₂) (x : Fin n) (hx₁ : G.connectedComponentMk x = C₁)
        (hx₂ : G.connectedComponentMk x = C₂),
        cC C₁ (Sum.inl (((compSet C₁).orderIsoOfFin rfl).symm ⟨x, (hcompSet _ x).mpr hx₁⟩)) =
        cC C₂ (Sum.inl (((compSet C₂).orderIsoOfFin rfl).symm ⟨x, (hcompSet _ x).mpr hx₂⟩)) := by
      intro C₁ C₂ h x hx₁ hx₂; subst h; rfl
    rw [hcast (G.connectedComponentMk v) (eComp e) hC v rfl hC]
    have hmem : iv ∈ (liftE e : Sym2 _) := by
      have hm : v ∈ (liftE e : Sym2 _).map (fC (eComp e)) := by rwa [hliftE e]
      rw [Sym2.mem_map] at hm
      rcases hm with ⟨x, hx, hxv⟩
      have hxiv : x = iv := (fC (eComp e)).injective (by simpa [fC, iv] using hxv)
      exact hxiv ▸ hx
    exact (hcC (eComp e)).2.2 iv (liftE e) hmem

private lemma comap_connected_of_component {n : ℕ} (G : SimpleGraph (Fin n))
    (C : G.ConnectedComponent) (S : Finset (Fin n))
    (hS : ∀ v : Fin n, v ∈ S ↔ G.connectedComponentMk v = C) :
    (G.comap ((S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))).Connected := by
  let f : Fin S.card ↪o Fin n := (S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hne : Nonempty (Fin S.card) := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    have hvS : v ∈ S := (hS v).mpr hv
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨v, hvS⟩⟩
  refine ⟨fun a b => ?_⟩
  have hreach : G.Reachable (f a) (f b) := by
    have ha : G.connectedComponentMk (f a) = C := (hS (f a)).mp ((S.orderIsoOfFin rfl) a).2
    have hb : G.connectedComponentMk (f b) = C := (hS (f b)).mp ((S.orderIsoOfFin rfl) b).2
    exact ConnectedComponent.exact (ha.trans hb.symm)
  obtain ⟨w⟩ := hreach
  suffices ∀ {x y : Fin n} (p : G.Walk x y) (ix iy : Fin S.card),
      f ix = x → f iy = y → (G.comap f).Reachable ix iy from this w a b rfl rfl
  intro x y p
  induction p with
  | nil =>
    intro ix iy hx hy
    have : ix = iy := f.injective (hx.trans hy.symm)
    subst this
    exact Reachable.refl _
  | @cons u v w huv p ih =>
    intro iu iw hu hw
    have huC : G.connectedComponentMk u = C := by
      rw [← hu]; exact (hS _).mp ((S.orderIsoOfFin rfl) iu).2
    have hvC : G.connectedComponentMk v = C :=
      (ConnectedComponent.sound huv.reachable).symm.trans huC
    let iv : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨v, (hS v).mpr hvC⟩
    have hiv : f iv = v := by simp [f, iv]
    have huv' : (G.comap f).Adj iu iv := by
      change G.Adj (f iu) (f iv)
      rwa [hu, hiv]
    exact huv'.reachable.trans (ih iv iw hiv hw)

private lemma comap_degree_eq_of_component {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) (S : Finset (Fin n))
    (hS : ∀ v : Fin n, v ∈ S ↔ G.connectedComponentMk v = C)
    (i : Fin S.card) :
    (G.comap ((S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _))).degree i =
      G.degree (((S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)) i) := by
  let f : Fin S.card ↪o Fin n := (S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  change (G.comap f).degree i = G.degree (f i)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    rw [mem_neighborFinset] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact f.injective h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hiC : G.connectedComponentMk (f i) = C := (hS (f i)).mp ((S.orderIsoOfFin rfl) i).2
    have hwC : G.connectedComponentMk w = C :=
      (ConnectedComponent.sound hw.reachable).symm.trans hiC
    let j : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨w, (hS w).mpr hwC⟩
    have hfj : f j = w := by simp [f, j]
    refine ⟨j, ?_, hfj⟩
    rw [mem_neighborFinset]
    change G.Adj (f i) (f j)
    rwa [hfj]

private lemma hereditary_edge_bound_of_planar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hP : Planar G)
    (heuler : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      Planar H → 3 ≤ m → H.edgeFinset.card ≤ 3 * m - 6) :
    ∀ S : Finset (Fin n), 3 ≤ S.card →
      (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card ≤ 3 * S.card - 6 := by
  intro S hS3
  let f : Fin S.card ↪o Fin n := (S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hPS : Planar (G.comap f) := planar_comap f hP
  have hcard := heuler S.card (G.comap f) hPS hS3
  have hbij : (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card = (G.comap f).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      rw [Finset.mem_filter, mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨he, ?_⟩
        intro u hu
        rw [Sym2.map_mk, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact ((S.orderIsoOfFin rfl) a).2
        · exact ((S.orderIsoOfFin rfl) b).2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective f.injective h
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      rcases he with ⟨hadj, hmemS⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S := hmemS u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := hmemS v (Sym2.mem_mk_right u v)
        let iu : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨u, hu⟩
        let iv : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨v, hv⟩
        refine ⟨s(iu, iv), ?_, ?_⟩
        · rw [mem_edgeFinset]
          change G.Adj (f iu) (f iv)
          simpa [f, iu, iv] using hadj
        · simp [f, iu, iv]
  rw [hbij]
  exact hcard

/-- Euler's edge bound for planar drawings on at least three vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Planar G → 3 ≤ n → G.edgeFinset.card ≤ 3 * n - 6

/-- Purely combinatorial total 8-coloring for connected graphs with `4 ≤ Δ ≤ 5`,
minimum degree at least `3`, and hereditary planar edge density. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 4 ≤ G.maxDegree → G.maxDegree ≤ 5 → (∀ v, 3 ≤ G.degree v) →
    (∀ S : Finset (Fin n), 3 ≤ S.card →
      (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card ≤ 3 * S.card - 6) →
    ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color

/-- Purely combinatorial total 8-coloring for connected graphs with `Δ = 6`,
minimum degree at least `3`, and hereditary planar edge density. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.maxDegree = 6 → (∀ v, 3 ≤ G.degree v) →
    (∀ S : Finset (Fin n), 3 ≤ S.card →
      (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card ≤ 3 * S.card - 6) →
    ∃ color : Fin n ⊕ G.edgeSet → Fin 8, IsTotalColoring G color

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2507_12737.main := by
  intro h1 h2 h3 n G _ hP hΔ6
  suffices hstrong : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      Planar H → H.maxDegree ≤ 6 →
      ∃ color : Fin m ⊕ H.edgeSet → Fin 8, IsTotalColoring H color from
    hstrong n G hP (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ hPH hΔ
    by_cases hle3 : H.maxDegree ≤ 3
    · exact greedy_total_coloring_le_three H hle3
    · by_cases hlow : ∃ v : Fin m, H.degree v ≤ 2
      · rcases hlow with ⟨v, hdv⟩
        refine extend_from_delete_low_degree H hΔ v hdv ?_
        intro f _
        have hlt : (Finset.univ.erase v).card < m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
          omega
        exact ih _ hlt (H.comap f) (planar_comap f hPH) ((comap_maxDegree_le H f).trans hΔ)
      · push Not at hlow
        refine connected_components_total_coloring H ?_
        intro C S hS
        let f : Fin S.card ↪o Fin m := (S.orderIsoOfFin rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)
        let HC := H.comap f
        have hP_C : Planar HC := planar_comap f hPH
        have hΔ_C : HC.maxDegree ≤ 6 := (comap_maxDegree_le H f).trans hΔ
        have hconn_C : HC.Connected := comap_connected_of_component H C S hS
        have hdeg_C : ∀ i : Fin S.card, 3 ≤ HC.degree i := by
          intro i
          rw [comap_degree_eq_of_component H C S hS i]
          exact hlow (f i)
        have hher_C := hereditary_edge_bound_of_planar HC hP_C h1
        by_cases hC3 : HC.maxDegree ≤ 3
        · exact greedy_total_coloring_le_three HC hC3
        · by_cases hC5 : HC.maxDegree ≤ 5
          · exact h2 S.card HC hconn_C (by omega) hC5 hdeg_C hher_C
          · exact h3 S.card HC hconn_C (by omega) hdeg_C hher_C

end OMA.R_arxiv_2507_12737_R1
