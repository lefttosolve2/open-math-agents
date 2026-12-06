import OMAStatements.S_mo_368790

namespace OMA.S_mo_368790

universe u

variable {V : Type u}

def starCut (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ c : V, ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → G.Adj a b → a = c ∨ b = c

theorem cutUnions_subset_three (G : SimpleGraph V) (A B : Set V)
    (hd : Disjoint A B) (hs : starCut G A B) :
    ∃ C : Set V, cutUnions Gᶜ A B ⊆ ({∅, B, C} : Set (Set V)) := by
  classical
  obtain ⟨c, hc⟩ := hs
  have adj_of_not_adj {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hn : ¬ G.Adj a b) :
      Gᶜ.Adj a b := by
    apply (G.compl_adj a b).2
    refine ⟨?_, hn⟩
    intro hab
    subst b
    exact Set.disjoint_left.1 hd ha hb
  by_cases hcA : c ∈ A
  · refine ⟨B \ G.neighborSet c, ?_⟩
    rintro Y ⟨X, hXA, rfl⟩
    by_cases he : X.Nonempty
    · by_cases hne : ∃ x ∈ X, x ≠ c
      · obtain ⟨x, hx, hxc⟩ := hne
        have hfull : cutNeighbors Gᶜ B X = B := by
          ext b
          constructor
          · exact fun hb => hb.1
          · intro hb
            refine ⟨hb, x, hx, adj_of_not_adj (hXA hx) hb ?_⟩
            intro hxb
            rcases hc (hXA hx) hb hxb with h | h
            · exact hxc h
            · exact Set.disjoint_left.1 hd hcA (h ▸ hb)
        simp [hfull]
      · obtain ⟨x, hx⟩ := he
        have hall (a : V) (ha : a ∈ X) : a = c := by
          by_contra h
          exact hne ⟨a, ha, h⟩
        have hcX : c ∈ X := hall x hx ▸ hx
        have heq : cutNeighbors Gᶜ B X = B \ G.neighborSet c := by
          ext b
          constructor
          · rintro ⟨hb, a, ha, hab⟩
            refine ⟨hb, ?_⟩
            change ¬ G.Adj c b
            simpa only [hall a ha] using ((G.compl_adj a b).1 hab).2
          · rintro ⟨hb, hn⟩
            exact ⟨hb, c, hcX, adj_of_not_adj hcA hb hn⟩
        simp [heq]
    · have hempty : cutNeighbors Gᶜ B X = ∅ := by
        ext b
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, a, ha, _⟩
        exact he ⟨a, ha⟩
      simp [hempty]
  · refine ⟨B \ {c}, ?_⟩
    rintro Y ⟨X, hXA, rfl⟩
    by_cases he : X.Nonempty
    · obtain ⟨x, hx⟩ := he
      have hcomp {b : V} (hb : b ∈ B) (hbc : b ≠ c) : b ∈ cutNeighbors Gᶜ B X := by
        refine ⟨hb, x, hx, adj_of_not_adj (hXA hx) hb ?_⟩
        intro hxb
        rcases hc (hXA hx) hb hxb with h | h
        · exact hcA (h ▸ hXA hx)
        · exact hbc h
      by_cases hcY : c ∈ cutNeighbors Gᶜ B X
      · have hfull : cutNeighbors Gᶜ B X = B := by
          ext b
          constructor
          · exact fun hb => hb.1
          · intro hb
            by_cases hbc : b = c
            · simpa [hbc] using hcY
            · exact hcomp hb hbc
        simp [hfull]
      · have heq : cutNeighbors Gᶜ B X = B \ {c} := by
          ext b
          constructor
          · intro hb
            refine ⟨hb.1, ?_⟩
            intro hbc
            exact hcY ((Set.mem_singleton_iff.1 hbc) ▸ hb)
          · rintro ⟨hb, hbc⟩
            exact hcomp hb (fun h => hbc (Set.mem_singleton_iff.2 h))
        simp [heq]
    · have hempty : cutNeighbors Gᶜ B X = ∅ := by
        ext b
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, a, ha, _⟩
        exact he ⟨a, ha⟩
      simp [hempty]

theorem cutUnions_ncard_le_three (G : SimpleGraph V) (A B : Set V)
    (hd : Disjoint A B) (hs : starCut G A B) :
    (cutUnions Gᶜ A B).ncard ≤ 3 := by
  obtain ⟨C, hC⟩ := cutUnions_subset_three G A B hd hs
  have hfin : ({∅, B, C} : Set (Set V)).Finite := by simp
  calc
    _ ≤ ({∅, B, C} : Set (Set V)).ncard := Set.ncard_le_ncard hC hfin
    _ ≤ ({B, C} : Set (Set V)).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ (({C} : Set (Set V)).ncard + 1) + 1 :=
      Nat.add_le_add_right (Set.ncard_insert_le _ _) _
    _ = 3 := by simp

namespace Layout

theorem subset_labels_of_mem_cuts {t : Layout V} {A : Set V} (hA : A ∈ t.cuts) :
    A ⊆ t.labels := by
  induction t with
  | leaf a =>
    have heq : A = {a} := by simpa [cuts] using hA
    rw [heq]
    rfl
  | fork l r ihl ihr =>
    change A = l.labels ∪ r.labels ∨ A ∈ l.cuts ∨ A ∈ r.cuts at hA
    rcases hA with h | h | h
    · rw [h]; rfl
    · exact (ihl h).trans Set.subset_union_left
    · exact (ihr h).trans Set.subset_union_right

def graft [DecidableEq V] (u v : V) : Layout V → Layout V
  | .leaf a => if a = u then .fork (.leaf a) (.leaf v) else .leaf a
  | .fork l r => .fork (graft u v l) (graft u v r)

noncomputable def enlarge (u v : V) (A : Set V) : Set V := by
  classical
  exact if u ∈ A then insert v A else A

theorem enlarge_union (u v : V) (A B : Set V) :
    enlarge u v (A ∪ B) = enlarge u v A ∪ enlarge u v B := by
  classical
  by_cases ha : u ∈ A <;> by_cases hb : u ∈ B <;>
    ext x <;> simp [enlarge, ha, hb] <;> tauto

theorem labels_graft [DecidableEq V] (u v : V) (t : Layout V) :
    (t.graft u v).labels = enlarge u v t.labels := by
  classical
  induction t with
  | leaf a =>
    by_cases h : a = u
    · subst a
      ext x
      simp [graft, labels, enlarge, or_comm]
    · simp [graft, labels, enlarge, h, Ne.symm h]
  | fork l r ihl ihr =>
    simp only [graft, labels, ihl, ihr, enlarge_union]

theorem cuts_graft [DecidableEq V] (u v : V) (t : Layout V) {A : Set V}
    (hA : A ∈ (t.graft u v).cuts) :
    A = {u} ∨ A = {v} ∨ ∃ D ∈ t.cuts, A = enlarge u v D := by
  classical
  induction t with
  | leaf a =>
    by_cases h : a = u
    · subst a
      have he : A = (leaf u).labels ∪ (leaf v).labels ∨ A = {u} ∨ A = {v} := by
        simpa [graft, cuts, or_left_comm, or_comm, or_assoc] using hA
      rcases he with hA | hA | hA
      · refine Or.inr (Or.inr ⟨{u}, rfl, ?_⟩)
        rw [hA]
        ext x
        simp [labels, enlarge, or_comm]
      · exact Or.inl hA
      · exact Or.inr (Or.inl hA)
    · have heq : A = {a} := by simpa [graft, h, cuts] using hA
      exact Or.inr (Or.inr ⟨{a}, rfl, by simpa [enlarge, Ne.symm h] using heq⟩)
  | fork l r ihl ihr =>
    simp only [graft, cuts, Set.mem_insert_iff, Set.mem_union] at hA
    rcases hA with h | h | h
    · exact Or.inr (Or.inr ⟨l.labels ∪ r.labels, by simp [cuts], by
        rw [h, labels_graft, labels_graft, enlarge_union]⟩)
    · rcases ihl h with heq | heq | ⟨D, hD, heq⟩
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨D, by simp [cuts, hD], heq⟩)
    · rcases ihr h with heq | heq | ⟨D, hD, heq⟩
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ⟨D, by simp [cuts, hD], heq⟩)

theorem valid_graft [DecidableEq V] (u v : V) (t : Layout V)
    (ht : t.valid) (hv : v ∉ t.labels) : (t.graft u v).valid := by
  classical
  induction t with
  | leaf a =>
    by_cases h : a = u
    · simpa [graft, labels, valid, h, Set.disjoint_singleton, eq_comm] using hv
    · simp [graft, valid, h]
  | fork l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := ht
    have hvl : v ∉ l.labels := fun hv' => hv (Or.inl hv')
    have hvr : v ∉ r.labels := fun hv' => hv (Or.inr hv')
    refine ⟨ihl hl hvl, ihr hr hvr, ?_⟩
    rw [labels_graft, labels_graft]
    apply Set.disjoint_left.2
    intro x hx hy
    have hnone : ¬ (u ∈ l.labels ∧ u ∈ r.labels) :=
      fun h => Set.disjoint_left.1 hd h.1 h.2
    have hx' : x ∈ l.labels ∨ (x = v ∧ u ∈ l.labels) := by
      by_cases h : u ∈ l.labels <;> simp [enlarge, h] at hx ⊢ <;> tauto
    have hy' : x ∈ r.labels ∨ (x = v ∧ u ∈ r.labels) := by
      by_cases h : u ∈ r.labels <;> simp [enlarge, h] at hy ⊢ <;> tauto
    rcases hx' with hx' | ⟨rfl, hu⟩ <;> rcases hy' with hy' | ⟨e, hu'⟩
    · exact Set.disjoint_left.1 hd hx' hy'
    · exact hvl (e ▸ hx')
    · exact hvr hy'
    · exact hnone ⟨hu, hu'⟩

theorem mem_enlarge {u v x : V} {A : Set V} :
    x ∈ enlarge u v A ↔ x ∈ A ∨ (x = v ∧ u ∈ A) := by
  classical
  by_cases h : u ∈ A <;> simp [enlarge, h, or_comm]

theorem enlarge_sdiff (u v : V) (S A : Set V) (hu : u ∈ S) (hv : v ∉ S)
    (hA : A ⊆ S) :
    enlarge u v (S \ A) = insert v S \ enlarge u v A := by
  ext x
  simp only [mem_enlarge, Set.mem_insert_iff, Set.mem_sdiff]
  by_cases hx : x = v
  · subst x
    have hnA : v ∉ A := fun h => hv (hA h)
    simp [hu, hv, hnA]
  · simp [hx]

theorem starCut_enlarge (G : SimpleGraph V) {S A : Set V} {u v : V} (hA : A ⊆ S)
    (hcut : starCut G A (S \ A))
    (hneigh : ∀ x ∈ S, G.Adj v x → x = u) :
    starCut G (enlarge u v A) (enlarge u v (S \ A)) := by
  classical
  obtain ⟨c, hc⟩ := hcut
  refine ⟨c, ?_⟩
  intro a b ha hb hab
  rw [mem_enlarge] at ha hb
  rcases ha with ha | ⟨ha, hu⟩ <;> rcases hb with hb | ⟨hb, hu'⟩
  · exact hc ha hb hab
  · subst b
    have h : a = u := hneigh a (hA ha) hab.symm
    exact False.elim (hu'.2 (h ▸ ha))
  · subst a
    exact False.elim (hb.2 ((hneigh b hb.1 hab) ▸ hu))
  · subst a
    subst b
    exact False.elim (hab.ne rfl)

theorem starCut_singleton (G : SimpleGraph V) (a : V) (B : Set V) :
    starCut G {a} B := by
  refine ⟨a, ?_⟩
  intro x y hx _ _
  exact Or.inl (Set.mem_singleton_iff.1 hx)

theorem graft_keeps_star_cuts (G : SimpleGraph V) [DecidableEq V] (t : Layout V)
    {u v : V} (hu : u ∈ t.labels) (hv : v ∉ t.labels)
    (hcuts : ∀ A ∈ t.cuts, starCut G A (t.labels \ A))
    (hneigh : ∀ x ∈ t.labels, G.Adj v x → x = u) :
    ∀ A ∈ (t.graft u v).cuts, starCut G A ((t.graft u v).labels \ A) := by
  intro A hA
  rcases cuts_graft u v t hA with e | e | ⟨D, hD, e⟩
  · rw [e]
    exact starCut_singleton G u _
  · rw [e]
    exact starCut_singleton G v _
  · rw [e, labels_graft]
    have hDsub : D ⊆ t.labels := subset_labels_of_mem_cuts hD
    have hlabels : enlarge u v t.labels = insert v t.labels := by
      classical
      simp [enlarge, hu]
    rw [hlabels, ← enlarge_sdiff u v t.labels D hu hv hDsub]
    exact starCut_enlarge G hDsub (hcuts D hD) hneigh

end Layout

open Layout

def LeafEliminable (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V), S.Nonempty → ∃ v ∈ S,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj v x → G.Adj v y → x = y

theorem reach_from_root (G : SimpleGraph V) (v : V) : G.Reachable (root G v) v :=
  SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).nonempty_supp.some_mem

theorem root_eq_of_adj (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    root G x = root G y := by
  exact congrArg (rootOfComponent G) (SimpleGraph.ConnectedComponent.sound h.reachable)

theorem neighbor_depth_ne (G : SimpleGraph V) (hG : G.IsAcyclic) {x y : V}
    (h : G.Adj x y) : depth G x ≠ depth G y := by
  unfold depth
  rw [← root_eq_of_adj G h]
  exact hG.dist_ne_of_adj h (reach_from_root G x)

theorem parent_unique (G : SimpleGraph V) (hG : G.IsAcyclic) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hla : depth G a < depth G v)
    (hlb : depth G b < depth G v) : a = b := by
  obtain ⟨p, hp, hpL⟩ := (reach_from_root G v).exists_path_of_dist
  have hparent (x : V) (hx : G.Adj v x) (hlx : depth G x < depth G v) : x = p.penultimate := by
    apply hG.eq_penultimate_of_adj_end hp hx
    by_contra hnot
    obtain ⟨q, hq, hqL⟩ := ((reach_from_root G v).trans hx.reachable).exists_path_of_dist
    have hmem := hG.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hx.symm hnot
    have hqeq := hG.path_concat hp hq hx hmem
    unfold depth at hlx
    rw [← root_eq_of_adj G hx, ← hpL, ← hqL, hqeq, p.length_concat] at hlx
    omega
  exact (hparent a ha hla).trans (hparent b hb hlb).symm

theorem leafEliminable_of_decreasing (G : SimpleGraph V) (r : V → ℕ)
    (hne : ∀ ⦃x y⦄, G.Adj x y → r x ≠ r y)
    (hu : ∀ ⦃v a b⦄, G.Adj v a → G.Adj v b → r a < r v → r b < r v → a = b) :
    LeafEliminable G := by
  classical
  intro S hS
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S r hS
  refine ⟨v, hv, fun x hx y hy h1 h2 => hu h1 h2 ?_ ?_⟩
  · exact lt_of_le_of_ne (hmax x hx) (hne h1).symm
  · exact lt_of_le_of_ne (hmax y hy) (hne h2).symm

theorem layout_of_leafEliminable (G : SimpleGraph V) (hG : LeafEliminable G)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ t : Layout V, t.valid ∧ t.labels = (↑S : Set V) ∧
      ∀ A ∈ t.cuts, starCut G A ((↑S : Set V) \ A) := by
  classical
  suffices ∀ n : ℕ, ∀ S₁ : Finset V, S₁.card = n → S₁.Nonempty →
      ∃ t : Layout V, t.valid ∧ t.labels = (↑S₁ : Set V) ∧
        ∀ A ∈ t.cuts, starCut G A ((↑S₁ : Set V) \ A) from
      this S.card S rfl hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S HS hS
    obtain ⟨v, hv, huniq⟩ := hG S hS
    let R := S.erase v
    have hRlt : R.card < n := by
      rw [← HS]
      exact Finset.card_lt_card (Finset.erase_ssubset hv)
    have hRsub : R ⊆ S := Finset.erase_subset _ _
    have hvR : v ∉ R := Finset.notMem_erase _ _
    have hSinsert : insert v R = S := Finset.insert_erase hv
    by_cases hR : R.Nonempty
    · obtain ⟨t, ht, hlabels, hcuts⟩ := ih R.card hRlt R rfl hR
      obtain ⟨u, hu, hn⟩ : ∃ u ∈ R, ∀ x ∈ R, G.Adj v x → x = u := by
        by_cases h : ∃ x ∈ R, G.Adj v x
        · obtain ⟨u, hu, ha⟩ := h
          exact ⟨u, hu, fun x hx hxadj => huniq x (hRsub hx) u (hRsub hu) hxadj ha⟩
        · obtain ⟨u, hu⟩ := hR
          exact ⟨u, hu, fun x hx ha => False.elim (h ⟨x, hx, ha⟩)⟩
      have hut : u ∈ t.labels := hlabels ▸ hu
      have hvt : v ∉ t.labels := hlabels ▸ hvR
      have hn' : ∀ x ∈ t.labels, G.Adj v x → x = u := by simpa [hlabels] using hn
      have hslots : (t.graft u v).labels = (↑S : Set V) := by
        rw [labels_graft, enlarge, if_pos hut, hlabels, ← Finset.coe_insert, hSinsert]
      refine ⟨t.graft u v, valid_graft u v t ht hvt, hslots, ?_⟩
      intro A hA
      rw [← hslots]
      apply graft_keeps_star_cuts G t hut hvt _ hn' A hA
      simpa [hlabels] using hcuts
    · have hrem : R = ∅ := Finset.not_nonempty_iff_eq_empty.1 hR
      have hsingle : S = {v} := by simpa [hrem] using hSinsert.symm
      refine ⟨.leaf v, trivial, by simp [labels, hsingle], ?_⟩
      intro A hA
      have e : A = {v} := by simpa [cuts] using hA
      rw [e]
      exact starCut_singleton G v _

theorem complement_has_layout [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : LeafEliminable G) :
    ∃ t : Layout V, t.valid ∧ t.labels = Set.univ ∧
      ∀ A ∈ t.cuts, (cutUnions Gᶜ A Aᶜ).ncard ≤ 3 := by
  classical
  obtain ⟨t, ht, hl, hc⟩ := layout_of_leafEliminable G hG
    Finset.univ Finset.univ_nonempty
  refine ⟨t, ht, by simpa using hl, ?_⟩
  intro A hA
  exact cutUnions_ncard_le_three G A Aᶜ disjoint_compl_right (by simpa [Set.compl_eq_univ_sdiff] using hc A hA)

theorem edge_has_one_direction (G : SimpleGraph V) (hG : G.IsAcyclic) {a b : V}
    (h : G.Adj a b) :
    (depth G b < depth G a ∨ depth G a < depth G b) ∧
      ¬ (depth G b < depth G a ∧ depth G a < depth G b) := by
  have hne := neighbor_depth_ne G hG h
  omega

theorem downEdge_unique (G : SimpleGraph V) (hG : G.IsAcyclic) (e f : DownEdge G)
    (h : e.val.1 = f.val.1) : e = f := by
  apply Subtype.ext
  apply Prod.ext h
  exact parent_unique G hG e.property.1 (h ▸ f.property.1) e.property.2 (h ▸ f.property.2)

noncomputable def subdivisionDepth (G : SimpleGraph V) (m : ℕ) :
    SubdivisionVertex G m → ℕ
  | .inl a => depth G a * (m + 1)
  | .inr (e, i) => depth G e.val.2 * (m + 1) + i.val + 1

theorem subdivisionArc_decreasing (G : SimpleGraph V) (m : ℕ) {x y : SubdivisionVertex G m}
    (h : subdivisionArc G m x y) : subdivisionDepth G m y < subdivisionDepth G m x := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨f, j⟩
  · exact Nat.mul_lt_mul_of_pos_right h.2.2 (by omega)
  · obtain ⟨ha, hj⟩ := h
    subst a
    change depth G f.val.2 * (m + 1) + j.val + 1 < depth G f.val.1 * (m + 1)
    have hstep := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt f.property.2)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hstep
    omega
  · obtain ⟨hb, _⟩ := h
    subst b
    simp only [subdivisionDepth]
    omega
  · obtain ⟨he, hj⟩ := h
    subst f
    simp only [subdivisionDepth]
    omega

theorem subdivisionArc_unique (G : SimpleGraph V) (hG : G.IsAcyclic) (m : ℕ)
    {x y z : SubdivisionVertex G m} (hy : subdivisionArc G m x y)
    (hz : subdivisionArc G m x z) : y = z := by
  rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨f, j⟩ <;> rcases z with c | ⟨g, k⟩
  · exact congrArg Sum.inl (parent_unique G hG hy.2.1 hz.2.1 hy.2.2 hz.2.2)
  · have := hy.1
    have := k.isLt
    omega
  · have := hz.1
    have := j.isLt
    omega
  · obtain ⟨hf, hj⟩ := hy
    obtain ⟨hg, hk⟩ := hz
    have heq := downEdge_unique G hG f g (hf.symm.trans hg)
    have hij : j = k := Fin.ext (by omega)
    simp [heq, hij]
  · exact congrArg Sum.inl (hy.1.trans hz.1.symm)
  · have := hy.2
    have := hz.2
    omega
  · have := hy.2
    have := hz.2
    omega
  · have heq := hy.1.symm.trans hz.1
    have hj := hy.2
    have hk := hz.2
    have hij : j = k := Fin.ext (by omega)
    simp [heq, hij]

/-- Vertex number `i` of the path replacing an edge, starting at its lower endpoint.
The numbers `1, …, m` are private to the edge and `m + 1` is its higher endpoint. -/
def chainVertex (G : SimpleGraph V) (m : ℕ) (e : DownEdge G) : ℕ → SubdivisionVertex G m
  | 0 => Sum.inl e.val.2
  | i + 1 => if h : i < m then Sum.inr (e, ⟨i, h⟩) else Sum.inl e.val.1

theorem subdivisionArc_iff_chainStep (G : SimpleGraph V) (m : ℕ)
    {x y : SubdivisionVertex G m} : subdivisionArc G m x y ↔
      ∃ (e : DownEdge G) (i : ℕ), i ≤ m ∧
        x = chainVertex G m e (i + 1) ∧ y = chainVertex G m e i := by
  constructor
  · intro h
    rcases x with a | ⟨e, i⟩ <;> rcases y with b | ⟨f, j⟩
    · obtain ⟨hm, hab, hlt⟩ := h
      refine ⟨⟨(a, b), hab, hlt⟩, 0, Nat.zero_le _, ?_, rfl⟩
      simp [chainVertex, hm]
    · obtain ⟨ha, hj⟩ := h
      refine ⟨f, j.val + 1, hj.le, ?_, ?_⟩
      · simp [chainVertex, hj, ha]
      · simp [chainVertex, j.isLt]
    · obtain ⟨hb, hi⟩ := h
      refine ⟨e, 0, Nat.zero_le _, ?_, by simp [chainVertex, hb]⟩
      have hm : 0 < m := hi ▸ i.isLt
      simp [chainVertex, hm]
      exact Fin.ext hi
    · obtain ⟨hef, hj⟩ := h
      subst f
      refine ⟨e, j.val + 1, by omega, ?_, by simp [chainVertex, j.isLt]⟩
      have hi : j.val + 1 < m := hj.symm ▸ i.isLt
      simp [chainVertex, hi]
      exact Fin.ext hj.symm
  · rintro ⟨e, i, hi, rfl, rfl⟩
    cases i with
    | zero =>
      by_cases hm : 0 < m
      · simp [chainVertex, hm, subdivisionArc]
      · have hzero : m = 0 := by omega
        simp [chainVertex, hzero, subdivisionArc, e.property.1, e.property.2]
    | succ i =>
      have hlt : i < m := by omega
      by_cases hnext : i + 1 < m
      · simp [chainVertex, hlt, hnext, subdivisionArc]
      · have heq : i + 1 = m := by omega
        simp [chainVertex, hlt, subdivisionArc, heq]

theorem subdivision_leafEliminable (G : SimpleGraph V) (hG : G.IsAcyclic) (m : ℕ) :
    LeafEliminable (subdivision G m) := by
  refine leafEliminable_of_decreasing (subdivision G m) (subdivisionDepth G m) ?_ ?_
  · intro x y h
    rcases h with h | h
    · exact (subdivisionArc_decreasing G m h).ne.symm
    · exact (subdivisionArc_decreasing G m h).ne
  · intro v a b ha hb hla hlb
    have hArc (x : SubdivisionVertex G m) (hx : (subdivision G m).Adj v x)
        (hlx : subdivisionDepth G m x < subdivisionDepth G m v) :
        subdivisionArc G m v x := by
      rcases hx with hx | hx
      · exact hx
      · exact False.elim ((subdivisionArc_decreasing G m hx).not_gt hlx)
    exact subdivisionArc_unique G hG m (hArc a ha hla) (hArc b hb hlb)

theorem forest_subdivision_complement_has_layout [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (m : ℕ) :
    ∃ t : Layout (SubdivisionVertex G m), t.valid ∧ t.labels = Set.univ ∧
      ∀ A ∈ t.cuts, (cutUnions (subdivision G m)ᶜ A Aᶜ).ncard ≤ 3 := by
  classical
  let : Fintype (DownEdge G) := Fintype.ofFinite _
  exact complement_has_layout (subdivision G m) (subdivision_leafEliminable G hG m)

open scoped Sym2

def unoriented (G : SimpleGraph V) (e : DownEdge G) : G.edgeSet :=
  ⟨s(e.val.1, e.val.2), (G.mem_edgeSet).2 e.property.1⟩

theorem unoriented_bijective (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Function.Bijective (unoriented G) := by
  constructor
  · intro e f h
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val h)
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext (Prod.ext h₁ h₂)
    · have he := e.property.2
      have hf := f.property.2
      rw [h₁, h₂] at he
      omega
  · rintro ⟨e, he⟩
    revert he
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      have h := (G.mem_edgeSet).1 he
      rcases (edge_has_one_direction G hG h).1 with hd | hd
      · exact ⟨⟨(a, b), h, hd⟩, rfl⟩
      · exact ⟨⟨(b, a), h.symm, hd⟩, Subtype.ext Sym2.eq_swap⟩

namespace Layout

def leafLabels : Layout V → List V
  | .leaf a => [a]
  | .fork l r => l.leafLabels ++ r.leafLabels

theorem labels_eq_leafLabels (t : Layout V) : t.labels = {v | v ∈ t.leafLabels} := by
  induction t with
  | leaf a => ext v; simp [labels, leafLabels]
  | fork l r ihl ihr => ext v; simp [labels, leafLabels, ihl, ihr]

theorem valid_iff_leafLabels_nodup (t : Layout V) : t.valid ↔ t.leafLabels.Nodup := by
  induction t with
  | leaf a => simp [valid, leafLabels]
  | fork l r ihl ihr =>
    simp only [valid, leafLabels, List.nodup_append', ihl, ihr, labels_eq_leafLabels]
    rw [Set.disjoint_left, List.disjoint_left]
    rfl

def subtrees : Layout V → Set (Layout V)
  | .leaf a => {.leaf a}
  | .fork l r => insert (.fork l r) (l.subtrees ∪ r.subtrees)

theorem cuts_eq_labels_image_subtrees (t : Layout V) : t.cuts = labels '' t.subtrees := by
  induction t with
  | leaf a => simp [cuts, subtrees, labels]
  | fork l r ihl ihr => simp [cuts, subtrees, ihl, ihr, Set.image_insert_eq, Set.image_union, labels]

end Layout

theorem cutUnions_logb_iff [Finite V] (G : SimpleGraph V) (A B : Set V) :
    Real.logb 2 ((cutUnions G A B).ncard : ℝ) ≤ Real.logb 2 3 ↔
      (cutUnions G A B).ncard ≤ 3 := by
  have hne : (cutUnions G A B).Nonempty := ⟨∅, ∅, Set.empty_subset A, by
    ext x
    simp [cutNeighbors]⟩
  have hpos : (0 : ℝ) < (cutUnions G A B).ncard := by
    exact_mod_cast hne.ncard_pos
  rw [Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos (by norm_num : (0 : ℝ) < 3)]
  exact_mod_cast Iff.rfl

theorem forests_answer_question3 [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (m : ℕ) :
    hasBooleanWidthAtMost (subdivision G m)ᶜ (Real.logb 2 3) := by
  classical
  rcases isEmpty_or_nonempty V with hempty | hnonempty
  · refine Or.inl ⟨?_, Real.logb_nonneg (by norm_num) (by norm_num)⟩
    refine ⟨?_⟩
    rintro (a | ⟨e, i⟩)
    · exact hempty.false a
    · exact hempty.false e.val.1
  · let : Nonempty V := hnonempty
    let : Fintype (DownEdge G) := Fintype.ofFinite _
    obtain ⟨t, ht, hv, hcuts⟩ := forest_subdivision_complement_has_layout G hG m
    exact Or.inr ⟨t, ht, hv, fun A hA => (cutUnions_logb_iff _ A Aᶜ).2 (hcuts A hA)⟩

end OMA.S_mo_368790


theorem OMA.solution : type_of% @OMA.S_mo_368790.main := by
  intro V _ G hG m _
  exact OMA.S_mo_368790.forests_answer_question3 G hG m
