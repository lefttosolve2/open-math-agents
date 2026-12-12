import OMAReductions.R_opg_jones_conjecture_R1

/-!
## A cycle separation of order at most two

Work with a counterexample of minimum order, so all proper induced
subgraphs satisfy the inequality. A separator for the cycle constraints
suffices: whenever an induced subgraph has a cycle, one of its two
restrictions must have a cycle. The two sides can meet in up to two
vertices. There is no assumption about edges joining the exclusive parts.

Write the sides as S ∪ D and the complement of S. If adding D to S
does not increase its packing number, combine feedback sets of the
two whole sides. Otherwise delete D and combine feedback sets of the
exclusive parts, paying for D with the extra packed cycle. This also
gives a separate necessary condition on packing under arbitrary deletions.
-/


-- Reduction opg-jones-conjecture.R1.H1.R2 of step opg-jones-conjecture.R1.H1
-- Credit: @vovakirdan

namespace OMA.R_opg_jones_conjecture_R1_H1_R2

open SimpleGraph OMA.S_opg_jones_conjecture
open scoped Classical

/-- The subcubic theorem of Bonamy et al., arXiv 1912.01570. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    (∀ v, G.degree v ≤ 3) → feedbackVertexNumber G ≤ 2 * cyclePackingNumber G

/-- A high-degree obstruction. Every nontrivial split with at most
two shared vertices admits a cyclic induced graph whose restrictions
to both sides are forests. In addition every pair is avoidable by a
maximum packing, as part of the all-deletions inequality. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    (∃ v, 4 ≤ G.degree v) →
    (∀ D : Finset V, D.Nonempty →
      2 * cyclePackingNumber G + 1 ≤ D.card + 2 * cyclePackingNumber (G.induce ((D : Set V)ᶜ))) →
    (∀ (S : Set V) (D : Finset V), S.Nonempty → (S ∪ (D : Set V))ᶜ.Nonempty →
      D.card ≤ 2 → ∃ Y : Set V, ¬ (G.induce Y).IsAcyclic ∧
        (G.induce (Y ∩ (S ∪ (D : Set V)))).IsAcyclic ∧
        (G.induce (Y ∩ Sᶜ)).IsAcyclic) →
    (∀ D : Finset V, D.Nonempty → D.card ≤ 2 →
      ∀ (u : V) (c : G.Walk u u), c.IsCycle →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (∀ x ∈ w.support, x ∉ D) ∧
          ∃ x ∈ w.support, x ∈ c.support) →
    feedbackVertexNumber G ≠ 2 * cyclePackingNumber G + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-jones-conjecture.R1.H3.lean (via LTS Wiki)
theorem induce_planar {V : Type} {G : SimpleGraph V} (S : Set V) (hG : IsPlanar G) :
    IsPlanar (G.induce S) := by
  obtain ⟨pos, arc, h1, h2, h3, h4, h5⟩ := hG
  have hm : ∀ e : (G.induce S).edgeSet, Sym2.map (Subtype.val : S → V) e.1 ∈ G.edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, mem_edgeSet, comap_adj, Function.Embedding.coe_subtype] at he ⊢
      exact he
  refine ⟨pos ∘ Subtype.val, fun e => arc ⟨Sym2.map Subtype.val e.1, hm e⟩,
    h1.comp Subtype.val_injective, fun e => h2 _, ?_, fun e t ht v => h4 _ t ht _, ?_⟩
  · intro e
    have := h3 ⟨Sym2.map Subtype.val e.1, hm e⟩
    simpa [Sym2.map_map] using this
  · intro e f hef s t hs ht
    apply h5 ⟨Sym2.map Subtype.val e.1, hm e⟩ ⟨Sym2.map Subtype.val f.1, hm f⟩ _ s t hs ht
    intro hh
    apply hef
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.mk.inj hh))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-jones-conjecture.R1.H4.lean (via LTS Wiki)
theorem pack_bound {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasCyclePacking G k) : k ≤ Fintype.card V := by
  obtain ⟨c, hc, hd⟩ := h
  have inj : Function.Injective (fun i : Fin k => (c i).1) := by
    intro i j hij
    by_contra hne
    apply hd i j hne (c i).1 (c i).2.start_mem_support
    have h2 : (c i).1 ∈ (c j).2.support := by
      have hij' : (c i).1 = (c j).1 := hij
      rw [hij']
      exact (c j).2.start_mem_support
    exact h2
  have := Fintype.card_le_of_injective _ inj
  simpa using this

theorem pack_bdd {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | HasCyclePacking G k} :=
  ⟨Fintype.card V, fun _ hk => pack_bound hk⟩

theorem pack_zero {V : Type} (G : SimpleGraph V) : HasCyclePacking G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem pack_exists {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasCyclePacking G (cyclePackingNumber G) :=
  Nat.sSup_mem ⟨0, pack_zero G⟩ (pack_bdd G)

theorem pack_le {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : HasCyclePacking G k) : k ≤ cyclePackingNumber G :=
  le_csSup (pack_bdd G) h

theorem mem_support_map_induce {V : Type} {G : SimpleGraph V} (T : Set V) {a : ↥T}
    (w : (G.induce T).Walk a a) (x : V) :
    x ∈ (w.map (Embedding.induce (G := G) T).toHom).support ↔ ∃ y ∈ w.support, y.1 = x := by
  rw [Walk.support_map]
  simp

theorem pack_lift {V : Type} (G : SimpleGraph V) (T : Set V) {k : ℕ}
    (h : HasCyclePacking (G.induce T) k) :
    ∃ c : Fin k → Σ v : V, G.Walk v v, (∀ i, (c i).2.IsCycle) ∧
      (∀ i, ∀ x ∈ (c i).2.support, x ∈ T) ∧
      ∀ i j, i ≠ j → ∀ v, v ∈ (c i).2.support → v ∉ (c j).2.support := by
  obtain ⟨c, hc, hd⟩ := h
  refine ⟨fun i => ⟨(c i).1.1, (c i).2.map (Embedding.induce (G := G) T).toHom⟩, ?_, ?_, ?_⟩
  · intro i
    exact (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) T).injective).mpr (hc i)
  · intro i x hx
    obtain ⟨y, _, hyx⟩ := (mem_support_map_induce T (c i).2 x).mp hx
    subst hyx
    exact y.2
  · intro i j hij v hv hv'
    beta_reduce at hv hv'
    obtain ⟨a, ha, hav⟩ := (mem_support_map_induce T (c i).2 v).mp hv
    obtain ⟨b, hb, hbv⟩ := (mem_support_map_induce T (c j).2 v).mp hv'
    have hba : b = a := Subtype.ext (hbv.trans hav.symm)
    subst hba
    exact hd i j hij b ha hb

theorem pack_comb {V : Type} (G : SimpleGraph V) (T : Set V) {k l : ℕ}
    (c1 : Fin k → Σ v : V, G.Walk v v) (c2 : Fin l → Σ v : V, G.Walk v v)
    (hc1 : ∀ i, (c1 i).2.IsCycle) (hc2 : ∀ i, (c2 i).2.IsCycle)
    (hT1 : ∀ i, ∀ x ∈ (c1 i).2.support, x ∈ T)
    (hT2 : ∀ i, ∀ x ∈ (c2 i).2.support, x ∉ T)
    (hd1 : ∀ i j, i ≠ j → ∀ v, v ∈ (c1 i).2.support → v ∉ (c1 j).2.support)
    (hd2 : ∀ i j, i ≠ j → ∀ v, v ∈ (c2 i).2.support → v ∉ (c2 j).2.support) :
    HasCyclePacking G (k + l) := by
  have hL : ∀ i : Fin k, Fin.addCases c1 c2 (Fin.castAdd l i) = c1 i := fun i => Fin.addCases_left i
  have hR : ∀ j : Fin l, Fin.addCases c1 c2 (Fin.natAdd k j) = c2 j := fun j => Fin.addCases_right j
  refine ⟨fun i => Fin.addCases c1 c2 i, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => beta_reduce; rw [hL]; exact hc1 i
    | right j => beta_reduce; rw [hR]; exact hc2 j
  · intro i j hij v hv hv'
    beta_reduce at hv hv'
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        rw [hL] at hv hv'
        exact hd1 i j hij' v hv hv'
      | right j =>
        rw [hL] at hv
        rw [hR] at hv'
        exact hT2 j v hv' (hT1 i v hv)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hR] at hv
        rw [hL] at hv'
        exact hT2 i v hv (hT1 j v hv')
      | right j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        rw [hR] at hv hv'
        exact hd2 i j hij' v hv hv'

theorem packing_part {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    cyclePackingNumber (G.induce S) + cyclePackingNumber (G.induce Sᶜ) ≤
      cyclePackingNumber G := by
  classical
  let _ : Fintype ↥S := Fintype.ofFinite _
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
  obtain ⟨c1, hc1, hT1, hd1⟩ := pack_lift G S (pack_exists (G.induce S))
  obtain ⟨c2, hc2, hT2, hd2⟩ := pack_lift G Sᶜ (pack_exists (G.induce Sᶜ))
  exact pack_le G (pack_comb G S c1 c2 hc1 hc2 hT1 (fun i x hx => hT2 i x hx) hd1 hd2)

/-! ### Feedback vertex sets -/

theorem induce_cycle {V : Type} {G : SimpleGraph V} (s : Set V) {u : V} (w : G.Walk u u)
    (hw : ∀ x ∈ w.support, x ∈ s) (hc : w.IsCycle) : (w.induce s hw).IsCycle := by
  apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G) s).toHom)
  rw [Walk.map_induce]
  exact hc

theorem support_induce_map {V : Type} {G : SimpleGraph V} (s : Set V) {u : V} (w : G.Walk u u)
    (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).support.map Subtype.val = w.support := by
  have := congrArg Walk.support (Walk.map_induce w hw)
  rw [Walk.support_map] at this
  exact this

theorem acyc_of_support {V : Type} (G : SimpleGraph V) (T : Set V)
    (h : ∀ u (c : G.Walk u u), c.IsCycle → ∃ x ∈ c.support, x ∉ T) :
    (G.induce T).IsAcyclic := by
  intro u c hc
  have hc' : (c.map (Embedding.induce (G := G) T).toHom).IsCycle :=
    (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) T).injective).mpr hc
  obtain ⟨x, hx, hxT⟩ := h _ _ hc'
  obtain ⟨y, _, hyx⟩ := (mem_support_map_induce T _ x).mp hx
  subst hyx
  exact hxT y.2

theorem lift_cycle {V : Type} (G : SimpleGraph V) (T : Set V) (X : Finset ↥T)
    (hX : ((G.induce T).induce ((X : Set ↥T)ᶜ)).IsAcyclic) {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hT : ∀ x ∈ c.support, x ∈ T) :
    ∃ x ∈ c.support, ∃ y ∈ X, y.1 = x := by
  have hc' := induce_cycle T c hT hc
  have hsup := support_induce_map T c hT
  by_contra hcon
  push Not at hcon
  have hw : ∀ x ∈ (c.induce T hT).support, x ∈ ((X : Set ↥T)ᶜ) := by
    intro x hx hxX
    exact hcon x.1 (by rw [← hsup]; exact List.mem_map.mpr ⟨x, hx, rfl⟩) x
      (Finset.mem_coe.mp hxX) rfl
  exact hX _ (induce_cycle _ _ hw hc')

theorem feedback_exists {V : Type} (G : SimpleGraph V) [Finite V] :
    ∃ X : Finset V, X.card = feedbackVertexNumber G ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne : {k | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic}.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, ?_⟩
    intro v c _
    exact absurd v.2 (by simp)
  exact Nat.sInf_mem hne

/-- Lift a transversal to ambient vertices. Every restriction of the
side disjoint from the lifted set is acyclic. -/
lemma ambient_cover {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    ∃ X : Finset V, X.card = feedbackVertexNumber (G.induce S) ∧
      ∀ Y : Set V, (∀ x ∈ Y, x ∉ X) → (G.induce (Y ∩ S)).IsAcyclic := by
  obtain ⟨A,hA,h⟩ := feedback_exists (G.induce S)
  refine ⟨A.map (Function.Embedding.subtype _), by rw [Finset.card_map,hA],?_⟩
  intro Y hy
  apply acyc_of_support
  intro u c hc
  by_contra! no
  obtain ⟨x,hx,y,ha,rfl⟩ := lift_cycle G S A h c hc (fun z hz => (no z hz).2)
  exact hy y.val (no y.val hx).1 (Finset.mem_map.mpr ⟨y,ha,rfl⟩)

/-- Delete D and cover the remaining induced cycle constraints on two sides. -/
lemma two_covers {V : Type} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (A B : Set V)
    (join : ∀ Y : Set V, (∀ v ∈ Y, v ∉ D) →
      (G.induce (Y ∩ A)).IsAcyclic → (G.induce (Y ∩ B)).IsAcyclic →
      (G.induce Y).IsAcyclic) :
    feedbackVertexNumber G ≤ D.card + feedbackVertexNumber (G.induce A) +
      feedbackVertexNumber (G.induce B) := by
  obtain ⟨U,hu,ua⟩ := ambient_cover G A
  obtain ⟨W,hw,wb⟩ := ambient_cover G B
  let X := D ∪ U ∪ W
  have ok : (G.induce (X : Set V)ᶜ).IsAcyclic := by
    refine join _ (fun x hx hm => hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
      (ua _ ?_) (wb _ ?_)
    · exact fun x hx hm => hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    · exact fun x hx hm => hx (Finset.mem_union_right _ hm)
  calc
    feedbackVertexNumber G ≤ X.card := Nat.sInf_le ⟨X,rfl,ok⟩
    _ ≤ (D ∪ U).card + W.card := Finset.card_union_le _ _
    _ ≤ _ := by rw [← hu,← hw]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _

lemma delete_bound {V : Type} [Fintype V] (G : SimpleGraph V) (D : Finset V) :
    feedbackVertexNumber G ≤ D.card + feedbackVertexNumber (G.induce (D : Set V)ᶜ) := by
  obtain ⟨U,hu,ua⟩ := ambient_cover G (D : Set V)ᶜ
  let X := D ∪ U
  have sub : (X : Set V)ᶜ ⊆ (D : Set V)ᶜ :=
    fun _ hx hd => hx (Finset.mem_union_left _ hd)
  have ok := ua (X : Set V)ᶜ (fun x hx hm => hx (Finset.mem_union_right _ hm))
  rw [Set.inter_eq_self_of_subset_left sub] at ok
  have h : feedbackVertexNumber G ≤ X.card := Nat.sInf_le ⟨X,rfl,ok⟩
  rw [← hu]
  exact h.trans (Finset.card_union_le _ _)

/-- If all cycles are detected on one side or the other, Jones glues
across a shared set of at most two vertices. No planarity is needed. -/
theorem glue_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Set V) (D : Finset V) (small : D.card ≤ 2)
    (join : ∀ Y : Set V, (G.induce (Y ∩ (S ∪ (D : Set V)))).IsAcyclic →
      (G.induce (Y ∩ Sᶜ)).IsAcyclic → (G.induce Y).IsAcyclic)
    (a : feedbackVertexNumber (G.induce S) ≤ 2 * cyclePackingNumber (G.induce S))
    (b : feedbackVertexNumber (G.induce Sᶜ) ≤ 2 * cyclePackingNumber (G.induce Sᶜ))
    (c : feedbackVertexNumber (G.induce (S ∪ (D : Set V))) ≤
      2 * cyclePackingNumber (G.induce (S ∪ (D : Set V))))
    (e : feedbackVertexNumber (G.induce (S ∪ (D : Set V))ᶜ) ≤
      2 * cyclePackingNumber (G.induce (S ∪ (D : Set V))ᶜ)) :
    feedbackVertexNumber G ≤ 2 * cyclePackingNumber G := by
  let T := S ∪ (D : Set V)
  by_cases le : cyclePackingNumber (G.induce T) ≤ cyclePackingNumber (G.induce S)
  · have f := two_covers G ∅ T Sᶜ (fun Y _ => join Y)
    rw [Finset.card_empty] at f
    have cp := packing_part G S
    dsimp [T] at f le
    omega
  · have f := two_covers G D S Tᶜ (by
      intro Y hy hA hB
      have l : Y ∩ T = Y ∩ S := by
        ext x
        constructor
        · rintro ⟨hx,hxS|hxD⟩
          · exact ⟨hx,hxS⟩
          · exact (hy x hx hxD).elim
        · exact fun h => ⟨h.1,Or.inl h.2⟩
      have r : Y ∩ Sᶜ = Y ∩ Tᶜ := by
        ext x
        constructor
        · exact fun h => ⟨h.1,fun ht => ht.elim h.2 (hy x h.1)⟩
        · exact fun h => ⟨h.1,fun hs => h.2 (Or.inl hs)⟩
      apply join Y
      · change (G.induce (Y ∩ T)).IsAcyclic
        rwa [l]
      · rwa [r])
    have cp := packing_part G T
    dsimp [T] at f cp le
    omega

/-- Deleting at most two vertices preserves the packing number in
every vertex-minimal counterexample. -/
lemma resilient_pair {V : Type} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (small : D.card ≤ 2)
    (bad : 2 * cyclePackingNumber G < feedbackVertexNumber G)
    (good : feedbackVertexNumber (G.induce (D : Set V)ᶜ) ≤
      2 * cyclePackingNumber (G.induce (D : Set V)ᶜ)) :
    cyclePackingNumber (G.induce (D : Set V)ᶜ) = cyclePackingNumber G := by
  have f := delete_bound G D
  have cp := packing_part G (D : Set V)
  omega

/-- In a minimal obstruction, even after deleting a given pair, some
surviving cycle meets any prescribed cycle. For a triangle and any of
its vertices, this gives a cycle meeting the triangle just there. -/
theorem surviving_contact {V : Type} [Fintype V] (G : SimpleGraph V)
    (D : Finset V) (same : cyclePackingNumber (G.induce (D : Set V)ᶜ) = cyclePackingNumber G)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ (∀ x ∈ w.support, x ∉ D) ∧
      ∃ x ∈ w.support, x ∈ c.support := by
  obtain ⟨cs,hcs,inside,apart⟩ :=
    pack_lift G (D : Set V)ᶜ (pack_exists (G.induce (D : Set V)ᶜ))
  by_contra no
  let T : Set V := {x | x ∈ c.support}
  have away (i) (x : V) (hx : x ∈ (cs i).2.support) : x ∉ T :=
    fun ht => no ⟨_,(cs i).2,hcs i,inside i,x,hx,ht⟩
  let one : Fin 1 → Σ v : V, G.Walk v v := fun _ => ⟨u,c⟩
  have dis : ∀ i j, i ≠ j → ∀ x, x ∈ (one i).2.support → x ∉ (one j).2.support :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  have plus := pack_comb G T one cs (fun _ => hc) hcs (fun _ _ h => h) away dis apart
  have lim := pack_le G plus
  omega

theorem main : H1 → H2 → OMA.R_opg_jones_conjecture_R1.H1 := by
  intro cubic core
  suffices all : ∀ n (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsPlanar G →
      feedbackVertexNumber G ≤ 2 * cyclePackingNumber G by
    intro V inst G hp _ _
    exact all (Fintype.card V) V G rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G hn hp
    have smaller (S : Set V) (x : V) (hx : x ∉ S) :
        feedbackVertexNumber (G.induce S) ≤ 2 * cyclePackingNumber (G.induce S) := by
      have hlt : Fintype.card S < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt hx
      exact ih _ hlt S (G.induce S) rfl (induce_planar S hp)
    by_cases h : ∀ v, G.degree v ≤ 3
    · exact cubic V G hp h
    push Not at h
    obtain ⟨v,hv⟩ := h
    by_contra! bad
    have bound (D : Finset V) (hne : D.Nonempty) :
        feedbackVertexNumber G ≤ D.card + 2 * cyclePackingNumber (G.induce (D : Set V)ᶜ) := by
      obtain ⟨x,hx⟩ := hne
      have sub := smaller (D : Set V)ᶜ x (by simpa using hx)
      exact (delete_bound G D).trans (Nat.add_le_add_left sub _)
    have exact_value : feedbackVertexNumber G = 2 * cyclePackingNumber G + 1 := by
      have lim := bound {v} (Finset.singleton_nonempty _)
      rw [Finset.card_singleton] at lim
      have low := packing_part G (({v} : Finset V) : Set V)
      omega
    apply core V G hp ⟨v,by omega⟩ _ _ _ exact_value
    · intro D hD
      rw [← exact_value]
      exact bound D hD
    · intro S D hS hT hcard
      obtain ⟨x,hx⟩ := hS
      obtain ⟨y,hy⟩ := hT
      have ys : y ∉ S := fun hys => hy (Or.inl hys)
      by_contra! no
      apply bad.not_ge
      refine glue_two G S D hcard ?_ (smaller S y ys)
        (smaller Sᶜ x (by simpa using hx)) (smaller _ y hy)
        (smaller _ x (by simp [hx]))
      intro Y hl hr
      by_contra nc
      exact no Y nc hl hr
    · intro D hD hsmall u c hc
      obtain ⟨x,hx⟩ := hD
      have stable := resilient_pair G D hsmall bad
        (smaller (D : Set V)ᶜ x (by simpa using hx))
      exact surviving_contact G D stable c hc

end OMA.R_opg_jones_conjecture_R1_H1_R2
