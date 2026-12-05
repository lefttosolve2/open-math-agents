import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

/-! From the connected even-order case to all snarks. Split a bridgeless cubic graph into its
connected components and relabel each component by `Fin (2 * m)` (it has even order by the
handshake lemma). Each component is again cubic, connected and bridgeless (walks never leave a
component). A component that is 3-edge-colourable gets a cover from its three colour classes,
each taken twice; a component on at most four vertices is always 3-edge-colourable (explicit
xor colouring); every other component has `m ≥ 3` and gets a cover from the hypothesis. The six
global matchings are the unions of the component matchings. -/

open SimpleGraph BergeFulkersonConjecture

namespace BFConnSnark

/- ### Class 1 graphs: colour classes taken twice -/

section Class1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges of colour `j`. -/
def cls (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j
  adj_sub := fun ⟨h, _⟩ => h
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by rw [← hc]; congr 1; exact Subtype.ext Sym2.eq_swap⟩⟩

lemma cls_adj {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {u v : V} :
    (cls c j).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j := Iff.rfl

lemma mem_cls {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ (cls c j).edgeSet ↔ c ⟨e, he⟩ = j := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet, cls_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

lemma cls_perfect (hc : IsCubic G) (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) :
    (cls c j).IsPerfectMatching := by
  refine ⟨fun v _ => ?_, fun v => Set.mem_univ v⟩
  let col : V → Fin 3 := fun w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else 0
  have inj : Set.InjOn col (G.neighborFinset v : Set V) := by
    intro w hw w' hw' heq
    by_contra hne
    simp only [Finset.mem_coe, mem_neighborFinset] at hw hw'
    simp only [col, dif_pos hw, dif_pos hw'] at heq
    refine c.valid ?_ heq
    rw [lineGraph_adj_iff_exists]
    refine ⟨fun h => hne ?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have := congrArg Subtype.val h
    simp only [Sym2.eq_iff] at this
    rcases this with ⟨-, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have himg : (G.neighborFinset v).image col = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn inj, card_neighborFinset_eq_degree, hc v]
    rfl
  obtain ⟨w, hw, hwj⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ j)
  have hw' : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
  refine ⟨w, cls_adj.mpr ⟨hw', by simpa [col, hw'] using hwj⟩, fun w' hw'' => ?_⟩
  obtain ⟨h', hc'⟩ := cls_adj.mp hw''
  exact inj ((mem_neighborFinset _ _ _).mpr h') hw (by simp [col, h', hc', ← hwj, hw'])

lemma class1_cover (hc : IsCubic G) (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  obtain ⟨c⟩ := hcol
  refine ⟨fun i => cls c ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩, fun i => cls_perfect hc c _,
    fun e he => ?_⟩
  simp only [mem_cls he]
  generalize c ⟨e, he⟩ = j
  fin_cases j <;> decide

end Class1

/- ### Graphs on at most four vertices are 3-edge-colourable -/

lemma xor_table (m : ℕ) (hm : m ≤ 2) : ∀ a b c d : Fin (2 * m), a ≠ b → c ≠ d →
    s(a, b) ≠ s(c, d) → (a = c ∨ a = d ∨ b = c ∨ b = d) →
    (a.val ^^^ b.val) % 3 ≠ (c.val ^^^ d.val) % 3 := by
  interval_cases m <;> decide

lemma small_colorable (m : ℕ) (hm : m ≤ 2) (H : SimpleGraph (Fin (2 * m))) :
    H.lineGraph.Colorable 3 := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨fun a b =>
    (⟨(a.val ^^^ b.val) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3),
      fun a b => by dsimp only; rw [Nat.xor_comm]⟩ e.val) ?_⟩
  rintro ⟨e, he⟩ ⟨e', he'⟩ h
  rw [lineGraph_adj_iff_exists] at h
  obtain ⟨hne, v, hv, hv'⟩ := h
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
  have hab : a ≠ b := H.ne_of_adj he
  have hcd : c ≠ d := H.ne_of_adj he'
  have hne' : s(a, b) ≠ s(c, d) := fun h => hne (Subtype.ext h)
  have hsh : a = c ∨ a = d ∨ b = c ∨ b = d := by
    simp only [Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp
  intro hcol
  apply xor_table m hm a b c d hab hcd hne' hsh
  simpa using congrArg Fin.val hcol

/- ### Restriction to a set of vertices closed under adjacency -/

section Restrict

variable {V : Type} {W : Type}

lemma lift_reach {K : SimpleGraph V} {f : W → V} (hinj : Function.Injective f)
    (hf : ∀ w v, K.Adj (f w) v → v ∈ Set.range f) {x y : V} (p : K.Walk x y) :
    ∀ a b, f a = x → f b = y → (K.comap f).Reachable a b := by
  induction p with
  | nil =>
    intro a b ha hb
    rw [hinj (ha.trans hb.symm)]
  | cons h p ih =>
    intro a b ha hb
    subst ha
    obtain ⟨c, rfl⟩ := hf a _ h
    exact (Adj.reachable (by simpa using h)).trans (ih c b rfl hb)

lemma degree_comap [Fintype V] [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : W → V} (hinj : Function.Injective f) (hf : ∀ w v, G.Adj (f w) v → v ∈ Set.range f)
    [DecidableRel (G.comap f).Adj] (a : W) : (G.comap f).degree a = G.degree (f a) := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have : G.neighborFinset (f a) = ((G.comap f).neighborFinset a).map ⟨f, hinj⟩ := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_map, comap_adj, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      obtain ⟨b, rfl⟩ := hf a v h
      exact ⟨b, h, rfl⟩
    · rintro ⟨b, h, rfl⟩
      exact h
  rw [this, Finset.card_map]

lemma bridgeless_comap {G : SimpleGraph V} {f : W → V} (hinj : Function.Injective f)
    (hf : ∀ w v, G.Adj (f w) v → v ∈ Set.range f) (hG : G.IsBridgeless) :
    (G.comap f).IsBridgeless := by
  intro e he hbr
  induction e using Sym2.ind with
  | h a b =>
  apply hG s(f a, f b) (by simpa using he)
  rw [isBridge_iff] at hbr ⊢
  intro hr
  apply hbr
  obtain ⟨p⟩ := hr
  refine (lift_reach hinj (fun w v h => hf w v (deleteEdges_le _ h)) p a b rfl rfl).mono ?_
  intro x y h
  simp only [comap_adj, deleteEdges_adj, Set.mem_singleton_iff] at h ⊢
  refine ⟨h.1, fun hxy => h.2 ?_⟩
  rw [Sym2.eq_iff] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

end Restrict

/- ### Gluing the component matchings -/

section Glue

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {m : G.ConnectedComponent → ℕ} (f : ∀ c, Fin (2 * m c) → V)

/-- Union of one subgraph per component. -/
def glue (N : ∀ c, (G.comap (f c)).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ c a b, (N c).Adj a b ∧ f c a = u ∧ f c b = v
  adj_sub := by
    rintro _ _ ⟨c, a, b, h, rfl, rfl⟩
    simpa using (N c).adj_sub h
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun _ _ ⟨c, a, b, h, h1, h2⟩ => ⟨c, b, a, h.symm, h2, h1⟩⟩

variable {f}

lemma glue_adj (hinj : ∀ c, Function.Injective (f c))
    (hrange : ∀ c v, v ∈ Set.range (f c) ↔ G.connectedComponentMk v = c)
    (N : ∀ c, (G.comap (f c)).Subgraph) (c : G.ConnectedComponent) (a : Fin (2 * m c)) (w : V) :
    (glue f N).Adj (f c a) w ↔ ∃ b, (N c).Adj a b ∧ f c b = w := by
  constructor
  · rintro ⟨c', a', b, h, h1, h2⟩
    have e1 := (hrange c (f c a)).1 ⟨a, rfl⟩
    have e2 := (hrange c' (f c a)).1 ⟨a', h1⟩
    have hcc : c' = c := e2.symm.trans e1
    subst hcc
    obtain rfl := hinj c' h1
    exact ⟨b, h, h2⟩
  · rintro ⟨b, h, rfl⟩
    exact ⟨c, a, b, h, rfl, rfl⟩

end Glue

/- ### One component -/

lemma component_cover
    (hyp : ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
        ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : IsCubic G) (hb : G.IsBridgeless) (c : G.ConnectedComponent) :
    ∃ (m : ℕ) (f : Fin (2 * m) → V), Function.Injective f ∧
      (∀ v, v ∈ Set.range f ↔ G.connectedComponentMk v = c) ∧
      ∃ N : Fin 6 → (G.comap f).Subgraph, IsPerfectMatchingCover (G.comap f) 6 2 N := by
  classical
  let S := {v // G.connectedComponentMk v = c}
  have closedS : ∀ (w : S) v, G.Adj (w : V) v → v ∈ Set.range (Subtype.val : S → V) := by
    intro w v h
    refine ⟨⟨v, ?_⟩, rfl⟩
    rw [← w.2]
    exact ConnectedComponent.sound (Adj.reachable h).symm
  have hcard : ∃ m, Fintype.card S = 2 * m := by
    have h := (G.comap (Subtype.val : S → V)).sum_degrees_eq_twice_card_edges
    have h3 : ∀ x : S, (G.comap (Subtype.val : S → V)).degree x = 3 := fun x =>
      (degree_comap Subtype.val_injective closedS x).trans (hc _)
    rw [Finset.sum_congr rfl (fun x _ => h3 x)] at h
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact ⟨Fintype.card S / 2, by omega⟩
  obtain ⟨m, hm⟩ := hcard
  let e : Fin (2 * m) ≃ S := (Fintype.equivFinOfCardEq hm).symm
  let f : Fin (2 * m) → V := fun i => (e i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hrange : ∀ v, v ∈ Set.range f ↔ G.connectedComponentMk v = c := by
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro h
      exact ⟨e.symm ⟨v, h⟩, by simp [f]⟩
  have hclosed : ∀ w v, G.Adj (f w) v → v ∈ Set.range f := by
    intro w v h
    rw [hrange]
    rw [← (hrange (f w)).1 ⟨w, rfl⟩]
    exact ConnectedComponent.sound (Adj.reachable h).symm
  have hcub : IsCubic (G.comap f) := fun a => by
    rw [degree_comap hinj hclosed]
    exact hc _
  refine ⟨m, f, hinj, hrange, ?_⟩
  by_cases hcol : (G.comap f).lineGraph.Colorable 3
  · exact class1_cover hcub hcol
  · have hm3 : 3 ≤ m := by
      by_contra hlt
      exact hcol (small_colorable m (by omega) _)
    have hne : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    have hconn : (G.comap f).Connected := by
      rw [connected_iff]
      refine ⟨fun a b => ?_, hne⟩
      have hr : G.Reachable (f a) (f b) := ConnectedComponent.exact
        (((hrange (f a)).1 ⟨a, rfl⟩).trans ((hrange (f b)).1 ⟨b, rfl⟩).symm)
      obtain ⟨p⟩ := hr
      exact lift_reach hinj hclosed p a b rfl rfl
    exact hyp m (G.comap f) hm3 hconn hcub (bridgeless_comap hinj hclosed hb) hcol

end BFConnSnark

open BFConnSnark in
theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H1 := by
  intro hyp V _ _ G _ hc hb _
  classical
  choose m f hinj hrange N hN using fun c => component_cover hyp hc hb c
  have hloc : ∀ v, ∃ c a, f c a = v :=
    fun v => ⟨_, ((hrange (G.connectedComponentMk v) v).2 rfl)⟩
  refine ⟨fun i => glue f (fun c => N c i), fun i => ?_, fun e he => ?_⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨c, a, rfl⟩ := hloc v
    obtain ⟨b, hb1, hb2⟩ := Subgraph.isPerfectMatching_iff.1 ((hN c).1 i) a
    refine ⟨f c b, (glue_adj hinj hrange _ c a _).2 ⟨b, hb1, rfl⟩, fun w hw => ?_⟩
    obtain ⟨b', h', rfl⟩ := (glue_adj hinj hrange _ c a _).1 hw
    rw [hb2 b' h']
  · induction e using Sym2.ind with
    | h u v =>
    obtain ⟨c, a, rfl⟩ := hloc u
    have hadj : G.Adj (f c a) v := he
    have hv : G.connectedComponentMk v = c := by
      rw [← (hrange c (f c a)).1 ⟨a, rfl⟩]
      exact ConnectedComponent.sound (Adj.reachable hadj).symm
    obtain ⟨b, rfl⟩ := (hrange c v).2 hv
    have hab : s(a, b) ∈ (G.comap (f c)).edgeSet := by simpa using hadj
    rw [← (hN c).2 _ hab]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet,
      glue_adj hinj hrange _ c a, (hinj c).eq_iff, exists_eq_right]
