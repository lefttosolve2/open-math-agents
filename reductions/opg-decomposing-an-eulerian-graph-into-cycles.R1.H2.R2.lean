import OMAReductions.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

-- Reduction opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.R2 of step opg-decomposing-an-eulerian-graph-into-cycles.R1.H2.
-- Credit: @para1lel

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R2

open SimpleGraph Finset OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8da55e77b463f6602737a02d71109af8f26d9a20/reductions/Erdos583.erdos_583.R2.lean
/-- If `G` is connected and `U ⊆ {y}ᶜ` is closed under adjacency away from `y`, then
`G.induce (insert y U)` is connected. -/
private lemma connected_induce_insert_of_closed {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (y : V) (U : Set V) (hyU : y ∉ U)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ≠ y → v ∈ U) :
    (G.induce (insert y U)).Connected := by
  have hy_mem : y ∈ insert y U := Set.mem_insert y U
  have hreach_y : ∀ u (hu : u ∈ U),
      (G.induce (insert y U)).Reachable ⟨u, Set.mem_insert_of_mem y hu⟩ ⟨y, hy_mem⟩ := by
    intro u hu
    obtain ⟨w⟩ := hG u y
    have hwalk : ∀ {a b : V} (p : G.Walk a b), b = y → ∀ (ha : a ∈ U),
        (G.induce (insert y U)).Reachable ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ := by
      intro a b p
      induction p with
      | nil => intro hby ha; exact absurd (hby ▸ ha) hyU
      | @cons a c b h rest ih =>
        intro hby ha
        by_cases hcy : c = y
        · have hay : G.Adj a y := hcy ▸ h
          exact Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ from hay)
        · have hcU : c ∈ U := hclosed a ha c h hcy
          exact (Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨c, Set.mem_insert_of_mem y hcU⟩ from h)).trans
            (ih hby hcU)
    exact hwalk w rfl hu
  have : Nonempty (insert y U : Set V) := ⟨⟨y, hy_mem⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto_y : ∀ x : (insert y U : Set V), (G.induce (insert y U)).Reachable x ⟨y, hy_mem⟩ := by
    rintro ⟨x, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxU
    · exact Reachable.refl _
    · exact hreach_y x hxU
  exact (hto_y a).trans (hto_y b).symm

/-- Splitting a connected graph on `≥ 3` vertices at a cut-vertex `y`. -/
private lemma exists_cutVertex_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (y : V) (hcut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ (S₁ S₂ : Set V),
      y ∈ S₁ ∧ y ∈ S₂ ∧
      (∀ v, v ∈ S₁ → v ∈ S₂ → v = y) ∧
      (∀ v, v ∈ S₁ ∨ v ∈ S₂) ∧
      (∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂)) ∧
      (G.induce S₁).Connected ∧
      (G.induce S₂).Connected ∧
      (∀ [Fintype S₁], Fintype.card S₁ < Fintype.card V) ∧
      (∀ [Fintype S₂], Fintype.card S₂ < Fintype.card V) := by
  classical
  have hne_compl : ({y}ᶜ : Set V).Nonempty := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card this y
    exact ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hne_compl
  have hu₀_ne : u₀ ≠ y := hu₀
  let C : Set V := {v : V | ∃ hv : v ≠ y, (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩}
  have hu₀C : u₀ ∈ C := ⟨hu₀_ne, Reachable.refl _⟩
  have hnot_all : ∃ w : V, w ≠ y ∧ w ∉ C := by
    by_contra hall
    push Not at hall
    apply hcut
    have : Nonempty ({y}ᶜ : Set V) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ a := by
      rcases hall a.1 a.2 with ⟨_, h⟩; exact h
    have hb : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ b := by
      rcases hall b.1 b.2 with ⟨_, h⟩; exact h
    exact ha.symm.trans hb
  obtain ⟨w₀, hw₀_ne, hw₀_notC⟩ := hnot_all
  let U₂ : Set V := {v : V | v ≠ y ∧ v ∉ C}
  let S₁ : Set V := insert y C
  let S₂ : Set V := insert y U₂
  have hyC : y ∉ C := fun ⟨h, _⟩ => h rfl
  have hyU₂ : y ∉ U₂ := fun ⟨h, _⟩ => h rfl
  have hC_closed : ∀ u ∈ C, ∀ v, G.Adj u v → v ≠ y → v ∈ C := by
    rintro u ⟨hu, hru⟩ v huv hvy
    exact ⟨hvy, hru.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hvy⟩ from huv))⟩
  have hU₂_closed : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ≠ y → v ∈ U₂ := by
    rintro u ⟨hu, huC⟩ v huv hvy
    refine ⟨hvy, fun hvC => huC ?_⟩
    rcases hvC with ⟨_, hrv⟩
    exact ⟨hu, hrv.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨v, hvy⟩ ⟨u, hu⟩ from huv.symm))⟩
  refine ⟨S₁, S₂, Set.mem_insert y C, Set.mem_insert y U₂, ?_, ?_, ?_,
    connected_induce_insert_of_closed hG y C hyC hC_closed,
    connected_induce_insert_of_closed hG y U₂ hyU₂ hU₂_closed, ?_, ?_⟩
  · intro v hv₁ hv₂
    rcases Set.mem_insert_iff.mp hv₁ with rfl | hvC
    · rfl
    · rcases Set.mem_insert_iff.mp hv₂ with rfl | ⟨_, hvnotC⟩
      · rfl
      · exact absurd hvC hvnotC
  · intro v
    by_cases hvy : v = y
    · exact Or.inl (hvy ▸ Set.mem_insert y C)
    · by_cases hvC : v ∈ C
      · exact Or.inl (Set.mem_insert_of_mem y hvC)
      · exact Or.inr (Set.mem_insert_of_mem y ⟨hvy, hvC⟩)
  · intro u v huv
    by_cases huy : u = y
    · rw [huy]
      by_cases hvC : v ∈ C
      · exact Or.inl ⟨Set.mem_insert y C, Set.mem_insert_of_mem y hvC⟩
      · exact Or.inr ⟨Set.mem_insert y U₂, Set.mem_insert_of_mem y ⟨(huy ▸ huv).ne.symm, hvC⟩⟩
    · by_cases hvy : v = y
      · rw [hvy]
        by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert y C⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩, Set.mem_insert y U₂⟩
      · by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert_of_mem y (hC_closed u huC v huv hvy)⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩,
            Set.mem_insert_of_mem y (hU₂_closed u ⟨huy, huC⟩ v huv hvy)⟩
  · intro _
    have hnot : w₀ ∉ S₁ := by
      rintro (rfl | h)
      · exact hw₀_ne rfl
      · exact hw₀_notC h
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)
  · intro _
    have hnot : u₀ ∉ S₂ := by
      rintro (rfl | ⟨_, h⟩)
      · exact hu₀_ne rfl
      · exact h hu₀C
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)

private lemma card_cut_sides {V : Type} [Fintype V] (y : V) (S₁ S₂ : Set V)
    [Fintype S₁] [Fintype S₂] (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = y) (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂) :
    Fintype.card S₁ + Fintype.card S₂ = Fintype.card V + 1 := by
  classical
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₁)) (by simp)]
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₂)) (by simp)]
    rw [h1, h2, ← Finset.card_union_add_card_inter]
    have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ := by
      ext v; simp [hcover v]
    have hi : Finset.univ.filter (· ∈ S₁) ∩ Finset.univ.filter (· ∈ S₂) = {y} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hv1, hv2⟩ => hinter v hv1 hv2, fun h => h ▸ ⟨hy₁, hy₂⟩⟩
    rw [hu, hi, Finset.card_univ, Finset.card_singleton]

private lemma even_induce_cut_side {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Set V) [DecidablePred (· ∈ S)] (y : S)
    (heven : ∀ v, Even (G.degree v)) (hinter : ∀ v, v ∈ S → v ∈ T → v = y)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T)) :
    ∀ v, Even ((G.induce S).degree v) := by
  classical
  let J := G.induce S
  have haway (v : S) (hv : v ≠ y) : Even (J.degree v) := by
    have hsub : G.neighborSet (v : V) ⊆ S := by
      intro w hw
      exact (hedges _ _ hw).elim And.right fun h => False.elim (hv (Subtype.ext (hinter _ v.2 h.1)))
    rw [show J.degree v = G.degree v from G.degree_induce_of_neighborSet_subset hsub]
    exact heven _
  intro v
  by_cases hv : v = y
  · subst v
    by_contra hy
    have hsing : (Finset.univ.filter fun v => Odd (J.degree v)) = {y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by_contra fun hv => (Nat.not_odd_iff_even.mpr (haway v hv)) h,
        fun h => h ▸ Nat.not_even_iff_odd.mp hy⟩
    have h := J.even_card_odd_degree_vertices
    rw [hsing, Finset.card_singleton] at h
    exact (by decide : ¬ Even (1 : ℕ)) h
  · exact haway v hv

private lemma lift_cycles {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)]
    (D : Finset (Finset (Sym2 S)))
    (hcycle : ∀ C ∈ D, IsCycleEdgeSet (G.induce S) C)
    (hdisj : (D : Set (Finset (Sym2 S))).PairwiseDisjoint id)
    (hcover : D.sup id = (G.induce S).edgeFinset) :
    ∃ E : Finset (Finset (Sym2 V)), (∀ C ∈ E, IsCycleEdgeSet G C) ∧
      (E : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      E.sup id = G.edgeFinset ∩ S.toFinset.sym2 ∧ E.card ≤ D.card := by
  classical
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  let g : Sym2 S ↪ Sym2 V := (Function.Embedding.subtype (· ∈ S)).sym2Map
  let E := D.image (fun C => C.map g)
  refine ⟨E, ?_, ?_, ?_, Finset.card_image_le⟩
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v, p, hp, he⟩ := hcycle B hB
    refine ⟨f v, p.map f, (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hp, ?_⟩
    rw [Walk.edges_map, ← he]
    ext e
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]
    rfl
  · intro A hA B hB hAB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (show A ∈ E from hA)
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (show B ∈ E from hB)
    have hn : C ≠ F := fun h => hAB (congrArg (·.map g) h)
    change Disjoint (C.map g) (F.map g)
    rw [Finset.disjoint_left]
    intro e heC heF
    obtain ⟨c, hc, hc'⟩ := Finset.mem_map.mp heC
    obtain ⟨f, hf, hf'⟩ := Finset.mem_map.mp heF
    have heq : c = f := g.injective (hc'.trans hf'.symm)
    exact Finset.disjoint_left.mp (hdisj hC hF hn) hc (heq.symm ▸ hf)
  · have hmap : (G.induce S).edgeFinset.map g = G.edgeFinset ∩ S.toFinset.sym2 := by
      convert G.map_edgeFinset_induce (s := S) using 1 <;> first | rfl | congr!
    rw [← hmap, ← hcover]
    ext e
    rw [Finset.mem_sup, Finset.mem_map]
    constructor
    · rintro ⟨C, hC, he⟩
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp he
      exact ⟨a, Finset.mem_sup.mpr ⟨F, hF, ha⟩, hEq⟩
    · rintro ⟨a, ha, hEq⟩
      obtain ⟨F, hF, hmem⟩ := Finset.mem_sup.mp ha
      exact ⟨F.map g, Finset.mem_image.mpr ⟨F, hF, rfl⟩, Finset.mem_map.mpr ⟨a, hmem, hEq⟩⟩

private lemma join_cycles {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Set V) [Fintype S] [Fintype T]
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (y : V)
    (hyS : y ∈ S) (hyT : y ∈ T) (hinter : ∀ v, v ∈ S → v ∈ T → v = y)
    (hcover : ∀ v, v ∈ S ∨ v ∈ T)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T))
    (hS : ∃ D : Finset (Finset (Sym2 S)), (∀ C ∈ D, IsCycleEdgeSet (G.induce S) C) ∧
      (D : Set (Finset (Sym2 S))).PairwiseDisjoint id ∧
      D.sup id = (G.induce S).edgeFinset ∧ 2 * D.card ≤ Fintype.card S - 1)
    (hT : ∃ D : Finset (Finset (Sym2 T)), (∀ C ∈ D, IsCycleEdgeSet (G.induce T) C) ∧
      (D : Set (Finset (Sym2 T))).PairwiseDisjoint id ∧
      D.sup id = (G.induce T).edgeFinset ∧ 2 * D.card ≤ Fintype.card T - 1) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ C ∈ D, IsCycleEdgeSet G C) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
      D.sup id = G.edgeFinset ∧ 2 * D.card ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨D₁, hc₁, hd₁, he₁, hn₁⟩ := hS
  obtain ⟨D₂, hc₂, hd₂, he₂, hn₂⟩ := hT
  obtain ⟨E₁, hC₁, hD₁, hE₁, hN₁⟩ := lift_cycles G S D₁ hc₁ hd₁ he₁
  obtain ⟨E₂, hC₂, hD₂, hE₂, hN₂⟩ := lift_cycles G T D₂ hc₂ hd₂ he₂
  have hcross (A : Finset (Sym2 V)) (hA : A ∈ E₁)
      (B : Finset (Sym2 V)) (hB : B ∈ E₂) : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have h₁ : e ∈ E₁.sup id := Finset.mem_sup.mpr ⟨A, hA, heA⟩
    have h₂ : e ∈ E₂.sup id := Finset.mem_sup.mpr ⟨B, hB, heB⟩
    rw [hE₁] at h₁
    rw [hE₂] at h₂
    induction e using Sym2.ind with
    | h u v =>
      simp only [Finset.mem_inter, Finset.mk_mem_sym2_iff, Set.mem_toFinset,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h₁ h₂
      exact h₁.1.ne ((hinter u h₁.2.1 h₂.2.1).trans (hinter v h₁.2.2 h₂.2.2).symm)
  refine ⟨E₁ ∪ E₂, ?_, ?_, ?_, ?_⟩
  · intro C hC
    exact (Finset.mem_union.mp hC).elim (hC₁ C) (hC₂ C)
  · intro A hA B hB hn
    rcases Finset.mem_union.mp (show A ∈ E₁ ∪ E₂ from hA) with hA | hA <;>
      rcases Finset.mem_union.mp (show B ∈ E₁ ∪ E₂ from hB) with hB | hB
    · exact hD₁ hA hB hn
    · exact hcross A hA B hB
    · exact (hcross B hB A hA).symm
    · exact hD₂ hA hB hn
  · rw [Finset.sup_union, hE₁, hE₂]
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [sup_eq_union, Finset.mem_union, Finset.mem_inter, Finset.mk_mem_sym2_iff,
        Set.mem_toFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (hedges u v h).elim (fun hS => Or.inl ⟨h, hS⟩) (fun hT => Or.inr ⟨h, hT⟩)⟩
  · have hV := card_cut_sides y S T hyS hyT hinter hcover
    have hs : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨y, hyS⟩⟩
    have ht : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨⟨y, hyT⟩⟩
    have hUnion := Finset.card_union_le (s := E₁) (t := E₂)
    omega

/-- Connected Eulerian blocks with maximum degree at most six. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 3 ≤ Fintype.card V → G.maxDegree ≤ 6 →
    (∀ y : V, (G.induce ({y}ᶜ : Set V)).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

/-- Connected Eulerian blocks with maximum degree at least eight. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 8 ≤ G.maxDegree →
    (∀ y : V, (G.induce ({y}ᶜ : Set V)).Connected) →
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ hc heven _
  suffices aux : ∀ (n : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (J : SimpleGraph W) [DecidableRel J.Adj], Fintype.card W = n → J.Connected →
      (∀ v, Even (J.degree v)) →
      ∃ D : Finset (Finset (Sym2 W)), (∀ S ∈ D, IsCycleEdgeSet J S) ∧
        (D : Set (Finset (Sym2 W))).PairwiseDisjoint id ∧ D.sup id = J.edgeFinset ∧
        2 * D.card ≤ Fintype.card W - 1 from
    aux _ V G rfl hc heven
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ J _ hcard hc heven
    by_cases hsmall : Fintype.card W < 3
    · have hEmpty : J.edgeFinset = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        induction e using Sym2.ind with
        | h u v =>
          have hu := J.degree_lt_card_verts u
          have hpos : 0 < J.degree u := (J.mem_edgeFinset.mp he : J.Adj u v).degree_pos_left
          obtain ⟨k, hk⟩ := heven u
          omega
      exact ⟨∅, by simp, by simp, by simp [hEmpty], by simp⟩
    · by_cases hblock : ∀ y : W, (J.induce ({y}ᶜ : Set W)).Connected
      · by_cases hlow : J.maxDegree ≤ 6
        · exact h1 W J hc heven (by omega) hlow hblock
        · let : Nonempty W := hc.nonempty
          obtain ⟨v, hv⟩ := J.exists_maximal_degree_vertex
          obtain ⟨k, hk⟩ := heven v
          exact h2 W J hc heven (by omega) hblock
      · push Not at hblock
        obtain ⟨y, hy⟩ := hblock
        obtain ⟨S, T, hyS, hyT, hinter, hcover, hedges, hcS, hcT, hltS, hltT⟩ :=
          exists_cutVertex_split J hc (by omega) y hy
        have hevenS := even_induce_cut_side J S T ⟨y, hyS⟩ heven hinter hedges
        have hevenT := even_induce_cut_side J T S ⟨y, hyT⟩ heven
          (fun v hT hS => hinter v hS hT) (fun u v h => (hedges u v h).symm)
        apply join_cycles J S T y hyS hyT hinter hcover hedges
        · exact ih _ (hcard ▸ hltS) S (J.induce S) rfl hcS hevenS
        · exact ih _ (hcard ▸ hltT) T (J.induce T) rfl hcT hevenT

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1_H2_R2
