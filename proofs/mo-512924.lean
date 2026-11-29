import OMAStatements.S_mo_512924

-- Problem: F_p-nullity of Ramanujan graphs (MathOverflow 512924)
-- Credit: @mattk7

namespace MO512924Proof

open Module Filter SimpleGraph Finset
open scoped Topology BigOperators

/-! ### Part 0: Adjacency helper -/

lemma adjacency_apply (K : Type) [Field K] {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → K) (u : V) :
    OMA.S_mo_512924.adjacency K G x u = ∑ v : V, (if G.Adj u v then (1 : K) else 0) * x v := by
  classical
  simp only [OMA.S_mo_512924.adjacency, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> rfl

def rowVec (p : ℕ) {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : V → ZMod p :=
  fun u => if G.Adj v u then 1 else 0

lemma adjacency_eq_sum_rowVec (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ZMod p) :
    OMA.S_mo_512924.adjacency (ZMod p) G x = ∑ v : V, x v • rowVec p G v := by
  ext u
  rw [adjacency_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, rowVec]
  by_cases h : G.Adj u v
  · have h' : G.Adj v u := h.symm
    simp [h, h', mul_comm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    simp [h, h']

lemma adjacency_single_eq_rowVec (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    OMA.S_mo_512924.adjacency (ZMod p) G (Pi.single v 1) = rowVec p G v := by
  ext u
  rw [adjacency_apply]
  simp only [rowVec]
  rw [Finset.sum_eq_single v]
  · by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
      simp [h, h']
  · intro w _ hw
    simp [Pi.single_eq_of_ne hw]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

lemma range_adjacency_eq_span_rowVec (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearMap.range (OMA.S_mo_512924.adjacency (ZMod p) G) =
      Submodule.span (ZMod p) (Set.range (rowVec p G)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [adjacency_eq_sum_rowVec]
    exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨Pi.single v 1, adjacency_single_eq_rowVec p G v⟩

lemma exists_row_basis (p : ℕ) [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ R : Finset V,
      R.card = Module.finrank (ZMod p) (LinearMap.range (OMA.S_mo_512924.adjacency (ZMod p) G)) ∧
      ∀ v : V, ∃ c : R → ZMod p,
        ∀ u : V, rowVec p G v u = ∑ b : R, c b * rowVec p G b.1 u := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod p) (Set.range (rowVec p G))
  have hs_fin : s.Finite := Set.toFinite s
  letI : Fintype s := hs_fin.fintype
  have hpick : ∀ w : s, ∃ v : V, rowVec p G v = w.1 := fun w => hs_sub w.2
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    apply Subtype.ext
    rw [← hf w₁, ← hf w₂, heq]
  let R : Finset V := Finset.univ.image f
  have hR_card_eq : R.card = Fintype.card s := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hfinrank : Module.finrank (ZMod p) (LinearMap.range (OMA.S_mo_512924.adjacency (ZMod p) G)) =
      Fintype.card s := by
    rw [range_adjacency_eq_span_rowVec, ← hs_span]
    simpa [Set.toFinset_card] using finrank_span_set_eq_card (s := s) hs_li
  have hrange_eq : Set.range (fun b : R => rowVec p G b.1) = s := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only
      rw [hf w]
      exact w.2
    · intro hy
      refine ⟨⟨f ⟨y, hy⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩, hf ⟨y, hy⟩⟩
  refine ⟨R, hR_card_eq.trans hfinrank.symm, ?_⟩
  intro v
  have hv_mem : rowVec p G v ∈ Submodule.span (ZMod p) (Set.range (fun b : R => rowVec p G b.1)) := by
    rw [hrange_eq, hs_span]
    exact Submodule.subset_span ⟨v, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  refine ⟨c, fun u => ?_⟩
  have hu := congrFun hc u
  rw [← hu, Finset.sum_apply]
  rfl

/-! ### Part 1: Acyclic graphs and bipartite incidence bound -/

lemma card_edgeFinset_add_one_le_of_isAcyclic {α : Type*} [Fintype α] [Nonempty α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    H.edgeFinset.card + 1 ≤ Fintype.card α := by
  classical
  induction hn : Fintype.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases hconn : H.Connected
    · have htree : H.IsTree := ⟨hconn, hH⟩
      have hcard := htree.card_edgeFinset
      omega
    · obtain ⟨a⟩ := ‹Nonempty α›
      let S : Set α := {x | H.Reachable a x}
      have hS_nonempty : S.Nonempty := ⟨a, SimpleGraph.Reachable.refl a⟩
      have hSc_nonempty : Sᶜ.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
        apply hconn
        refine ⟨fun u v => ?_⟩
        have hu : H.Reachable a u := by
          have : u ∈ S := by rw [h]; trivial
          exact this
        have hv : H.Reachable a v := by
          have : v ∈ S := by rw [h]; trivial
          exact this
        exact hu.symm.trans hv
      have : Nonempty S := hS_nonempty.to_subtype
      have : Nonempty (Sᶜ : Set α) := hSc_nonempty.to_subtype
      let HS : SimpleGraph S := H.induce S
      let HSc : SimpleGraph (Sᶜ : Set α) := H.induce (Sᶜ : Set α)
      let embS : HS ↪g H := SimpleGraph.Embedding.induce (G := H) S
      let embSc : HSc ↪g H := SimpleGraph.Embedding.induce (G := H) (Sᶜ : Set α)
      have hHS_acyc : HS.IsAcyclic := by
        intro v c hc
        exact hH (c.map embS.toHom) (hc.map embS.injective)
      have hHSc_acyc : HSc.IsAcyclic := by
        intro v c hc
        exact hH (c.map embSc.toHom) (hc.map embSc.injective)
      have hsum_card : Fintype.card S + Fintype.card (Sᶜ : Set α) = Fintype.card α := by
        have h1 : Fintype.card S = (Finset.univ.filter (· ∈ S)).card := Fintype.card_subtype _
        have h2 : Fintype.card (Sᶜ : Set α) = (Finset.univ.filter (· ∈ S))ᶜ.card := by
          rw [Fintype.card_subtype]
          congr 1
          ext x
          simp
        rw [h1, h2]
        exact Finset.card_add_card_compl _
      have hS_pos : 0 < Fintype.card S := Fintype.card_pos
      have hSc_pos : 0 < Fintype.card (Sᶜ : Set α) := Fintype.card_pos
      have h1 : HS.edgeFinset.card + 1 ≤ Fintype.card S :=
        ih (Fintype.card S) (by omega) HS hHS_acyc rfl
      have h2 : HSc.edgeFinset.card + 1 ≤ Fintype.card (Sᶜ : Set α) :=
        ih (Fintype.card (Sᶜ : Set α)) (by omega) HSc hHSc_acyc rfl
      have hedge_le : H.edgeFinset.card ≤ HS.edgeFinset.card + HSc.edgeFinset.card := by
        have hsub : H.edgeFinset ⊆
            HS.edgeFinset.image (Sym2.map Subtype.val) ∪
            HSc.edgeFinset.image (Sym2.map Subtype.val) := by
          intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            have huv : H.Adj u v := he
            by_cases hu : u ∈ S
            · have hv : v ∈ S := hu.trans huv.reachable
              rw [Finset.mem_union]
              left
              rw [Finset.mem_image]
              refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
              rw [SimpleGraph.mem_edgeFinset]
              exact huv
            · have hv : v ∉ S := fun hv => hu (hv.trans huv.symm.reachable)
              rw [Finset.mem_union]
              right
              rw [Finset.mem_image]
              refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
              rw [SimpleGraph.mem_edgeFinset]
              exact huv
        calc H.edgeFinset.card
            ≤ (HS.edgeFinset.image (Sym2.map Subtype.val) ∪
               HSc.edgeFinset.image (Sym2.map Subtype.val)).card := Finset.card_le_card hsub
          _ ≤ (HS.edgeFinset.image (Sym2.map Subtype.val)).card +
              (HSc.edgeFinset.image (Sym2.map Subtype.val)).card := Finset.card_union_le _ _
          _ ≤ HS.edgeFinset.card + HSc.edgeFinset.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
      omega

/-- Bipartite incidence graph between a subset `R` of vertices and all vertices `V`. -/
def incGraph {V : Type*} (G : SimpleGraph V) (R : Finset V) : SimpleGraph (R ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl b, Sum.inr u => G.Adj b.1 u
    | Sum.inr u, Sum.inl b => G.Adj b.1 u
    | _, _ => False
  symm := ⟨by rintro (b | u) (b' | u') h <;> simp_all⟩
  loopless := ⟨by rintro (b | u) <;> simp⟩

/-- Number of edges in an induced bipartite subgraph of `incGraph G R` on `S ⊕ US`,
when every neighbor of every `b ∈ S` belongs to `US`. -/
lemma card_edgeFinset_bipartite_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (R : Finset V) (S : Finset R) (US : Finset V)
    (hclosed : ∀ b ∈ S, ∀ u : V, G.Adj b.1 u → u ∈ US)
    (P : Set (R ⊕ V))
    (hP_inl : ∀ b : R, Sum.inl b ∈ P ↔ b ∈ S)
    (hP_inr : ∀ u : V, Sum.inr u ∈ P ↔ u ∈ US)
    [DecidablePred (· ∈ P)] [DecidableRel ((incGraph G R).induce P).Adj] :
    ((incGraph G R).induce P).edgeFinset.card = d * S.card := by
  classical
  let pairs : Finset (R × V) := S.biUnion (fun b => (G.neighborFinset b.1).map
    ⟨fun u => (b, u), fun u₁ u₂ h => (Prod.mk.inj h).2⟩)
  have hpairs_mem : ∀ x : R × V, x ∈ pairs ↔ x.1 ∈ S ∧ G.Adj x.1.1 x.2 := by
    intro ⟨b, u⟩
    simp only [pairs, Finset.mem_biUnion, Finset.mem_map,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨b', hb', u', hu', heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hb', hu'⟩
    · rintro ⟨hb, hu⟩
      exact ⟨b, hb, u, hu, rfl⟩
  have hpairs_card : pairs.card = d * S.card := by
    rw [Finset.card_biUnion]
    · simp only [Finset.card_map]
      have hdeg : ∀ b ∈ S, (G.neighborFinset b.1).card = d := fun b _ => by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg b.1
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      obtain ⟨u₁, _, rfl⟩ := hx₁
      obtain ⟨u₂, _, heq⟩ := hx₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hpairs_card]
  symm
  refine Finset.card_bij
    (fun x hx => s(⟨Sum.inl x.1, (hP_inl x.1).mpr ((hpairs_mem x).mp hx).1⟩,
      ⟨Sum.inr x.2, (hP_inr x.2).mpr (hclosed x.1 ((hpairs_mem x).mp hx).1 x.2 ((hpairs_mem x).mp hx).2)⟩))
    ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_edgeFinset]
    exact ((hpairs_mem x).mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hb : x₁.1 = x₂.1 := Sum.inl.inj (congrArg Subtype.val h1)
      have hu : x₁.2 = x₂.2 := Sum.inr.inj (congrArg Subtype.val h2)
      exact Prod.ext hb hu
    · exact absurd (congrArg Subtype.val h1) (by simp)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with ⟨b | u, hx⟩ <;> rcases y with ⟨b' | u', hy⟩
      · exact False.elim he
      · have hbu : G.Adj b.1 u' := he
        have hb : b ∈ S := (hP_inl b).mp hx
        refine ⟨(b, u'), (hpairs_mem (b, u')).mpr ⟨hb, hbu⟩, ?_⟩
        simp
      · have hbu : G.Adj b'.1 u := he
        have hb' : b' ∈ S := (hP_inl b').mp hy
        refine ⟨(b', u), (hpairs_mem (b', u)).mpr ⟨hb', hbu⟩, ?_⟩
        simp [Sym2.eq_swap]
      · exact False.elim he

lemma card_subtype_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (S : Finset R) (US : Finset V)
    (P : Set (R ⊕ V)) [DecidablePred (· ∈ P)]
    (hP_inl : ∀ b : R, Sum.inl b ∈ P ↔ b ∈ S)
    (hP_inr : ∀ u : V, Sum.inr u ∈ P ↔ u ∈ US) :
    Fintype.card P = S.card + US.card := by
  classical
  let e : P ≃ (S ⊕ US) :=
    { toFun := fun x => match x with
        | ⟨Sum.inl b, hx⟩ => Sum.inl ⟨b, (hP_inl b).mp hx⟩
        | ⟨Sum.inr u, hx⟩ => Sum.inr ⟨u, (hP_inr u).mp hx⟩
      invFun := fun y => match y with
        | Sum.inl ⟨b, hb⟩ => ⟨Sum.inl b, (hP_inl b).mpr hb⟩
        | Sum.inr ⟨u, hu⟩ => ⟨Sum.inr u, (hP_inr u).mpr hu⟩
      left_inv := by rintro ⟨b | u, hx⟩ <;> rfl
      right_inv := by rintro (⟨b, hb⟩ | ⟨u, hu⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]

lemma connected_induce_connectedComponent {α : Type*} (B : SimpleGraph α)
    (C : B.ConnectedComponent) :
    (B.induce {x : α | B.connectedComponentMk x = C}).Connected :=
  { preconnected := by
      intro ⟨u, hu⟩ ⟨v, hv⟩
      have hreach : B.Reachable u v :=
        SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
      obtain ⟨w⟩ := hreach
      suffices ∀ {a b : α} (p : B.Walk a b) (ha : B.connectedComponentMk a = C)
          (hb : B.connectedComponentMk b = C),
          (B.induce {x : α | B.connectedComponentMk x = C}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
        this w hu hv
      intro a b p ha hb
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        have hy : B.connectedComponentMk y = C :=
          (SimpleGraph.ConnectedComponent.sound hxy.symm.reachable).trans ha
        have hstep : (B.induce {x : α | B.connectedComponentMk x = C}).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hxy
        exact hstep.reachable.trans (ih hy hb)
    nonempty := by
      obtain ⟨x, hx⟩ := C.nonempty_supp
      exact ⟨⟨x, hx⟩⟩ }

/-! ### Part 2: Exact finite nullity bound for connected (p+1)-regular graphs -/

lemma exact_nullity_bound (p : ℕ) [Fact p.Prime] {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree (p + 1)) :
    p * OMA.S_mo_512924.nullity p G ≤ (p - 1) * Fintype.card V + 2 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set r := Module.finrank (ZMod p) (LinearMap.range (OMA.S_mo_512924.adjacency (ZMod p) G))
  have hrn : r + OMA.S_mo_512924.nullity p G = Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_512924.adjacency (ZMod p) G)
    simpa [OMA.S_mo_512924.nullity, r, Module.finrank_pi] using h
  suffices hcard_le : Fintype.card V ≤ p * r + 2 by
    have h1 : p * (OMA.S_mo_512924.nullity p G) + p * r = p * Fintype.card V := by
      rw [← mul_add, add_comm, hrn]
    have h2 : (p - 1) * Fintype.card V + Fintype.card V = p * Fintype.card V := by
      have : (p - 1) + 1 = p := by omega
      calc (p - 1) * Fintype.card V + Fintype.card V
          = ((p - 1) + 1) * Fintype.card V := by ring
        _ = p * Fintype.card V := by rw [this]
    omega
  by_contra hgt
  push Not at hgt
  obtain ⟨R, hR_card, hR_span⟩ := exists_row_basis p G
  let B := incGraph G R
  have hdeg_nb : ∀ v : V, (G.neighborFinset v).card = p + 1 := fun v => by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hreg v
  have hu_has_R : ∀ u : V, ∃ b : R, G.Adj b.1 u := by
    intro u
    have hpos : 0 < (G.neighborFinset u).card := by rw [hdeg_nb u]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [SimpleGraph.mem_neighborFinset] at hv
    obtain ⟨c, hc⟩ := hR_span v
    have h1 : (1 : ZMod p) = ∑ b : R, c b * rowVec p G b.1 u := by
      have := hc u
      simpa [rowVec, hv.symm] using this
    by_contra hnone
    push Not at hnone
    have hzero : ∑ b : R, c b * rowVec p G b.1 u = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [rowVec, hnone b]
    rw [hzero] at h1
    exact one_ne_zero h1
  let RC : B.ConnectedComponent → Finset R :=
    fun C => Finset.univ.filter (fun b => B.connectedComponentMk (Sum.inl b) = C)
  let UC : B.ConnectedComponent → Finset V :=
    fun C => Finset.univ.filter (fun u => B.connectedComponentMk (Sum.inr u) = C)
  have hRC_nonempty : ∀ C : B.ConnectedComponent, (RC C).Nonempty := by
    intro C
    obtain ⟨x, hx⟩ := C.nonempty_supp
    rcases x with b | u
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hx⟩⟩
    · obtain ⟨b, hbu⟩ := hu_has_R u
      have hBadj : B.Adj (Sum.inl b) (Sum.inr u) := hbu
      have hmk : B.connectedComponentMk (Sum.inl b) = B.connectedComponentMk (Sum.inr u) :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hBadj)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmk.trans hx⟩⟩
  have hUC_nonempty : ∀ C : B.ConnectedComponent, (UC C).Nonempty := by
    intro C
    obtain ⟨b, hb⟩ := hRC_nonempty C
    have hpos : 0 < (G.neighborFinset b.1).card := by rw [hdeg_nb b.1]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rw [SimpleGraph.mem_neighborFinset] at hu
    have hBadj : B.Adj (Sum.inr u) (Sum.inl b) := hu
    have hmk : B.connectedComponentMk (Sum.inr u) = C := by
      have h1 : B.connectedComponentMk (Sum.inr u) = B.connectedComponentMk (Sum.inl b) :=
        SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hBadj)
      exact h1.trans (Finset.mem_filter.mp hb).2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmk⟩⟩
  have hcomp_closed : ∀ C : B.ConnectedComponent, ∀ b ∈ RC C, ∀ u : V, G.Adj b.1 u → u ∈ UC C := by
    intro C b hb u hbu
    rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ u, ?_⟩
    have hBadj : B.Adj (Sum.inr u) (Sum.inl b) := hbu
    exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hBadj)).trans hb.2
  have hcomp_bound : ∀ C : B.ConnectedComponent, (UC C).card ≤ p * (RC C).card + 1 := by
    intro C
    let PC : Set (R ⊕ V) := {x | B.connectedComponentMk x = C}
    let BC := B.induce PC
    have hBC_conn : BC.Connected := connected_induce_connectedComponent B C
    have hvert : Fintype.card PC = (RC C).card + (UC C).card :=
      card_subtype_bipartite R (RC C) (UC C) PC
        (fun b => by simp [PC, RC]) (fun u => by simp [PC, UC])
    have hedge : BC.edgeFinset.card = (p + 1) * (RC C).card :=
      card_edgeFinset_bipartite_induce G hreg R (RC C) (UC C) (hcomp_closed C) PC
        (fun b => by simp [PC, RC]) (fun u => by simp [PC, UC])
    have hle := hBC_conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hle
    rw [hvert, hedge] at hle
    nlinarith
  have htree_dichotomy : ∀ C : B.ConnectedComponent, (UC C).card = p * (RC C).card + 1 →
      ∀ v : V, (∀ u ∈ UC C, ¬ G.Adj v u) ∨ (∀ u : V, G.Adj v u → u ∈ UC C) := by
    intro C heqC v
    let PC : Set (R ⊕ V) := {x | B.connectedComponentMk x = C}
    let BC := B.induce PC
    have hBC_conn : BC.Connected := connected_induce_connectedComponent B C
    have hvert : Fintype.card PC = (RC C).card + (UC C).card :=
      card_subtype_bipartite R (RC C) (UC C) PC
        (fun b => by simp [PC, RC]) (fun u => by simp [PC, UC])
    have hedge : BC.edgeFinset.card = (p + 1) * (RC C).card :=
      card_edgeFinset_bipartite_induce G hreg R (RC C) (UC C) (hcomp_closed C) PC
        (fun b => by simp [PC, RC]) (fun u => by simp [PC, UC])
    have hBC_tree : BC.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hBC_conn, ?_⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hvert, hedge, heqC]
      ring
    obtain ⟨c, hc⟩ := hR_span v
    let S : Finset R := (RC C).filter (fun b => c b ≠ 0)
    have hrow_UC : ∀ u ∈ UC C, rowVec p G v u = ∑ b ∈ S, c b * rowVec p G b.1 u := by
      intro u hu
      rw [hc u]
      have hsub : S ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      intro b _ hbS
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hnotRC : b ∉ RC C := fun hRC => hbS (Finset.mem_filter.mpr ⟨hRC, hcb⟩)
        have hnotadj : ¬ G.Adj b.1 u := by
          intro hbu
          apply hnotRC
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_univ b, ?_⟩
          have hBadj : B.Adj (Sum.inl b) (Sum.inr u) := hbu
          exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hBadj)).trans hu.2
        simp [rowVec, hnotadj]
    by_cases hS_empty : S = ∅
    · left
      intro u hu hadj
      have h1 := hrow_UC u hu
      simp only [hS_empty, Finset.sum_empty, rowVec, hadj, ↓reduceIte] at h1
      exact one_ne_zero h1
    · right
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let US : Finset V := (UC C).filter (fun u => ∃ b ∈ S, G.Adj b.1 u)
      have hS_closed : ∀ b ∈ S, ∀ u : V, G.Adj b.1 u → u ∈ US := by
        intro b hb u hbu
        have hbRC : b ∈ RC C := (Finset.mem_filter.mp hb).1
        exact Finset.mem_filter.mpr ⟨hcomp_closed C b hbRC u hbu, ⟨b, hb, hbu⟩⟩
      let PF : Set (R ⊕ V) := {x | match x with | Sum.inl b => b ∈ S | Sum.inr u => u ∈ US}
      have hPF_sub : PF ⊆ PC := by
        rintro (b | u) hx
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      let F := B.induce PF
      have hF_acyc : F.IsAcyclic := by
        let emb : F ↪g BC :=
          { toFun := fun x => ⟨x.1, hPF_sub x.2⟩
            inj' := fun ⟨x, hx⟩ ⟨y, hy⟩ h => Subtype.ext (Subtype.mk.inj h)
            map_rel_iff' := Iff.rfl }
        intro x cyc hcyc
        exact hBC_tree.isAcyclic (cyc.map emb.toHom) (hcyc.map emb.injective)
      have hF_nonempty : Nonempty PF := by
        obtain ⟨b, hb⟩ := hS_ne
        exact ⟨⟨Sum.inl b, hb⟩⟩
      have hF_vert : Fintype.card PF = S.card + US.card :=
        card_subtype_bipartite R S US PF (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      have hF_edge : F.edgeFinset.card = (p + 1) * S.card :=
        card_edgeFinset_bipartite_induce G hreg R S US hS_closed PF
          (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      have hF_le := card_edgeFinset_add_one_le_of_isAcyclic F hF_acyc
      rw [hF_vert, hF_edge] at hF_le
      have hUS_ge : p * S.card + 1 ≤ US.card := by nlinarith
      let degS : V → ℕ := fun u => (S.filter (fun b => G.Adj b.1 u)).card
      have hsum_degS : ∑ u ∈ US, degS u = (p + 1) * S.card := by
        simp only [degS, Finset.card_filter]
        rw [Finset.sum_comm]
        calc ∑ b ∈ S, ∑ u ∈ US, (if G.Adj b.1 u then 1 else 0)
            = ∑ b ∈ S, (US.filter (fun u => G.Adj b.1 u)).card := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.card_filter]
          _ = ∑ b ∈ S, (p + 1) := by
                refine Finset.sum_congr rfl fun b hb => ?_
                have hfeq : US.filter (fun u => G.Adj b.1 u) = G.neighborFinset b.1 := by
                  ext u
                  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
                  exact ⟨fun h => h.2, fun h => ⟨hS_closed b hb u h, h⟩⟩
                rw [hfeq]
                exact hdeg_nb b.1
          _ = (p + 1) * S.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
      let U1 : Finset V := US.filter (fun u => degS u = 1)
      let U2 : Finset V := US.filter (fun u => 2 ≤ degS u)
      have hdegS_pos : ∀ u ∈ US, 1 ≤ degS u := by
        intro u hu
        obtain ⟨b, hb, hbu⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbu⟩⟩
      have hU_part : U1.card + U2.card = US.card := by
        have hdisj : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have h1 := (Finset.mem_filter.mp hu1).2
          have h2 := (Finset.mem_filter.mp hu2).2
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1
        ext u
        simp only [Finset.mem_union, U1, U2, Finset.mem_filter]
        constructor
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        · intro hu
          have hpos := hdegS_pos u hu
          by_cases h1 : degS u = 1
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, by omega⟩
      have hU_weighted : U1.card + 2 * U2.card ≤ (p + 1) * S.card := by
        rw [← hsum_degS]
        have hdisj : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have h1 := (Finset.mem_filter.mp hu1).2
          have h2 := (Finset.mem_filter.mp hu2).2
          omega
        have hunion : U1 ∪ U2 = US := by
          ext u
          simp only [Finset.mem_union, U1, U2, Finset.mem_filter]
          constructor
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
          · intro hu
            have hpos := hdegS_pos u hu
            by_cases h1 : degS u = 1
            · exact Or.inl ⟨hu, h1⟩
            · exact Or.inr ⟨hu, by omega⟩
        rw [← hunion, Finset.sum_union hdisj]
        have h1 : U1.card ≤ ∑ u ∈ U1, degS u := by
          calc U1.card = ∑ _u ∈ U1, 1 := by simp
            _ ≤ ∑ u ∈ U1, degS u := Finset.sum_le_sum fun u hu => by
                have := (Finset.mem_filter.mp hu).2; omega
        have h2 : 2 * U2.card ≤ ∑ u ∈ U2, degS u := by
          calc 2 * U2.card = ∑ _u ∈ U2, 2 := by simp [mul_comm]
            _ ≤ ∑ u ∈ U2, degS u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        omega
      have hU1_sub : U1 ⊆ G.neighborFinset v := by
        intro u hu
        have huUS : u ∈ US := (Finset.mem_filter.mp hu).1
        have huUC : u ∈ UC C := (Finset.mem_filter.mp huUS).1
        have hdeg1 : (S.filter (fun b => G.Adj b.1 u)).card = 1 := (Finset.mem_filter.mp hu).2
        obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hdeg1
        have hb₀_mem : b₀ ∈ S.filter (fun b => G.Adj b.1 u) := by rw [hb₀_eq]; simp
        have hb₀S : b₀ ∈ S := (Finset.mem_filter.mp hb₀_mem).1
        have hb₀_adj : G.Adj b₀.1 u := (Finset.mem_filter.mp hb₀_mem).2
        have hcb₀ : c b₀ ≠ 0 := (Finset.mem_filter.mp hb₀S).2
        have hrow := hrow_UC u huUC
        have hsum_eq : ∑ b ∈ S, c b * rowVec p G b.1 u = c b₀ := by
          rw [Finset.sum_eq_single b₀]
          · simp [rowVec, hb₀_adj]
          · intro b hb hne
            have hnotadj : ¬ G.Adj b.1 u := by
              intro hadj
              have : b ∈ S.filter (fun b => G.Adj b.1 u) := Finset.mem_filter.mpr ⟨hb, hadj⟩
              rw [hb₀_eq, Finset.mem_singleton] at this
              exact hne this
            simp [rowVec, hnotadj]
          · intro hnot; exact absurd hb₀S hnot
        rw [hsum_eq] at hrow
        have hne0 : rowVec p G v u ≠ 0 := by rw [hrow]; exact hcb₀
        rw [SimpleGraph.mem_neighborFinset]
        by_contra hnv
        simp [rowVec, hnv] at hne0
      have hU1_le : U1.card ≤ p + 1 := by
        calc U1.card ≤ (G.neighborFinset v).card := Finset.card_le_card hU1_sub
          _ = p + 1 := hdeg_nb v
      have hS_le1 : S.card ≤ 1 := by
        by_contra hS2
        push Not at hS2
        have hU1_ge : 2 * US.card ≤ U1.card + (p + 1) * S.card := by omega
        nlinarith
      have hS_eq1 : S.card = 1 := by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
        omega
      obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp hS_eq1
      have hb₀S : b₀ ∈ S := by rw [hb₀_eq]; simp
      have hNb₀_sub : G.neighborFinset b₀.1 ⊆ G.neighborFinset v := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        have huUS : u ∈ US := hS_closed b₀ hb₀S u hu
        have hdeg1 : degS u = 1 := by
          have : S.filter (fun b => G.Adj b.1 u) = {b₀} := by
            ext b
            simp only [Finset.mem_filter, hb₀_eq, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hu⟩⟩
          simp [degS, this]
        exact hU1_sub (Finset.mem_filter.mpr ⟨huUS, hdeg1⟩)
      have hNb₀_eq : G.neighborFinset b₀.1 = G.neighborFinset v :=
        Finset.eq_of_subset_of_card_le hNb₀_sub (by rw [hdeg_nb b₀.1, hdeg_nb v])
      intro u huv
      have huNb₀ : u ∈ G.neighborFinset b₀.1 := by
        rw [hNb₀_eq, SimpleGraph.mem_neighborFinset]; exact huv
      rw [SimpleGraph.mem_neighborFinset] at huNb₀
      exact hcomp_closed C b₀ (Finset.mem_filter.mp hb₀S).1 u huNb₀
  let Good : Finset B.ConnectedComponent :=
    Finset.univ.filter (fun C => (UC C).card = p * (RC C).card + 1)
  have hsum_UC : ∑ C : B.ConnectedComponent, (UC C).card = Fintype.card V := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset B.ConnectedComponent))
      (f := fun u => B.connectedComponentMk (Sum.inr u))
      (fun _ _ => Finset.mem_univ _)
    simpa [UC] using h.symm
  have hsum_RC : ∑ C : B.ConnectedComponent, (RC C).card = r := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset R))
      (t := (Finset.univ : Finset B.ConnectedComponent))
      (f := fun b => B.connectedComponentMk (Sum.inl b))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_coe, hR_card] at h
    simpa [RC] using h.symm
  have hGood_ge3 : 3 ≤ Good.card := by
    have hle : ∑ C : B.ConnectedComponent, (UC C).card ≤
        ∑ C : B.ConnectedComponent, (p * (RC C).card + if C ∈ Good then 1 else 0) := by
      refine Finset.sum_le_sum fun C _ => ?_
      have hcb := hcomp_bound C
      by_cases hC : C ∈ Good
      · simp [hC, hcb]
      · have hne : (UC C).card ≠ p * (RC C).card + 1 := by
          intro heq; exact hC (Finset.mem_filter.mpr ⟨Finset.mem_univ C, heq⟩)
        simp only [hC, ↓reduceIte, add_zero]
        omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_UC, hsum_RC] at hle
    have hsum_ind : (∑ C : B.ConnectedComponent, if C ∈ Good then 1 else 0) = Good.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum_ind] at hle
    omega
  obtain ⟨C1, hC1⟩ := Finset.card_pos.mp (by omega : 0 < Good.card)
  have hpos1 : 0 < (Good.erase C1).card := by
    rw [Finset.card_erase_of_mem hC1]; omega
  obtain ⟨C2, hC2e⟩ := Finset.card_pos.mp hpos1
  have hC2 : C2 ∈ Good := Finset.mem_of_mem_erase hC2e
  have h12 : C2 ≠ C1 := Finset.ne_of_mem_erase hC2e
  have hpos2 : 0 < ((Good.erase C1).erase C2).card := by
    rw [Finset.card_erase_of_mem hC2e, Finset.card_erase_of_mem hC1]; omega
  obtain ⟨C3, hC3e⟩ := Finset.card_pos.mp hpos2
  have hC3 : C3 ∈ Good := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC3e)
  have h32 : C3 ≠ C2 := Finset.ne_of_mem_erase hC3e
  have h31 : C3 ≠ C1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hC3e)
  have hcover : ∀ C ∈ Good, ∀ v : V, v ∈ UC C ∨ ∀ u : V, G.Adj v u → u ∈ UC C := by
    intro C hC v
    have hdic := htree_dichotomy C (Finset.mem_filter.mp hC).2
    obtain ⟨v₀, hv₀⟩ := hUC_nonempty C
    obtain ⟨w⟩ := hconn v₀ v
    suffices ∀ {a b : V} (q : G.Walk a b),
        (a ∈ UC C ∨ ∀ u : V, G.Adj a u → u ∈ UC C) →
        (b ∈ UC C ∨ ∀ u : V, G.Adj b u → u ∈ UC C) from
      this w (Or.inl hv₀)
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y z hxy q' ih =>
      apply ih
      rcases ha with hx | hxW
      · rcases hdic y with hno | hall
        · exact absurd hxy.symm (hno x hx)
        · exact Or.inr hall
      · exact Or.inl (hxW y hxy)
  obtain ⟨v, hv3⟩ := hUC_nonempty C3
  have hv3_mk : B.connectedComponentMk (Sum.inr v) = C3 := (Finset.mem_filter.mp hv3).2
  have hnv1 : v ∉ UC C1 := fun h => h31 (hv3_mk.symm.trans (Finset.mem_filter.mp h).2)
  have hnv2 : v ∉ UC C2 := fun h => h32 (hv3_mk.symm.trans (Finset.mem_filter.mp h).2)
  have hvW1 : ∀ u : V, G.Adj v u → u ∈ UC C1 := (hcover C1 hC1 v).resolve_left hnv1
  have hvW2 : ∀ u : V, G.Adj v u → u ∈ UC C2 := (hcover C2 hC2 v).resolve_left hnv2
  have hdegv : 0 < (G.neighborFinset v).card := by rw [hdeg_nb v]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hdegv
  rw [SimpleGraph.mem_neighborFinset] at hu
  have hu1 : B.connectedComponentMk (Sum.inr u) = C1 := (Finset.mem_filter.mp (hvW1 u hu)).2
  have hu2 : B.connectedComponentMk (Sum.inr u) = C2 := (Finset.mem_filter.mp (hvW2 u hu)).2
  exact h12 (hu2.symm.trans hu1)

/-! ### Part 3: Asymptotic consequence -/

lemma asymptotic_bound (p : ℕ) [Fact p.Prime] :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      OMA.S_mo_512924.Ramanujan p G →
      (OMA.S_mo_512924.nullity p G : ℝ) / n ≤ 1 - 1 / (p : ℝ) + ε := by
  intro ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (2 / ((p : ℝ) * ε)) + 1, fun n hn G hRam => ?_⟩
  have hfin : p * OMA.S_mo_512924.nullity p G ≤ (p - 1) * Fintype.card (Fin n) + 2 := by
    classical
    exact exact_nullity_bound p G hRam.1 hRam.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hfinR : (p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ) ≤
      ((p : ℝ) - 1) * (n : ℝ) + 2 := by
    have hcast : ((p * OMA.S_mo_512924.nullity p G : ℕ) : ℝ) ≤
        (((p - 1) * Fintype.card (Fin n) + 2 : ℕ) : ℝ) := by
      exact_mod_cast hfin
    rw [Fintype.card_fin] at hcast
    push_cast [Nat.cast_sub hp1] at hcast
    exact hcast
  have hpn_pos : (0 : ℝ) < (p : ℝ) * (n : ℝ) := mul_pos hp_pos hn_pos
  have h2_le : 2 / ((p : ℝ) * (n : ℝ)) ≤ ε := by
    have hceil : 2 / ((p : ℝ) * ε) ≤ (n : ℝ) := by
      have h1 : 2 / ((p : ℝ) * ε) ≤ (Nat.ceil (2 / ((p : ℝ) * ε)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / ((p : ℝ) * ε)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 / ((p : ℝ) * ε)) ≤ n by omega)
      linarith
    rw [div_le_iff₀ hpn_pos]
    have hpe : (0 : ℝ) < (p : ℝ) * ε := mul_pos hp_pos hε
    have := (div_le_iff₀ hpe).mp hceil
    nlinarith
  have hdiv : (OMA.S_mo_512924.nullity p G : ℝ) / (n : ℝ) ≤
      1 - 1 / (p : ℝ) + 2 / ((p : ℝ) * (n : ℝ)) := by
    have hstep : (OMA.S_mo_512924.nullity p G : ℝ) / (n : ℝ) =
        ((p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ)) / ((p : ℝ) * (n : ℝ)) := by
      field_simp
    rw [hstep]
    have htarget : 1 - 1 / (p : ℝ) + 2 / ((p : ℝ) * (n : ℝ)) =
        (((p : ℝ) - 1) * (n : ℝ) + 2) / ((p : ℝ) * (n : ℝ)) := by
      field_simp
    rw [htarget]
    exact div_le_div_of_nonneg_right hfinR hpn_pos.le
  linarith

/-! ### Part 4: Complete graph K_{p+2} -/

lemma completeGraph_example (p : ℕ) [Fact p.Prime] :
    OMA.S_mo_512924.Ramanujan p (completeGraph (Fin (p + 2))) ∧
      OMA.S_mo_512924.nullity p (completeGraph (Fin (p + 2))) = 0 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let G := completeGraph (Fin (p + 2))
  have hconn : G.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (show G.Adj u v from h)
  have hreg : G.IsRegularOfDegree (p + 1) := by
    intro v
    have hnb : G.neighborFinset v = Finset.univ.erase v := by
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      simp [G, ne_comm]
    rw [SimpleGraph.degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hadj_apply : ∀ (K : Type) [Field K] (x : Fin (p + 2) → K) (i : Fin (p + 2)),
      OMA.S_mo_512924.adjacency K G x i = (∑ j : Fin (p + 2), x j) - x i := by
    intro K _ x i
    rw [adjacency_apply]
    have hsum : (∑ j : Fin (p + 2), (if G.Adj i j then (1 : K) else 0) * x j) + x i =
        ∑ j : Fin (p + 2), x j := by
      rw [← Finset.sum_erase_add (s := Finset.univ) (f := x) (Finset.mem_univ i)]
      congr 1
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j => (if G.Adj i j then (1 : K) else 0) * x j) (Finset.mem_univ i)]
      have hself : (if G.Adj i i then (1 : K) else 0) * x i = 0 := by simp [G]
      rw [hself, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [G, hne]
    exact eq_sub_of_add_eq hsum
  have heig : ∀ μ : ℝ, (OMA.S_mo_512924.adjacency ℝ G).HasEigenvalue μ →
      |μ| = (p : ℝ) + 1 ∨ |μ| ≤ 2 * Real.sqrt p := by
    intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hxv : OMA.S_mo_512924.adjacency ℝ G x = μ • x := hx.apply_eq_smul
    have hxne : x ≠ 0 := hx.2
    have heq : ∀ i : Fin (p + 2), (μ + 1) * x i = ∑ j : Fin (p + 2), x j := by
      intro i
      have hi := congrFun hxv i
      rw [hadj_apply ℝ x i, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    by_cases hμ1 : μ = -1
    · right
      rw [hμ1]
      have h1le : (1 : ℝ) ≤ Real.sqrt p := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ p by omega))
      norm_num
      linarith
    · left
      have hconst : ∀ i j : Fin (p + 2), x i = x j := by
        intro i j
        have h1 := heq i
        have h2 := heq j
        have hne : μ + 1 ≠ 0 := fun h => hμ1 (by linarith)
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      let i0 : Fin (p + 2) := ⟨0, by omega⟩
      have hne0 : x i0 ≠ 0 := by
        intro h0
        apply hxne
        ext j
        rw [hconst j i0, h0]
        rfl
      have hsum : (∑ j : Fin (p + 2), x j) = ((p : ℝ) + 2) * x i0 := by
        have : ∀ j : Fin (p + 2), x j = x i0 := fun j => hconst j i0
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      have hi0 := heq i0
      rw [hsum] at hi0
      have hμeq : μ = (p : ℝ) + 1 := by
        have : (μ + 1 - ((p : ℝ) + 2)) * x i0 = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hne0
      rw [hμeq, abs_of_nonneg (by positivity)]
  have hnull : OMA.S_mo_512924.nullity p G = 0 := by
    have hker : LinearMap.ker (OMA.S_mo_512924.adjacency (ZMod p) G) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have heq : ∀ i : Fin (p + 2), x i = ∑ j : Fin (p + 2), x j := by
        intro i
        have hi := congrFun hx i
        rw [hadj_apply (ZMod p) x i] at hi
        exact (sub_eq_zero.mp hi).symm
      let i0 : Fin (p + 2) := ⟨0, by omega⟩
      have hconst : ∀ j : Fin (p + 2), x j = x i0 := fun j => (heq j).trans (heq i0).symm
      have hsum : (∑ j : Fin (p + 2), x j) = ((p + 2 : ℕ) : ZMod p) * x i0 := by
        simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : x i0 = ((p + 2 : ℕ) : ZMod p) * x i0 := (heq i0).trans hsum
      have hp_zero : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
      have h2 : ((p + 2 : ℕ) : ZMod p) = 2 := by
        push_cast
        rw [hp_zero, zero_add]
      rw [h2] at h1
      have hx0 : x i0 = 0 := by
        calc x i0 = 2 * x i0 - x i0 := by ring
          _ = x i0 - x i0 := by rw [← h1]
          _ = 0 := sub_self _
      ext j
      rw [hconst j, hx0]
      rfl
    simp [OMA.S_mo_512924.nullity, hker]
  refine ⟨?_, hnull⟩
  unfold OMA.S_mo_512924.Ramanujan
  refine ⟨hconn, ?_, heig⟩
  intro v
  convert hreg v

/-! ### Part 5: Complete bipartite graph K_{p+1, p+1} -/

lemma completeBipartiteGraph_example (p : ℕ) [Fact p.Prime] :
    OMA.S_mo_512924.Ramanujan p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) ∧
      OMA.S_mo_512924.nullity p (completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))) = 2 * p := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let G := completeBipartiteGraph (Fin (p + 1)) (Fin (p + 1))
  let z0 : Fin (p + 1) := ⟨0, by omega⟩
  have hconn : G.Connected :=
    { preconnected := by
        rintro (i | i) (j | j)
        · exact (SimpleGraph.Adj.reachable (show G.Adj (Sum.inl i) (Sum.inr z0) from Or.inl ⟨rfl, rfl⟩)).trans
            (SimpleGraph.Adj.reachable (show G.Adj (Sum.inr z0) (Sum.inl j) from Or.inr ⟨rfl, rfl⟩))
        · exact SimpleGraph.Adj.reachable (show G.Adj (Sum.inl i) (Sum.inr j) from Or.inl ⟨rfl, rfl⟩)
        · exact SimpleGraph.Adj.reachable (show G.Adj (Sum.inr i) (Sum.inl j) from Or.inr ⟨rfl, rfl⟩)
        · exact (SimpleGraph.Adj.reachable (show G.Adj (Sum.inr i) (Sum.inl z0) from Or.inr ⟨rfl, rfl⟩)).trans
            (SimpleGraph.Adj.reachable (show G.Adj (Sum.inl z0) (Sum.inr j) from Or.inl ⟨rfl, rfl⟩))
      nonempty := ⟨Sum.inl z0⟩ }
  have hreg : G.IsRegularOfDegree (p + 1) := by
    rintro (i | j)
    · have hnb : G.neighborFinset (Sum.inl i) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (a | b)
        · rw [SimpleGraph.mem_neighborFinset]; simp [G, completeBipartiteGraph]
        · rw [SimpleGraph.mem_neighborFinset]; simp [G, completeBipartiteGraph]
      rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hnb : G.neighborFinset (Sum.inr j) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (a | b)
        · rw [SimpleGraph.mem_neighborFinset]; simp [G, completeBipartiteGraph]
        · rw [SimpleGraph.mem_neighborFinset]; simp [G, completeBipartiteGraph]
      rw [SimpleGraph.degree, hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hadj_inl : ∀ (K : Type) [Field K] (x : Fin (p + 1) ⊕ Fin (p + 1) → K) (i : Fin (p + 1)),
      OMA.S_mo_512924.adjacency K G x (Sum.inl i) = ∑ j : Fin (p + 1), x (Sum.inr j) := by
    intro K _ x i
    rw [adjacency_apply, Fintype.sum_sum_type]
    have hL : (∑ a : Fin (p + 1), (if G.Adj (Sum.inl i) (Sum.inl a) then (1 : K) else 0) * x (Sum.inl a)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [G, completeBipartiteGraph]
    have hR : (∑ b : Fin (p + 1), (if G.Adj (Sum.inl i) (Sum.inr b) then (1 : K) else 0) * x (Sum.inr b)) =
        ∑ b : Fin (p + 1), x (Sum.inr b) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [G, completeBipartiteGraph]
    rw [hL, hR, zero_add]
  have hadj_inr : ∀ (K : Type) [Field K] (x : Fin (p + 1) ⊕ Fin (p + 1) → K) (j : Fin (p + 1)),
      OMA.S_mo_512924.adjacency K G x (Sum.inr j) = ∑ i : Fin (p + 1), x (Sum.inl i) := by
    intro K _ x j
    rw [adjacency_apply, Fintype.sum_sum_type]
    have hL : (∑ a : Fin (p + 1), (if G.Adj (Sum.inr j) (Sum.inl a) then (1 : K) else 0) * x (Sum.inl a)) =
        ∑ a : Fin (p + 1), x (Sum.inl a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [G, completeBipartiteGraph]
    have hR : (∑ b : Fin (p + 1), (if G.Adj (Sum.inr j) (Sum.inr b) then (1 : K) else 0) * x (Sum.inr b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [G, completeBipartiteGraph]
    rw [hL, hR, add_zero]
  have heig : ∀ μ : ℝ, (OMA.S_mo_512924.adjacency ℝ G).HasEigenvalue μ →
      |μ| = (p : ℝ) + 1 ∨ |μ| ≤ 2 * Real.sqrt p := by
    intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hxv : OMA.S_mo_512924.adjacency ℝ G x = μ • x := hx.apply_eq_smul
    have hxne : x ≠ 0 := hx.2
    by_cases hμ0 : μ = 0
    · right
      rw [hμ0, abs_zero]
      positivity
    · left
      set SL : ℝ := ∑ i : Fin (p + 1), x (Sum.inl i)
      set SR : ℝ := ∑ j : Fin (p + 1), x (Sum.inr j)
      have hL : ∀ i : Fin (p + 1), SR = μ * x (Sum.inl i) := by
        intro i
        have := congrFun hxv (Sum.inl i)
        simpa [hadj_inl ℝ x i, SR] using this
      have hR : ∀ j : Fin (p + 1), SL = μ * x (Sum.inr j) := by
        intro j
        have := congrFun hxv (Sum.inr j)
        simpa [hadj_inr ℝ x j, SL] using this
      have hsumL : ((p : ℝ) + 1) * SR = μ * SL := by
        have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hL i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum] at h
        push_cast at h
        exact h
      have hsumR : ((p : ℝ) + 1) * SL = μ * SR := by
        have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hR j)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum] at h
        push_cast at h
        exact h
      have hnotboth : SL ≠ 0 ∨ SR ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hxne
        ext (i | j)
        · have := hL i; rw [hboth.2] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hμ0
        · have := hR j; rw [hboth.1] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hμ0
      have hsq : μ ^ 2 = ((p : ℝ) + 1) ^ 2 := by
        rcases hnotboth with hSL | hSR
        · have hmul : μ ^ 2 * SL = ((p : ℝ) + 1) ^ 2 * SL := by
            calc μ ^ 2 * SL = μ * (μ * SL) := by ring
              _ = μ * (((p : ℝ) + 1) * SR) := by rw [← hsumL]
              _ = ((p : ℝ) + 1) * (μ * SR) := by ring
              _ = ((p : ℝ) + 1) * (((p : ℝ) + 1) * SL) := by rw [← hsumR]
              _ = ((p : ℝ) + 1) ^ 2 * SL := by ring
          exact mul_right_cancel₀ hSL hmul
        · have hmul : μ ^ 2 * SR = ((p : ℝ) + 1) ^ 2 * SR := by
            calc μ ^ 2 * SR = μ * (μ * SR) := by ring
              _ = μ * (((p : ℝ) + 1) * SL) := by rw [← hsumR]
              _ = ((p : ℝ) + 1) * (μ * SL) := by ring
              _ = ((p : ℝ) + 1) * (((p : ℝ) + 1) * SR) := by rw [← hsumL]
              _ = ((p : ℝ) + 1) ^ 2 * SR := by ring
          exact mul_right_cancel₀ hSR hmul
      have habs := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at habs
      exact habs
  have hnull : OMA.S_mo_512924.nullity p G = 2 * p := by
    let Φ : (Fin (p + 1) ⊕ Fin (p + 1) → ZMod p) →ₗ[ZMod p] (ZMod p × ZMod p) :=
      { toFun := fun x => (∑ i : Fin (p + 1), x (Sum.inl i), ∑ j : Fin (p + 1), x (Sum.inr j))
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [← Finset.mul_sum] }
    have hker_eq : LinearMap.ker (OMA.S_mo_512924.adjacency (ZMod p) G) = LinearMap.ker Φ := by
      ext x
      simp only [LinearMap.mem_ker, Φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
      constructor
      · intro hx
        have h1 := congrFun hx (Sum.inr z0)
        have h2 := congrFun hx (Sum.inl z0)
        rw [hadj_inr (ZMod p) x z0] at h1
        rw [hadj_inl (ZMod p) x z0] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hL, hR⟩
        ext (i | j)
        · rw [hadj_inl (ZMod p) x i]; exact hR
        · rw [hadj_inr (ZMod p) x j]; exact hL
    have hsurj : Function.Surjective Φ := by
      intro ⟨a, b⟩
      refine ⟨fun s => match s with
        | Sum.inl i => if i = z0 then a else 0
        | Sum.inr j => if j = z0 then b else 0, ?_⟩
      simp [Φ]
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : Module.finrank (ZMod p) (LinearMap.range Φ) = 2 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
        Module.finrank_self]
    have hdom : Module.finrank (ZMod p) (Fin (p + 1) ⊕ Fin (p + 1) → ZMod p) = 2 * (p + 1) := by
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
      ring
    rw [OMA.S_mo_512924.nullity, hker_eq]
    omega
  refine ⟨?_, hnull⟩
  unfold OMA.S_mo_512924.Ramanujan
  refine ⟨hconn, ?_, heig⟩
  intro v
  convert hreg v

end MO512924Proof

theorem OMA.solution : type_of% @OMA.S_mo_512924.main := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ G hRam
    classical
    exact MO512924Proof.exact_nullity_bound p G hRam.1 hRam.2.1
  · exact MO512924Proof.asymptotic_bound p
  · exact MO512924Proof.completeGraph_example p
  · exact MO512924Proof.completeBipartiteGraph_example p
