import OMAStatements.S_mo_432230
import Mathlib

/-!
# Proof of `OMA.S_mo_432230.main`

For every finite tree `G`, we prove `caterpillarDistance G = weightedPathFormula G` by showing:
1. For any simple path `p` in `G`, `G.induce (spineNeighborhood p)` is an induced caterpillar
   tree (`IsCaterpillarSet`), and by acyclicity its cardinality equals `pathWeight G p.support.toFinset`.
2. Both `caterpillarDistance` and `weightedPathFormula` are invariant under graph relabelling,
   and on each `Equiv.Perm (Fin n)`-orbit `t : FreeTree n`, the sum of `automorphisms T` equals
   `|Equiv.Perm (Fin n)| > 0`, cancelling the orbit weights in both `freeMean` and `weightedMean`.
-/

namespace OMA.P_mo_432230

open OMA.S_mo_432230 SimpleGraph MulAction

private lemma path_map_isPath {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (p.map φ.toHom).IsPath := by
  rw [SimpleGraph.Walk.isPath_def] at hp ⊢
  rw [SimpleGraph.Walk.support_map]
  exact hp.map φ.injective

private lemma pathWeight_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (s : Finset V) :
    pathWeight H (s.map φ.toEquiv.toEmbedding) = pathWeight G s := by
  classical
  unfold pathWeight
  have hsum : ∑ w ∈ s.map φ.toEquiv.toEmbedding, H.degree w = ∑ v ∈ s, G.degree v := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact φ.degree_eq v
  rw [hsum, Finset.card_map]

private lemma weightedPathFormula_iso_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    weightedPathFormula H ≤ weightedPathFormula G + (Fintype.card W - Fintype.card V) := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  rw [hcard, Nat.sub_self, add_zero]
  unfold weightedPathFormula
  rw [hcard]
  refine Nat.sub_le_sub_left ?_ _
  refine Finset.sup_le fun s hs => ?_
  rw [Finset.mem_filter] at hs
  rcases hs.2 with ⟨a, b, p, hp, rfl⟩
  let q := p.map φ.toHom
  have hq : q.IsPath := path_map_isPath φ hp
  have hsupp : q.support.toFinset = p.support.toFinset.map φ.toEquiv.toEmbedding := by
    ext w
    simp only [q, SimpleGraph.Walk.support_map, List.mem_toFinset, List.mem_map,
      Finset.mem_map, Equiv.coe_toEmbedding]
    rfl
  have hmem : q.support.toFinset ∈ (Finset.univ : Finset (Finset W)).filter (fun s' =>
      ∃ (a' b' : W) (p' : H.Walk a' b'), p'.IsPath ∧ s' = p'.support.toFinset) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, φ a, φ b, q, hq, rfl⟩
  calc
    pathWeight G p.support.toFinset = pathWeight H q.support.toFinset := by
      rw [hsupp, pathWeight_iso φ]
    _ ≤ ((Finset.univ : Finset (Finset W)).filter (fun s' =>
          ∃ (a' b' : W) (p' : H.Walk a' b'), p'.IsPath ∧ s' = p'.support.toFinset)).sup
          (pathWeight H) := Finset.le_sup hmem

private lemma weightedPathFormula_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    weightedPathFormula G = weightedPathFormula H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have h1 := weightedPathFormula_iso_le φ
  have h2 := weightedPathFormula_iso_le φ.symm
  omega

private lemma subpath_of_isPath {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support ⊆ p.support := by
  induction p generalizing u v with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu hv
    subst hu; subst hv
    exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  | @cons x y z hxy rest ih =>
    have hrest : rest.IsPath := hp.of_cons
    have hx_not : x ∉ rest.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu hv
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
    · obtain ⟨q, hq, hqsub⟩ := ih hrest (SimpleGraph.Walk.start_mem_support rest) hv'
      refine ⟨.cons hxy q, SimpleGraph.Walk.IsPath.cons hq (fun hx => hx_not (hqsub hx)), ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
      rcases hw with rfl | hw'
      · exact Or.inl rfl
      · exact Or.inr (hqsub hw')
    · obtain ⟨q, hq, hqsub⟩ := ih hrest (SimpleGraph.Walk.start_mem_support rest) hu'
      have hqfull : (SimpleGraph.Walk.cons hxy q).IsPath :=
        SimpleGraph.Walk.IsPath.cons hq (fun hx => hx_not (hqsub hx))
      refine ⟨(SimpleGraph.Walk.cons hxy q).reverse, hqfull.reverse, ?_⟩
      intro w hw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_cons,
        List.mem_cons] at hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      rcases hw with rfl | hw'
      · exact Or.inl rfl
      · exact Or.inr (hqsub hw')
    · obtain ⟨q, hq, hqsub⟩ := ih hrest hu' hv'
      exact ⟨q, hq, fun w hw => List.mem_cons_of_mem x (hqsub hw)⟩

private def liftWalk {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (w : G.Walk a b), (∀ v ∈ w.support, v ∈ S) →
      (ha : a ∈ S) → (hb : b ∈ S) → (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, ha, hb =>
    have heq : (⟨_, ha⟩ : S) = ⟨_, hb⟩ := Subtype.ext rfl
    heq ▸ .nil
  | a, b, .cons (v := c) hac rest, hw, ha, hb =>
    have hc : c ∈ S := hw c (by simp)
    have hadj : (G.induce S).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
    .cons hadj (liftWalk S rest (fun v hv => hw v (by simp [hv])) hc hb)

private lemma induce_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) (S : Set V) :
    (G.induce S).IsAcyclic := by
  intro x c hc
  exact hG (c.map (SimpleGraph.Embedding.induce S).toHom) (hc.map Subtype.val_injective)

private lemma spineNeighborhood_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (G.induce (spineNeighborhood p : Set V)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff]
  refine ⟨?_, induce_isAcyclic hG.isAcyclic _⟩
  have ha : a ∈ (spineNeighborhood p : Set V) := by
    rw [Finset.mem_coe, spineNeighborhood, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Or.inl (SimpleGraph.Walk.start_mem_support _)⟩
  have hreach : ∀ x : (spineNeighborhood p : Set V),
      Nonempty ((G.induce (spineNeighborhood p : Set V)).Walk ⟨a, ha⟩ x) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ spineNeighborhood p := hx
    rw [spineNeighborhood, Finset.mem_filter] at hx'
    rcases hx'.2 with hsup | ⟨u, hu, hux⟩
    · obtain ⟨q, _, hqsub⟩ := subpath_of_isPath p hp (SimpleGraph.Walk.start_mem_support _) hsup
      refine ⟨liftWalk _ q (fun v hv => ?_) ha hx⟩
      rw [Finset.mem_coe, spineNeighborhood, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl (hqsub hv)⟩
    · have hu_mem : u ∈ (spineNeighborhood p : Set V) := by
        rw [Finset.mem_coe, spineNeighborhood, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl hu⟩
      obtain ⟨q, _, hqsub⟩ := subpath_of_isPath p hp (SimpleGraph.Walk.start_mem_support _) hu
      have q1 := liftWalk (spineNeighborhood p : Set V) q (fun v hv => by
        rw [Finset.mem_coe, spineNeighborhood, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Or.inl (hqsub hv)⟩) ha hu_mem
      have hadj : (G.induce (spineNeighborhood p : Set V)).Adj ⟨u, hu_mem⟩ ⟨x, hx⟩ := hux
      exact ⟨q1.concat hadj⟩
  exact { preconnected := fun x y => by
            obtain ⟨wx⟩ := hreach x
            obtain ⟨wy⟩ := hreach y
            exact ⟨wx.reverse.append wy⟩
          nonempty := ⟨⟨a, ha⟩⟩ }

open Classical in
private lemma disjoint_neighbors_off_path {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    ((p.support.toFinset : Set V)).PairwiseDisjoint
      (fun u => (G.neighborFinset u).filter (· ∉ p.support.toFinset)) := by
  intro u₁ hu₁ u₂ hu₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Finset.mem_filter, mem_neighborFinset] at hv₁ hv₂
  have hu₁' : u₁ ∈ p.support := List.mem_toFinset.mp hu₁
  have hu₂' : u₂ ∈ p.support := List.mem_toFinset.mp hu₂
  have hv_not : v ∉ p.support := fun h => hv₁.2 (List.mem_toFinset.mpr h)
  obtain ⟨q, hq, hqsub⟩ := subpath_of_isPath p hp hu₁' hu₂'
  have hvu₁ : v ≠ u₁ := fun h => hv_not (h ▸ hu₁')
  have hvu₂ : v ≠ u₂ := fun h => hv_not (h ▸ hu₂')
  let q' : G.Walk u₁ u₂ := .cons hv₁.1 (.cons hv₂.1.symm .nil)
  have hq' : q'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [q', hne, hvu₁.symm, hvu₂]
  have heq : q = q' :=
    congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u₁ u₂).elim ⟨q, hq⟩ ⟨q', hq'⟩)
  have hvq' : v ∈ q'.support := by simp [q']
  rw [← heq] at hvq'
  exact hv_not (hqsub hvq')

open Classical in
private lemma card_spineNeighborhood_eq_pathWeight {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (spineNeighborhood p).card = pathWeight G p.support.toFinset := by
  let s := p.support.toFinset
  have hs_sub : s ⊆ spineNeighborhood p := by
    intro v hv
    rw [spineNeighborhood, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Or.inl (List.mem_toFinset.mp hv)⟩
  have hsplit : (spineNeighborhood p).card = s.card + (spineNeighborhood p \ s).card := by
    have := Finset.card_sdiff_add_card_eq_card hs_sub
    omega
  have hoff_eq : spineNeighborhood p \ s = s.biUnion (fun u => (G.neighborFinset u).filter (· ∉ s)) := by
    ext v
    simp only [Finset.mem_sdiff, spineNeighborhood, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_biUnion, mem_neighborFinset, s, List.mem_toFinset]
    constructor
    · rintro ⟨hsup | ⟨u, hu, huv⟩, hvnot⟩
      · exact False.elim (hvnot hsup)
      · exact ⟨u, hu, huv, hvnot⟩
    · rintro ⟨u, hu, huv, hvnot⟩
      exact ⟨Or.inr ⟨u, hu, huv⟩, hvnot⟩
  have hoff_card : (spineNeighborhood p \ s).card =
      ∑ u ∈ s, ((G.neighborFinset u).filter (· ∉ s)).card := by
    rw [hoff_eq, Finset.card_biUnion (disjoint_neighbors_off_path hG hp)]
  let H := G.induce (s : Set V)
  have hs_nonempty : (s : Set V).Nonempty :=
    ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)⟩
  have hH_conn : H.Connected :=
    { preconnected := fun x y => by
        obtain ⟨q, _, hqsub⟩ := subpath_of_isPath p hp
          (List.mem_toFinset.mp x.2) (List.mem_toFinset.mp y.2)
        exact ⟨liftWalk (s : Set V) q (fun v hv => List.mem_toFinset.mpr (hqsub hv)) x.2 y.2⟩
      nonempty := ⟨⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩⟩ }
  have hH_tree : H.IsTree := by
    rw [SimpleGraph.isTree_iff]
    exact ⟨hH_conn, induce_isAcyclic hG.isAcyclic _⟩
  have hH_edges : H.edgeFinset.card + 1 = s.card := by
    simpa [Fintype.card_coe] using hH_tree.card_edgeFinset
  have hH_deg : ∑ u : s, H.degree u = 2 * (s.card - 1) := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
    omega
  have hdeg_in : ∑ u ∈ s, ((G.neighborFinset u).filter (· ∈ s)).card = ∑ u : s, H.degree u := by
    rw [← Finset.sum_coe_sort s (fun u => ((G.neighborFinset u).filter (· ∈ s)).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcard : H.degree u = ((G.neighborFinset u.1).filter (· ∈ s)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw
        rw [Finset.mem_filter, mem_neighborFinset]
        exact ⟨hw, w.2⟩
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
      · intro v hv
        rw [Finset.mem_filter, mem_neighborFinset] at hv
        refine ⟨⟨v, hv.2⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        exact hv.1
    exact hcard.symm
  have hdeg_sum : ∑ u ∈ s, G.degree u =
      (∑ u ∈ s, ((G.neighborFinset u).filter (· ∈ s)).card) +
      (∑ u ∈ s, ((G.neighborFinset u).filter (· ∉ s)).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hscard_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)⟩
  unfold pathWeight
  change (spineNeighborhood p).card = (2 + ∑ v ∈ s, G.degree v) - s.card
  omega

private lemma caterpillarDistance_eq_weightedPathFormula {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    caterpillarDistance G = weightedPathFormula G := by
  classical
  unfold caterpillarDistance weightedPathFormula
  congr 1
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun s hs => ?_
    rw [Finset.mem_filter] at hs
    rcases hs.2 with ⟨_, a, b, p, hp, _, hsub⟩
    have hle1 : s.card ≤ (spineNeighborhood p).card := Finset.card_le_card hsub
    have hmem : p.support.toFinset ∈ (Finset.univ : Finset (Finset V)).filter (fun s' =>
        ∃ (a' b' : V) (p' : G.Walk a' b'), p'.IsPath ∧ s' = p'.support.toFinset) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, a, b, p, hp, rfl⟩
    calc
      s.card ≤ (spineNeighborhood p).card := hle1
      _ = pathWeight G p.support.toFinset := card_spineNeighborhood_eq_pathWeight hG hp
      _ ≤ _ := Finset.le_sup hmem
  · refine Finset.sup_le fun s hs => ?_
    rw [Finset.mem_filter] at hs
    rcases hs.2 with ⟨a, b, p, hp, rfl⟩
    have hcat : IsCaterpillarSet G (spineNeighborhood p) := by
      refine ⟨spineNeighborhood_isTree hG hp, a, b, p, hp, fun v hv => ?_, Finset.Subset.rfl⟩
      rw [spineNeighborhood, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inl hv⟩
    have hmem : spineNeighborhood p ∈ (Finset.univ : Finset (Finset V)).filter (IsCaterpillarSet G) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcat⟩
    calc
      pathWeight G p.support.toFinset = (spineNeighborhood p).card :=
        (card_spineNeighborhood_eq_pathWeight hG hp).symm
      _ ≤ _ := Finset.le_sup hmem

private def relabel_iso {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    (σ • T).val ≃g T.val :=
  SimpleGraph.Iso.comap σ.symm T.val

private lemma weightedPathFormula_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    weightedPathFormula (σ • T).val = weightedPathFormula T.val :=
  weightedPathFormula_iso (relabel_iso σ T)

private lemma deletion_mk {n : ℕ} (T : LabelledTree n) :
    deletion (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T) =
      weightedPathFormula T.val := by
  let q := Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T
  have heq : Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) q.out = q :=
    Quotient.out_eq q
  have horb : (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) q.out T :=
    Quotient.exact heq
  rcases horb with ⟨σ, hσ⟩
  unfold deletion
  rw [caterpillarDistance_eq_weightedPathFormula q.out.property, ← hσ, weightedPathFormula_smul]

private lemma automorphisms_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    automorphisms (σ • T) = automorphisms T := by
  unfold automorphisms
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨τ, hτ⟩ => ⟨σ⁻¹ * τ * σ, ?_⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨σ * τ * σ⁻¹, ?_⟩
      left_inv := fun ⟨τ, _⟩ => Subtype.ext (by group)
      right_inv := fun ⟨τ, _⟩ => Subtype.ext (by group) }
  · rw [MulAction.mem_stabilizer_iff] at hτ ⊢
    rw [mul_smul, mul_smul, hτ, ← mul_smul, inv_mul_cancel, one_smul]
  · rw [MulAction.mem_stabilizer_iff] at hτ ⊢
    rw [mul_smul, mul_smul, ← mul_smul σ⁻¹ σ T, inv_mul_cancel, one_smul, hτ]

open Classical in
private lemma sum_automorphisms_orbit {n : ℕ} [Fintype (LabelledTree n)] (t : FreeTree n) :
    ∑ T ∈ (Finset.univ : Finset (LabelledTree n)).filter
      (fun T => Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T = t),
      automorphisms T = Fintype.card (Equiv.Perm (Fin n)) := by
  let orbSet := ((Finset.univ : Finset (LabelledTree n)).filter
    (fun T => Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T = t))
  have hconst : ∀ T ∈ orbSet, automorphisms T = automorphisms t.out := by
    intro T hT
    rw [Finset.mem_filter] at hT
    have heq : Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T =
        Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) t.out := by
      rw [hT.2, Quotient.out_eq]
    rcases Quotient.exact heq with ⟨σ, rfl⟩
    exact automorphisms_smul σ t.out
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have horb_card : orbSet.card = Nat.card (MulAction.orbit (Equiv.Perm (Fin n)) t.out) := by
    rw [← Fintype.card_coe orbSet, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨T, hT⟩ => ⟨T, ?_⟩
        invFun := fun ⟨T, hT⟩ => ⟨T, ?_⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }
    · rw [Finset.mem_filter] at hT
      have heq : Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T =
          Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) t.out := by
        rw [hT.2, Quotient.out_eq]
      exact Quotient.exact heq
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (Quotient.sound hT).trans (Quotient.out_eq t)
  rw [horb_card, automorphisms]
  simp only [Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) t.out

end OMA.P_mo_432230

/-- Complete proof of `OMA.S_mo_432230.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  classical
  open OMA.S_mo_432230 OMA.P_mo_432230 SimpleGraph MulAction in
  intro n _ positiveOnly
  let _ : Fintype (FreeTree n) := Fintype.ofFinite _
  let _ : Fintype (LabelledTree n) := Fintype.ofFinite _
  let qmap : LabelledTree n → FreeTree n :=
    Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n))
  let eligFree := (Finset.univ : Finset (FreeTree n)).filter
    fun t => positiveOnly = false ∨ 0 < deletion t
  let eligLab := (Finset.univ : Finset (LabelledTree n)).filter
    fun T => positiveOnly = false ∨ 0 < weightedPathFormula T.val
  let orb (t : FreeTree n) : Finset (LabelledTree n) :=
    (Finset.univ : Finset (LabelledTree n)).filter fun T => qmap T = t
  have helig : eligLab = eligFree.biUnion orb := by
    ext T
    simp only [eligLab, eligFree, orb, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, ← deletion_mk T]
    constructor
    · intro h
      exact ⟨qmap T, h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
  have hdisj : (eligFree : Set (FreeTree n)).PairwiseDisjoint orb := by
    intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  let C : ℚ := (Fintype.card (Equiv.Perm (Fin n)) : ℚ)
  have hC : C ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnum : ∑ T ∈ eligLab, (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ) =
      C * ∑ t ∈ eligFree, (deletion t : ℚ) := by
    rw [helig, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hwt : ∀ T ∈ orb t,
        (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ) =
          (automorphisms T : ℚ) * (deletion t : ℚ) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      rw [← hT.2, deletion_mk T]
    rw [Finset.sum_congr rfl hwt, ← Finset.sum_mul]
    have hsum_nat : ∑ T ∈ orb t, automorphisms T = Fintype.card (Equiv.Perm (Fin n)) := by
      convert sum_automorphisms_orbit t
    have hsum_q : ∑ T ∈ orb t, (automorphisms T : ℚ) = C := by
      dsimp only [C]
      exact_mod_cast hsum_nat
    rw [hsum_q]
  have hden : ∑ T ∈ eligLab, (automorphisms T : ℚ) = C * (eligFree.card : ℚ) := by
    rw [helig, Finset.sum_biUnion hdisj]
    have hinner : ∑ t ∈ eligFree, ∑ T ∈ orb t, (automorphisms T : ℚ) = ∑ _t ∈ eligFree, C := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hsum_nat : ∑ T ∈ orb t, automorphisms T = Fintype.card (Equiv.Perm (Fin n)) := by
        convert sum_automorphisms_orbit t
      dsimp only [C]
      exact_mod_cast hsum_nat
    rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  change (∑ t ∈ eligFree, (deletion t : ℚ)) / (eligFree.card : ℚ) =
      (∑ T ∈ eligLab, (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ)) /
        (∑ T ∈ eligLab, (automorphisms T : ℚ))
  rw [hnum, hden]
  exact (mul_div_mul_left _ _ hC).symm
