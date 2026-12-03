import OMAStatements.S_mo_432230
import Mathlib

open SimpleGraph Finset MulAction
open scoped BigOperators

namespace OMA.X_mo_432230

open OMA.S_mo_432230

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
variable {a b : V} {p : G.Walk a b}

lemma mem_neighborhood {v : V} :
    v ∈ spineNeighborhood p ↔ v ∈ p.support ∨ ∃ u ∈ p.support, G.Adj u v := by
  classical
  simp [spineNeighborhood]

lemma reachable_in_support [DecidableEq V] {s : Finset V}
    (hs : ∀ v ∈ p.support, v ∈ s) {u : V} (hu : u ∈ p.support) :
    (G.induce (s : Set V)).Reachable ⟨a, hs a p.start_mem_support⟩ ⟨u, hs u hu⟩ := by
  exact ((p.takeUntil u hu).induce (s : Set V) fun w hw =>
    hs w (p.support_takeUntil_subset_support hu hw)).reachable

lemma support_tree [DecidableEq V] (hG : G.IsTree) (p : G.Walk a b) :
    (G.induce (p.support.toFinset : Set V)).IsTree := by
  classical
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ?_, hG.isAcyclic.induce _⟩
  have hs : ∀ v ∈ p.support, v ∈ p.support.toFinset := fun v hv => List.mem_toFinset.mpr hv
  exact ⟨⟨a, hs a p.start_mem_support⟩, fun ⟨u, hu⟩ =>
    reachable_in_support hs (List.mem_toFinset.mp hu)⟩

lemma neighborhood_caterpillar (hG : G.IsTree) (hp : p.IsPath) :
    IsCaterpillarSet G (spineNeighborhood p) := by
  classical
  have hs : ∀ v ∈ p.support, v ∈ spineNeighborhood p :=
    fun _ hv => mem_neighborhood.mpr (Or.inl hv)
  refine ⟨⟨(connected_iff_exists_forall_reachable _).mpr ?_, hG.isAcyclic.induce _⟩,
    a, b, p, hp, hs, Subset.rfl⟩
  refine ⟨⟨a, hs a p.start_mem_support⟩, fun ⟨v, hv⟩ => ?_⟩
  rcases mem_neighborhood.mp hv with hv' | ⟨u, hu, huv⟩
  · exact reachable_in_support hs hv'
  · have he : (G.induce (spineNeighborhood p : Set V)).Adj ⟨u, hs u hu⟩ ⟨v, hv⟩ := huv
    exact (reachable_in_support hs hu).trans he.reachable

lemma distance_eq_path (hG : G.IsTree) : caterpillarDistance G = pathFormula G := by
  classical
  unfold caterpillarDistance pathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro s hs
    obtain ⟨_, a, b, p, hp, _, hsub⟩ := (mem_filter.mp hs).2
    exact (card_le_card hsub).trans (le_sup (f := card) (mem_filter.mpr
      ⟨mem_univ _, a, b, p, hp, rfl⟩))
  · apply Finset.sup_le_iff.mpr
    intro s hs
    obtain ⟨a, b, p, hp, rfl⟩ := (mem_filter.mp hs).2
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, neighborhood_caterpillar hG hp⟩)

lemma external_neighbor_unique (hG : G.IsTree) [DecidableEq V] {u w v : V}
    (hu : u ∈ p.support.toFinset) (hw : w ∈ p.support.toFinset)
    (hv : v ∉ p.support.toFinset) (huv : G.Adj u v) (hwv : G.Adj w v) : u = w := by
  by_contra hne
  let s := p.support.toFinset
  let e := Embedding.induce (s : Set V) (G := G)
  let r := ((support_tree hG p).connected ⟨u, hu⟩ ⟨w, hw⟩).some.toPath
  let q : G.Walk u w := (r : (G.induce (s : Set V)).Walk ⟨u, hu⟩ ⟨w, hw⟩).map e.toHom
  have hq : q.IsPath := r.isPath.map e.injective
  have hw' : w ∉ huv.toWalk.support := by
    simp [Adj.toWalk, Ne.symm hne, hwv.ne]
  have h := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq huv.isPath_toWalk hwv hw'
  change v ∈ q.support at h
  have hmap : q.support = r.val.support.map e.toHom := Walk.support_map e.toHom r.val
  rw [hmap, List.mem_map] at h
  obtain ⟨x, _, hx⟩ := h
  exact hv (show v ∈ s from hx ▸ x.property)

lemma degree_internal [DecidableEq V] [DecidableRel G.Adj] (s : Finset V) (v : (s : Set V)) :
    (G.induce (s : Set V)).degree v = (G.neighborFinset v ∩ s).card := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (G := G) v)
  rw [Finset.card_map, Finset.toFinset_coe] at h
  simp only [card_neighborFinset_eq_degree] at h
  convert h using 1
  have hproof (F F' : Fintype ((G.induce (s : Set V)).neighborSet v)) :
      @SimpleGraph.degree _ _ v F = @SimpleGraph.degree _ _ v F' := by
    rw [Subsingleton.elim F F']
  exact hproof _ _

lemma weight_eq_neighborhood [DecidableEq V] (hG : G.IsTree) (p : G.Walk a b) :
    pathWeight G p.support.toFinset = (spineNeighborhood p).card := by
  classical
  let s := p.support.toFinset
  let H := spineNeighborhood p
  let d := fun u => G.neighborFinset u \ s
  have hsub : s ⊆ H := fun v hv => mem_neighborhood.mpr (Or.inl (List.mem_toFinset.mp hv))
  have hext : s.biUnion d = H \ s := by
    ext v
    simp only [mem_biUnion, d, mem_sdiff, mem_neighborFinset, H, mem_neighborhood]
    constructor
    · rintro ⟨u, hu, huv, hv⟩
      exact ⟨Or.inr ⟨u, List.mem_toFinset.mp hu, huv⟩, hv⟩
    · rintro ⟨hv | ⟨u, hu, huv⟩, hs⟩
      · exact (hs (List.mem_toFinset.mpr hv)).elim
      · exact ⟨u, List.mem_toFinset.mpr hu, huv, hs⟩
  have hd : (s : Set V).PairwiseDisjoint d := by
    intro u hu w hw huw
    refine disjoint_left.mpr fun v h1 h2 => ?_
    exact huw (external_neighbor_unique hG hu hw (mem_sdiff.mp h1).2
      ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h1).1)
      ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h2).1))
  have he : ∑ u ∈ s, (d u).card = (H \ s).card := by
    rw [← card_biUnion hd, hext]
  let K := G.induce (s : Set V)
  have heK := (support_tree hG p).card_edgeFinset
  change K.edgeFinset.card + 1 = _ at heK
  rw [← Set.toFinset_card, Finset.toFinset_coe] at heK
  change K.edgeFinset.card + 1 = s.card at heK
  have hi : ∑ u ∈ s, (G.neighborFinset u ∩ s).card = 2 * K.edgeFinset.card := by
    rw [← K.sum_degrees_eq_twice_card_edges]
    rw [Finset.sum_subtype (p := fun u => u ∈ (s : Set V)) s (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro v _
    exact (degree_internal s v).symm
  have hsum : ∑ u ∈ s, G.degree u =
      (∑ u ∈ s, (d u).card) + ∑ u ∈ s, (G.neighborFinset u ∩ s).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    exact (card_sdiff_add_card_inter _ _).symm
  have hc := card_sdiff_add_card_eq_card hsub
  change (2 + ∑ v ∈ s, G.degree v) - s.card = H.card
  omega

lemma weight_eq_path (hG : G.IsTree) : weightedPathFormula G = pathFormula G := by
  classical
  unfold weightedPathFormula pathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro s hs
    obtain ⟨a, b, p, hp, rfl⟩ := (mem_filter.mp hs).2
    rw [weight_eq_neighborhood hG]
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, a, b, p, hp, rfl⟩)
  · apply Finset.sup_le_iff.mpr
    intro s hs
    obtain ⟨a, b, p, hp, rfl⟩ := (mem_filter.mp hs).2
    rw [← weight_eq_neighborhood hG]
    exact le_sup (f := pathWeight G) (mem_filter.mpr ⟨mem_univ _, a, b, p, hp, rfl⟩)

lemma neighborhood_map (e : G ≃g G') (p : G.Walk a b) :
    spineNeighborhood (p.map e.toHom) = (spineNeighborhood p).map e.toEquiv.toEmbedding := by
  classical
  ext v
  obtain ⟨u, rfl⟩ := e.surjective v
  simp only [mem_neighborhood, Walk.support_map, List.mem_map, mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨_, ⟨w, hw, rfl⟩, h⟩)
    · exact ⟨w, Or.inl hw, h⟩
    · exact ⟨u, Or.inr ⟨w, hw, e.map_adj_iff.mp h⟩, rfl⟩
  · rintro ⟨w, hw | ⟨t, ht, htw⟩, h⟩
    · exact Or.inl ⟨w, hw, h⟩
    · exact Or.inr ⟨e t, ⟨t, ht, rfl⟩, h ▸ e.toHom.map_adj htw⟩

open Classical in
lemma path_sup_le_of_iso (e : G ≃g G') :
    ((Finset.univ : Finset (Finset V)).filter fun s =>
      ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ s = spineNeighborhood p).sup card ≤
    ((Finset.univ : Finset (Finset V')).filter fun s =>
      ∃ (a b : V') (p : G'.Walk a b), p.IsPath ∧ s = spineNeighborhood p).sup card := by
  classical
  apply Finset.sup_le_iff.mpr
  intro s hs
  obtain ⟨a, b, p, hp, rfl⟩ := (mem_filter.mp hs).2
  have he : (p.map e.toHom).IsPath := hp.map (f := e.toHom) e.injective
  rw [← card_map (f := e.toEquiv.toEmbedding), ← neighborhood_map e]
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, e a, e b, p.map e.toHom, he, rfl⟩)

lemma path_iso (e : G ≃g G') : pathFormula G = pathFormula G' := by
  classical
  unfold pathFormula
  rw [Fintype.card_congr e.toEquiv,
    le_antisymm (path_sup_le_of_iso e) (path_sup_le_of_iso e.symm)]

end OMA.X_mo_432230

namespace OMA.X_mo_432230

open OMA.S_mo_432230

def treeClass {n : ℕ} (T : LabelledTree n) : FreeTree n := Quotient.mk _ T

lemma class_rel {n : ℕ} {T : LabelledTree n} {t : FreeTree n}
    (h : treeClass T = t) : orbitRel (Equiv.Perm (Fin n)) (LabelledTree n) T t.out := by
  apply Quotient.exact
  exact h.trans (Quotient.out_eq t).symm

lemma distance_class {n : ℕ} (T : LabelledTree n) :
    weightedPathFormula T.val = deletion (treeClass T) := by
  obtain ⟨σ, hσ⟩ := mem_orbit_iff.mp (class_rel (T := T) (t := treeClass T) rfl)
  rw [weight_eq_path T.property, deletion, distance_eq_path (treeClass T).out.property]
  have hiso := path_iso (Iso.comap σ.symm (treeClass T).out.val)
  change pathFormula (σ • (treeClass T).out).val = _ at hiso
  rwa [hσ] at hiso

lemma orbit_mass (n : ℕ) [Fintype (LabelledTree n)] [DecidableEq (FreeTree n)] (t : FreeTree n) :
    ∑ T : {T : LabelledTree n // treeClass T = t}, (automorphisms T.val : ℚ) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) := by
  classical
  let P := Equiv.Perm (Fin n)
  let r : {T : LabelledTree n // treeClass T = t} ≃ orbit P t.out :=
    Equiv.subtypeEquivRight fun T => by
      constructor
      · exact class_rel
      · intro h
        exact (Quotient.sound h).trans (Quotient.out_eq t)
  have hstab (T : {T : LabelledTree n // treeClass T = t}) :
      automorphisms T.val = automorphisms t.out :=
    Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel (class_rel T.property)).toEquiv
  simp_rw [hstab]
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_congr r]
  rw [← Nat.cast_mul]
  exact congrArg (fun k : ℕ => (k : ℚ)) <| by
    unfold automorphisms
    rw [← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup P t.out)

lemma weighted_sum (n : ℕ) [Fintype (LabelledTree n)] [Fintype (FreeTree n)]
    [DecidableEq (FreeTree n)] (f : FreeTree n → ℚ) :
    ∑ T : LabelledTree n, (automorphisms T : ℚ) * f (treeClass T) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) * ∑ t : FreeTree n, f t := by
  rw [← Fintype.sum_fiberwise treeClass, mul_sum]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ T : {T : LabelledTree n // treeClass T = t}, (automorphisms T.val : ℚ) * f t := by
      apply sum_congr rfl
      intro T _
      rw [T.property]
    _ = _ := by rw [← sum_mul, orbit_mass]

end OMA.X_mo_432230

open OMA.S_mo_432230 OMA.X_mo_432230

theorem OMA.solution : type_of% @OMA.S_mo_432230.main := by
  intro n _ positiveOnly
  classical
  let _ : Fintype (LabelledTree n) := Fintype.ofFinite _
  let _ : Fintype (FreeTree n) := Fintype.ofFinite _
  let e := fun t : FreeTree n => positiveOnly = false ∨ 0 < deletion t
  let f := fun t : FreeTree n => if e t then (deletion t : ℚ) else 0
  let g := fun t : FreeTree n => if e t then (1 : ℚ) else 0
  have hnum : ∑ T : LabelledTree n, (automorphisms T : ℚ) * f (treeClass T) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) *
      ∑ t ∈ (Finset.univ : Finset (FreeTree n)).filter e, (deletion t : ℚ) := by
    rw [weighted_sum]
    simp only [sum_filter, f]
  have hden : ∑ T : LabelledTree n, (automorphisms T : ℚ) * g (treeClass T) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) *
      ((Finset.univ : Finset (FreeTree n)).filter e).card := by
    rw [weighted_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [sum_filter, g, Nat.cast_one]
  have hc : (Nat.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  unfold freeMean weightedMean
  simp only [distance_class, sum_filter]
  have hn : ∑ T : LabelledTree n,
      (if e (treeClass T) then (automorphisms T : ℚ) * (deletion (treeClass T) : ℚ) else 0) =
        ∑ T : LabelledTree n, (automorphisms T : ℚ) * f (treeClass T) := by
    apply sum_congr rfl
    intro T _
    by_cases h : e (treeClass T) <;> simp [f, h]
  have hd : ∑ T : LabelledTree n, (if e (treeClass T) then (automorphisms T : ℚ) else 0) =
      ∑ T : LabelledTree n, (automorphisms T : ℚ) * g (treeClass T) := by
    apply sum_congr rfl
    intro T _
    by_cases h : e (treeClass T) <;> simp [g, h]
  change (∑ t : FreeTree n, f t) / ((Finset.univ : Finset (FreeTree n)).filter e).card =
    (∑ T : LabelledTree n, if e (treeClass T) then
      (automorphisms T : ℚ) * (deletion (treeClass T) : ℚ) else 0) /
    (∑ T : LabelledTree n, if e (treeClass T) then (automorphisms T : ℚ) else 0)
  rw [hn, hd, hnum, hden, mul_div_mul_left _ _ hc]
  simp only [sum_filter, f]
