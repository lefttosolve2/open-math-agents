import OMAStatements.S_mo_432230

namespace OMA.S_mo_432230.Proof

open SimpleGraph MulAction
open scoped Classical

section TreeCombinatorics

variable {V : Type*} [Fintype V]

private lemma mem_spineNeighborhood_iff {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) :
    v ∈ spineNeighborhood p ↔ v ∈ p.support ∨ ∃ u ∈ p.support, G.Adj u v := by
  simp [spineNeighborhood]

omit [Fintype V] in
private lemma walk_induce_reachable {G : SimpleGraph V} {s : Finset V} {a b : V}
    (p : G.Walk a b) (hs : ∀ v ∈ p.support, v ∈ s) :
    ∀ v (hv : v ∈ p.support),
      (G.induce (s : Set V)).Reachable ⟨a, hs a p.start_mem_support⟩ ⟨v, hs v hv⟩ := by
  induction p with
  | nil =>
    intro v hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact Reachable.refl _
  | @cons u w b h q ih =>
    intro v hv
    have hu : u ∈ s := hs u (by simp)
    have hw : w ∈ s := hs w (by simp)
    have hadj : (G.induce (s : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := h
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvq
    · exact Reachable.refl _
    · have hsq : ∀ x ∈ q.support, x ∈ s := fun x hx => hs x (by simp [hx])
      exact hadj.reachable.trans (ih hsq v hvq)

private lemma isCaterpillarSet_spineNeighborhood {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    IsCaterpillarSet G (spineNeighborhood p) := by
  refine ⟨⟨?_, ?_⟩, a, b, p, hp, ?_, Finset.Subset.refl _⟩
  · have ha : a ∈ spineNeighborhood p :=
      (mem_spineNeighborhood_iff p a).mpr (Or.inl p.start_mem_support)
    have hs : ∀ v ∈ p.support, v ∈ spineNeighborhood p := fun v hv =>
      (mem_spineNeighborhood_iff p v).mpr (Or.inl hv)
    have : Nonempty (spineNeighborhood p : Set V) := ⟨⟨a, ha⟩⟩
    refine ⟨fun x y => ?_⟩
    have hreach : ∀ z : (spineNeighborhood p : Set V),
        (G.induce (spineNeighborhood p : Set V)).Reachable ⟨a, ha⟩ z := by
      intro z
      have hz := (mem_spineNeighborhood_iff p z.1).mp z.2
      rcases hz with hzm | ⟨u, hu, huv⟩
      · exact walk_induce_reachable p hs z.1 hzm
      · have h1 := walk_induce_reachable p hs u hu
        have h2 : (G.induce (spineNeighborhood p : Set V)).Adj ⟨u, hs u hu⟩ z := huv
        exact h1.trans h2.reachable
    exact (hreach x).symm.trans (hreach y)
  · intro v c hc
    let emb := SimpleGraph.Embedding.induce (G := G) (spineNeighborhood p : Set V)
    have hmap := hc.map (f := emb.toHom) emb.injective
    exact hT.isAcyclic _ hmap
  · intro v hv
    exact (mem_spineNeighborhood_iff p v).mpr (Or.inl hv)

private lemma neighborFinset_inter_spineNeighborhood {G : SimpleGraph V} (hT : G.IsTree)
    {a c b : V} (h : G.Adj a c) (q : G.Walk c b) (hp : (Walk.cons h q).IsPath) :
    G.neighborFinset a ∩ spineNeighborhood q = {c} := by
  have hq : q.IsPath := hp.of_cons
  have ha_notin : a ∉ q.support := by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  ext w
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_spineNeighborhood_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨haw, hwq | ⟨u, huq, huw⟩⟩
    · by_contra hwc
      have p1 : (Walk.cons h (q.takeUntil w hwq)).IsPath := by
        rw [Walk.cons_isPath_iff]
        refine ⟨hq.takeUntil hwq, fun ha_in => ha_notin (Walk.support_takeUntil_subset_support q hwq ha_in)⟩
      have p2 : (Walk.cons haw Walk.nil).IsPath := by
        simp [Walk.cons_isPath_iff, haw.ne]
      have heq := (hT.existsUnique_path a w).unique p1 p2
      have hsup := congrArg Walk.support heq
      simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
      have htake : (q.takeUntil w hwq).support.head? = some c := by
        cases q.takeUntil w hwq <;> simp
      rw [hsup.2] at htake
      simp at htake
      exact hwc htake
    · by_contra hwc
      by_cases hwq : w ∈ q.support
      · have p1 : (Walk.cons h (q.takeUntil w hwq)).IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hq.takeUntil hwq, fun ha_in => ha_notin (Walk.support_takeUntil_subset_support q hwq ha_in)⟩
        have p2 : (Walk.cons haw Walk.nil).IsPath := by
          simp [Walk.cons_isPath_iff, haw.ne]
        have heq := (hT.existsUnique_path a w).unique p1 p2
        have hsup := congrArg Walk.support heq
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
        have htake : (q.takeUntil w hwq).support.head? = some c := by
          cases q.takeUntil w hwq <;> simp
        rw [hsup.2] at htake
        simp at htake
        exact hwc htake
      · have p1 : (Walk.cons h (q.takeUntil u huq)).IsPath := by
          rw [Walk.cons_isPath_iff]
          refine ⟨hq.takeUntil huq, fun ha_in => ha_notin (Walk.support_takeUntil_subset_support q huq ha_in)⟩
        have hau : a ≠ u := fun h' => ha_notin (h' ▸ huq)
        have p2 : (Walk.cons haw (Walk.cons huw.symm Walk.nil)).IsPath := by
          simp [Walk.cons_isPath_iff, haw.ne, huw.symm.ne, hau]
        have heq := (hT.existsUnique_path a u).unique p1 p2
        have hsup := congrArg Walk.support heq
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at hsup
        have htake : (q.takeUntil u huq).support.head? = some c := by
          cases q.takeUntil u huq <;> simp
        rw [hsup.2] at htake
        simp at htake
        exact hwc htake
  · rintro rfl
    exact ⟨h, Or.inl q.start_mem_support⟩

private lemma card_spineNeighborhood_add_card_support {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card + p.support.toFinset.card =
      2 + ∑ v ∈ p.support.toFinset, G.degree v := by
  induction p with
  | nil =>
    rename_i a
    have hsup : (Walk.nil (G := G) (u := a)).support.toFinset = {a} := by simp
    have hnb : spineNeighborhood (Walk.nil (G := G) (u := a)) = insert a (G.neighborFinset a) := by
      ext v
      simp [mem_spineNeighborhood_iff, SimpleGraph.mem_neighborFinset]
    have ha_not : a ∉ G.neighborFinset a := by simp
    rw [hsup, hnb, Finset.card_insert_of_notMem ha_not, Finset.card_singleton,
        Finset.sum_singleton, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  | @cons a c b h q ih =>
    have hq : q.IsPath := hp.of_cons
    have ha_notin : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ha_notin_fs : a ∉ q.support.toFinset := by simpa using ha_notin
    have hih := ih hq
    have hsup : (Walk.cons h q).support.toFinset = insert a q.support.toFinset := by
      ext v
      simp
    have hunion : spineNeighborhood (Walk.cons h q) =
        G.neighborFinset a ∪ spineNeighborhood q := by
      ext v
      simp only [mem_spineNeighborhood_iff, Finset.mem_union, SimpleGraph.mem_neighborFinset,
        Walk.support_cons, List.mem_cons]
      constructor
      · rintro ((rfl | hvq) | ⟨u, rfl | huq, huv⟩)
        · exact Or.inr (Or.inr ⟨c, q.start_mem_support, h.symm⟩)
        · exact Or.inr (Or.inl hvq)
        · exact Or.inl huv
        · exact Or.inr (Or.inr ⟨u, huq, huv⟩)
      · rintro (hav | (hvq | ⟨u, huq, huv⟩))
        · exact Or.inr ⟨a, Or.inl rfl, hav⟩
        · exact Or.inl (Or.inr hvq)
        · exact Or.inr ⟨u, Or.inr huq, huv⟩
    have hinter := neighborFinset_inter_spineNeighborhood hT h q hp
    have hcard_u := Finset.card_union_add_card_inter (G.neighborFinset a) (spineNeighborhood q)
    rw [← hunion, hinter, Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hcard_u
    rw [hsup, Finset.card_insert_of_notMem ha_notin_fs, Finset.sum_insert ha_notin_fs]
    omega

private lemma card_spineNeighborhood_eq_pathWeight {G : SimpleGraph V} (hT : G.IsTree)
    {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    (spineNeighborhood p).card = pathWeight G p.support.toFinset := by
  have h := card_spineNeighborhood_add_card_support hT p hp
  unfold pathWeight
  convert (show (spineNeighborhood p).card =
      (2 + ∑ v ∈ p.support.toFinset, G.degree v) - p.support.toFinset.card by omega) using 2

private lemma caterpillarDistance_eq_weightedPathFormula {G : SimpleGraph V} (hT : G.IsTree) :
    caterpillarDistance G = weightedPathFormula G := by
  unfold caterpillarDistance weightedPathFormula
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨_, a, b, p, hp, _, hsub⟩
    have hle1 : s.card ≤ (spineNeighborhood p).card := Finset.card_le_card hsub
    rw [card_spineNeighborhood_eq_pathWeight hT p hp] at hle1
    refine le_trans hle1 (Finset.le_sup (f := pathWeight G) ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, b, p, hp, by convert rfl⟩
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    have heq : pathWeight G p.support.toFinset = (spineNeighborhood p).card :=
      (card_spineNeighborhood_eq_pathWeight hT p hp).symm
    rw [heq]
    refine Finset.le_sup (f := Finset.card) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isCaterpillarSet_spineNeighborhood hT p hp

end TreeCombinatorics

section IsoInvariance

private lemma weightedPathFormula_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    weightedPathFormula G = weightedPathFormula H := by
  unfold weightedPathFormula
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [hcard]
  congr 1
  have hdeg : ∀ v : V, G.degree v = H.degree (e v) := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact e.map_rel_iff.mpr hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [SimpleGraph.mem_neighborFinset]
      exact e.map_rel_iff.mp (by simpa using hy)
  have hpw : ∀ s : Finset V, pathWeight G s = pathWeight H (s.map e.toEquiv.toEmbedding) := by
    intro s
    unfold pathWeight
    rw [Finset.card_map, Finset.sum_map]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    exact hdeg v
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    rw [hpw]
    refine Finset.le_sup (f := pathWeight H) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e a, e b, p.map e.toHom, hp.map e.injective, ?_⟩
    ext w
    simp only [Finset.mem_map, List.mem_toFinset, Walk.support_map, List.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rfl
  · apply Finset.sup_le
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rcases hs with ⟨a, b, p, hp, rfl⟩
    have hpw' : pathWeight H p.support.toFinset =
        pathWeight G (p.support.toFinset.map e.symm.toEquiv.toEmbedding) := by
      rw [hpw]
      congr 1
      ext w
      simp only [Finset.mem_map, List.mem_toFinset, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · intro hw
        exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa using hu
    rw [hpw']
    refine Finset.le_sup (f := pathWeight G) ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e.symm a, e.symm b, p.map e.symm.toHom, hp.map e.symm.injective, ?_⟩
    ext v
    simp only [Finset.mem_map, List.mem_toFinset, Walk.support_map, List.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rfl

private def relabel_iso {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    (σ • T).val ≃g T.val :=
  SimpleGraph.Iso.comap σ.symm T.val

private lemma weightedPathFormula_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    weightedPathFormula (σ • T).val = weightedPathFormula T.val :=
  weightedPathFormula_iso (relabel_iso σ T)

private lemma deletion_mk {n : ℕ} (T : LabelledTree n) :
    deletion (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) =
      weightedPathFormula T.val := by
  unfold deletion
  let q : FreeTree n := Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T
  rw [caterpillarDistance_eq_weightedPathFormula q.out.property]
  have hrel : orbitRel (Equiv.Perm (Fin n)) (LabelledTree n) q.out T :=
    Quotient.exact (Quotient.out_eq q)
  rcases hrel with ⟨σ, hσ⟩
  rw [← hσ, weightedPathFormula_smul]

end IsoInvariance

section OrbitAverage

private lemma stabilizer_card_smul {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : LabelledTree n) :
    automorphisms (σ • T) = automorphisms T := by
  unfold automorphisms
  refine Nat.card_congr ?_
  refine
    { toFun := fun g => ⟨σ⁻¹ * g.1 * σ, by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, g.2, inv_smul_smul]⟩
      invFun := fun h => ⟨σ * h.1 * σ⁻¹, by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, h.2]⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }

private lemma sum_automorphisms_fiber {n : ℕ} [Fintype (LabelledTree n)] (t : FreeTree n) :
    (∑ T ∈ (Finset.univ : Finset (LabelledTree n)).filter
        (fun T => (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t),
        (automorphisms T : ℚ)) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) := by
  let _ : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
  let T₀ : LabelledTree n := t.out
  have hfib : (Finset.univ : Finset (LabelledTree n)).filter
      (fun T => (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t) =
      (orbit (Equiv.Perm (Fin n)) T₀).toFinset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, mem_orbit_iff]
    constructor
    · intro h
      have hrel : orbitRel (Equiv.Perm (Fin n)) (LabelledTree n) T T₀ :=
        Quotient.exact (h.trans (Quotient.out_eq t).symm)
      exact hrel
    · rintro ⟨σ, rfl⟩
      have hrel : orbitRel (Equiv.Perm (Fin n)) (LabelledTree n) (σ • T₀) T₀ := ⟨σ, rfl⟩
      calc (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) (σ • T₀) : FreeTree n)
          = Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T₀ := Quotient.sound hrel
        _ = t := Quotient.out_eq t
  rw [hfib]
  have hconst : ∀ T ∈ (orbit (Equiv.Perm (Fin n)) T₀).toFinset,
      (automorphisms T : ℚ) = (automorphisms T₀ : ℚ) := by
    intro T hT
    rw [Set.mem_toFinset, mem_orbit_iff] at hT
    rcases hT with ⟨σ, rfl⟩
    rw [stabilizer_card_smul]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  norm_cast
  have hcard_orb : (orbit (Equiv.Perm (Fin n)) T₀).toFinset.card =
      Fintype.card (orbit (Equiv.Perm (Fin n)) T₀) := by
    rw [Set.toFinset_card]
  rw [hcard_orb]
  unfold automorphisms
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) T₀

private lemma main_proof : type_of% @OMA.S_mo_432230.main := by
  intro n _hn positiveOnly
  let _ : Fintype (FreeTree n) := Fintype.ofFinite _
  let _ : Fintype (LabelledTree n) := Fintype.ofFinite _
  unfold freeMean weightedMean
  let eligFree : Finset (FreeTree n) :=
    Finset.univ.filter fun t => positiveOnly = false ∨ 0 < deletion t
  let eligLab : Finset (LabelledTree n) :=
    Finset.univ.filter fun T => positiveOnly = false ∨ 0 < weightedPathFormula T.val
  have hmaps : ∀ T ∈ eligLab,
      (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) ∈ eligFree := by
    intro T hT
    simp only [eligLab, eligFree, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    rwa [deletion_mk]
  have hfib_eq : ∀ t ∈ eligFree,
      eligLab.filter (fun T =>
        (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t) =
      Finset.univ.filter (fun T =>
        (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t) := by
    intro t ht
    ext T
    simp only [eligLab, eligFree, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← deletion_mk T, h]
      exact ht
  have hnum : (∑ T ∈ eligLab, (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ)) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) * (∑ t ∈ eligFree, (deletion t : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hfib_eq t ht]
    have hval : ∀ T ∈ Finset.univ.filter (fun T =>
          (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t),
        (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ) =
          (automorphisms T : ℚ) * (deletion t : ℚ) := by
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [← deletion_mk T, hT]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_mul, sum_automorphisms_fiber t]
  have hden : (∑ T ∈ eligLab, (automorphisms T : ℚ)) =
      (Nat.card (Equiv.Perm (Fin n)) : ℚ) * (eligFree.card : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ t ∈ eligFree,
        (∑ T ∈ eligLab.filter (fun T =>
            (Quotient.mk (orbitRel (Equiv.Perm (Fin n)) (LabelledTree n)) T : FreeTree n) = t),
          (automorphisms T : ℚ)) = (Nat.card (Equiv.Perm (Fin n)) : ℚ) := by
      intro t ht
      rw [hfib_eq t ht, sum_automorphisms_fiber t]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hGpos : (0 : ℚ) < (Nat.card (Equiv.Perm (Fin n)) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := Equiv.Perm (Fin n))
  change (∑ t ∈ eligFree, (deletion t : ℚ)) / (eligFree.card : ℚ) =
    (∑ T ∈ eligLab, (automorphisms T : ℚ) * (weightedPathFormula T.val : ℚ)) /
      (∑ T ∈ eligLab, (automorphisms T : ℚ))
  rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hGpos)]

end OrbitAverage

end OMA.S_mo_432230.Proof

theorem OMA.solution : type_of% @OMA.S_mo_432230.main :=
  OMA.S_mo_432230.Proof.main_proof
