import OMAStatements.S_mo_292165

namespace DagCover

open Finset Relation OMA.S_mo_292165

variable {V : Type*} {A : V → V → Prop}

section Tables

variable [Fintype V] [DecidableEq V] [DecidableRel A]

lemma mem_paths {p : List V} : p ∈ pathTable A ↔ Path A p := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨p.length, ?_, ?_⟩, h⟩
    · refine mem_Icc.mpr ⟨?_, ?_⟩
      · have := List.length_pos_of_ne_nil h.1
        omega
      · rw [← List.toFinset_card_of_nodup h.2.1]
        exact Finset.card_le_univ _
    · exact mem_image.mpr ⟨p.get, mem_univ _, List.ofFn_get p⟩

lemma mem_maximal {p : List V} : p ∈ maximalPaths A ↔ MaximalPath A p := by
  simp only [maximalPaths, mem_filter, mem_paths, MaximalPath]

lemma extend {p : List V} (hp : Path A p) :
    ∃ q, MaximalPath A q ∧ p <:+: q := by
  let D := (pathTable A).filter fun q => p <:+: q
  obtain ⟨q, hq, hmax⟩ := exists_max_image D List.length
    ⟨p, mem_filter.mpr ⟨mem_paths.mpr hp, List.infix_rfl⟩⟩
  obtain ⟨hqpath, hpq⟩ := mem_filter.mp hq
  refine ⟨q, ⟨mem_paths.mp hqpath, ?_⟩, hpq⟩
  intro t ht hqt
  exact hmax t (mem_filter.mpr ⟨mem_paths.mpr ht, hpq.trans hqt⟩)

end Tables

lemma reach_pairwise {p : List V} (hp : p.IsChain A) :
    p.Pairwise (TransGen A) := by
  exact List.isChain_iff_pairwise.mp (hp.imp fun _ _ h => TransGen.single h)

lemma comparable {r : V → V → Prop} {p : List V} (hp : p.Pairwise r)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hne : x ≠ y) : r x y ∨ r y x := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with hxa | hxt
    · subst x
      exact Or.inl (ha _ ((List.mem_cons.mp hy).resolve_left hne.symm))
    · rcases List.mem_cons.mp hy with hya | hyt
      · subst y
        exact Or.inr (ha _ hxt)
      · exact ih hp hxt hyt

lemma path_of_reach (hacyclic : ∀ x, ¬ TransGen A x x) {x y : V}
    (h : TransGen A x y) : ∃ p, Path A p ∧ x ∈ p ∧ y ∈ p := by
  obtain ⟨l, hl, he⟩ := List.exists_isChain_cons_of_relationReflTransGen h.to_reflTransGen
  refine ⟨x :: l, ⟨List.cons_ne_nil _ _, (reach_pairwise hl).imp ?_, hl⟩,
    List.mem_cons_self, ?_⟩
  · intro a b hab heq
    subst b
    exact hacyclic a hab
  · rw [← he]
    exact List.getLast_mem _

lemma transfer [DecidableEq V] {p q : List V} (h : p <:+: q) :
    pathPairs p ⊆ pathPairs q := by
  intro e he
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp he
  refine mem_powersetCard.mpr ⟨fun z hz => ?_, hc⟩
  exact List.mem_toFinset.mpr (h.sublist.subset (List.mem_toFinset.mp (hs hz)))

variable [Fintype V] [DecidableEq V] [DecidableRel A]

lemma dep_iff (hacyclic : ∀ x, ¬ TransGen A x x) (e : Finset V) :
    e ∈ dependentPairs A ↔ Dependent A e := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp h
    obtain ⟨hes, hec⟩ := mem_powersetCard.mp he
    obtain ⟨x, y, hne, rfl⟩ := card_eq_two.mp hec
    exact ⟨x, y, hne, rfl, comparable (reach_pairwise (mem_paths.mp hp).2.2)
      (List.mem_toFinset.mp (hes (by simp))) (List.mem_toFinset.mp (hes (by simp))) hne⟩
  · rintro ⟨x, y, hne, rfl, hxy | hyx⟩
    · obtain ⟨p, hp, hx, hy⟩ := path_of_reach hacyclic hxy
      exact mem_biUnion.mpr ⟨p, mem_paths.mpr hp, mem_powersetCard.mpr
        ⟨by simpa [Finset.insert_subset_iff] using And.intro hx hy, card_eq_two.mpr ⟨x, y, hne, rfl⟩⟩⟩
    · obtain ⟨p, hp, hy, hx⟩ := path_of_reach hacyclic hyx
      exact mem_biUnion.mpr ⟨p, mem_paths.mpr hp, mem_powersetCard.mpr
        ⟨by simpa [Finset.insert_subset_iff] using And.intro hx hy, card_eq_two.mpr ⟨x, y, hne, rfl⟩⟩⟩

lemma all_edges_cover : hyperedges A ∈ edgeCovers A := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩
  intro e he
  obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
  obtain ⟨q, hq, hpq⟩ := extend (mem_paths.mp hp)
  exact mem_biUnion.mpr ⟨pathPairs q, mem_image.mpr ⟨q, mem_maximal.mpr hq, rfl⟩,
    transfer hpq he⟩

lemma solve (hacyclic : ∀ x, ¬ TransGen A x x) :
    (∀ e, e ∈ dependentPairs A ↔ Dependent A e) ∧
      (minimumEdgeCovers A).Nonempty ∧
      ∀ C ∈ minimumEdgeCovers A,
        ∃ P : (↑C : Type _) → List V,
          (∀ i, MaximalPath A (P i) ∧ pathPairs (P i) = i.1) ∧
          PathCover A P ∧
          ∀ (m : ℕ) (Q : Fin m → List V), PathCover A Q → C.card ≤ m := by
  classical
  refine ⟨dep_iff hacyclic, ?_, ?_⟩
  · obtain ⟨C, hC, hmin⟩ := exists_min_image (edgeCovers A) Finset.card
      ⟨hyperedges A, all_edges_cover⟩
    exact ⟨C, mem_filter.mpr ⟨hC, hmin⟩⟩
  · intro C hC
    obtain ⟨hC, hmin⟩ := mem_filter.mp hC
    obtain ⟨hsub, hcover⟩ := mem_filter.mp hC
    have hpath (i : (↑C : Type _)) : ∃ p, MaximalPath A p ∧ pathPairs p = i.1 := by
      obtain ⟨p, hp, he⟩ := mem_image.mp (mem_powerset.mp hsub i.2)
      exact ⟨p, mem_maximal.mp hp, he⟩
    choose P hP using hpath
    refine ⟨P, hP, ⟨fun i => (hP i).1.1, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨E, hE, heE⟩ := mem_biUnion.mp (hcover ((dep_iff hacyclic e).mpr he))
      let i : C := ⟨E, hE⟩
      have hh : e ∈ pathPairs (P i) := by
        rw [(hP i).2]
        exact heE
      exact ⟨i, (mem_powersetCard.mp hh).1⟩
    · intro m Q hQ
      choose R hR hQR using fun i => extend (hQ.1 i)
      let D : Finset (Finset (Finset V)) := univ.image fun i => pathPairs (R i)
      have hD : D ∈ edgeCovers A := by
        refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
        · intro E hE
          obtain ⟨i, -, rfl⟩ := mem_image.mp hE
          exact mem_image.mpr ⟨R i, mem_maximal.mpr (hR i), rfl⟩
        · intro e he
          have hdep := (dep_iff hacyclic e).mp he
          obtain ⟨i, hi⟩ := hQ.2 e hdep
          obtain ⟨x, y, hne, rfl, -⟩ := hdep
          refine mem_biUnion.mpr ⟨pathPairs (R i), mem_image.mpr ⟨i, mem_univ _, rfl⟩,
            transfer (hQR i) (mem_powersetCard.mpr ⟨hi, card_eq_two.mpr ⟨x, y, hne, rfl⟩⟩)⟩
      exact (hmin D hD).trans (card_image_le.trans (by simp))

end DagCover

theorem OMA.solution : type_of% @OMA.S_mo_292165.main := by
  intro V _ _ A _ hacyclic
  exact DagCover.solve hacyclic
