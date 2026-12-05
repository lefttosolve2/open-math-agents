import OMAStatements.S_mo_262185

open Set
open scoped Pointwise

private theorem sigmaCompactOfCountablyManyComponents (B : Type*) [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [LocallyCompactSpace B] [Countable (ConnectedComponents B)] :
    SigmaCompactSpace B := by
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : B)
  let K := U ∪ U⁻¹
  have hKc : IsCompact K := hU.union hU.inv
  have hKn : K ∈ nhds (1 : B) := Filter.mem_of_superset hUn subset_union_left
  have hKi (a : B) (ha : a ∈ K) : a⁻¹ ∈ K := by
    rcases ha with ha | ha
    · exact Or.inr (inv_mem_inv.mpr ha)
    · exact Or.inl (mem_inv.mp ha)
  have hKpi (n : ℕ) (a : B) (ha : a ∈ K ^ n) : a⁻¹ ∈ K ^ n := by
    induction n generalizing a with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := ha
      rw [mul_inv_rev, pow_succ']
      exact mul_mem_mul (hKi c hc) (ih b hb)
  let H : Subgroup B :=
    { carrier := ⋃ n : ℕ, K ^ n
      one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
      mul_mem' := by
        intro a b ha hb
        obtain ⟨i, hi⟩ := mem_iUnion.mp ha
        obtain ⟨j, hj⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨i + j, by rw [pow_add]; exact mul_mem_mul hi hj⟩
      inv_mem' := by
        intro a ha
        obtain ⟨i, hi⟩ := mem_iUnion.mp ha
        exact mem_iUnion.mpr ⟨i, hKpi i a hi⟩ }
  have hopen : IsOpen (H : Set B) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset hKn fun x hx => mem_iUnion.mpr ⟨1, by simpa using hx⟩)
  have hcomp : connectedComponent (1 : B) ⊆ H :=
    isPreconnected_connectedComponent.subset_isClopen ⟨H.isClosed_of_isOpen hopen, hopen⟩
      ⟨1, mem_connectedComponent, H.one_mem⟩
  have hcompact (n : ℕ) : IsCompact (K ^ n) := by
    induction n with
    | zero => simpa using (isCompact_singleton (x := (1 : B)))
    | succ n ih => rw [pow_succ]; exact ih.mul hKc
  let s := Function.surjInv (ConnectedComponents.surjective_coe (α := B))
  let cover (i : ConnectedComponents B × ℕ) := s i.1 • K ^ i.2
  have hcover : ⋃ i, cover i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro b
    let j := ConnectedComponents.mk b
    have hs : ConnectedComponents.mk (s j) = j :=
      Function.rightInverse_surjInv ConnectedComponents.surjective_coe j
    have hb : b ∈ connectedComponent (s j) :=
      ConnectedComponents.coe_eq_coe'.mp hs.symm
    rw [← mul_one (s j), ← smul_connectedComponent] at hb
    obtain ⟨a, ha, hab⟩ := hb
    obtain ⟨n, hn⟩ := mem_iUnion.mp (show a ∈ ⋃ n : ℕ, K ^ n from hcomp ha)
    exact ⟨(j, n), ⟨a, hn, hab⟩⟩
  exact SigmaCompactSpace.of_countable (range cover) (countable_range cover)
    (forall_mem_range.mpr (fun i => (hcompact i.2).image (continuous_const_smul (s i.1))))
    (by simp only [sUnion_range, hcover])

theorem OMA.solution : type_of% @OMA.S_mo_262185.main := by
  intro m n B C _ _ _ _ _ _ _ _ _ _ _ _ f hc hs
  let := ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin m)) (M := B)
  let := ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin n)) (M := C)
  let := ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin m)) (M := B)
  let := sigmaCompactOfCountablyManyComponents B
  let H := (Subgroup.connectedComponentOfOne B).map f
  change (H : Set C) = univ
  have ho : IsOpen (H : Set C) :=
    f.isOpenMap_of_sigmaCompact hs hc _ isOpen_connectedComponent
  exact (isClopen_iff.mp ⟨H.isClosed_of_isOpen ho, ho⟩).resolve_left
    (nonempty_iff_ne_empty.mp ⟨1, H.one_mem⟩)
