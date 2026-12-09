import RayCover
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem up_at_boundary {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {T : Fin n → Set Plane} (cl : ∀ j, IsClosed (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (orient : ∀ j, Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)))
    {x : Plane} (zer : b.coord k x = 0) (pos : ∀ j, j ≠ k → 0 < b.coord j x)
    (nodown : ∀ j, Nonempty (DownTriangle b (T j)) → x ∉ T j) :
    ∃ j, ∃ U : UpTriangle b (T j), U.a k = 0 ∧ ∀ i, i ≠ k → U.a i < b.coord i x := by
  have hx : x ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases h : j=k
    · exact h ▸ zer.ge
    · exact (pos j h).le
  have hv := subset_convexHull ℝ (range b) (mem_range_self k)
  obtain ⟨j,hxj,z,hz,hzj⟩ := tile_along_ray cl (cov ▸ (convex_convexHull ℝ _).openSegment_subset hx hv)
  obtain ⟨U⟩ := (orient j).resolve_right (fun h => nodown j h hxj)
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have low : 0 ≤ U.a k := by
    obtain ⟨l,hl⟩ := exists_ne k
    have hv' : U.v l ∈ T j := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have hs := (cov ▸ subset_iUnion T j : T j ⊆ convexHull ℝ (range b)) hv'
    rw [b.convexHull_eq_nonneg_coord] at hs
    simpa [U.coords,Ne.symm hl] using hs k
  refine ⟨j,U,le_antisymm (zer ▸ (U.mem_iff x).1 hxj k) low, ?_⟩
  intro i hi
  have h := (U.mem_iff _).1 hzj i
  rw [apply_lineMap,lineMap_apply_ring,b.coord_apply,if_neg hi,mul_zero,add_zero] at h
  nlinarith [mul_pos ht.1 (pos i hi)]

theorem single_open_owner {D : Type*} (O : D → Set ℝ) (op : ∀ d, IsOpen (O d))
    (dis : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {a b : ℝ} (h : a < b)
    (cover : Ioo a b ⊆ ⋃ i,O i) : ∃ i, Ioo a b ⊆ O i := by
  obtain ⟨x,hx⟩ := (Set.nonempty_Ioo.mpr h)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
  let R := ⋃ j : {j : D // j ≠ i}, O j.val
  have opR : IsOpen R := isOpen_iUnion fun j => op j.val
  have dr : Disjoint (O i) R := by
    apply Set.disjoint_left.mpr
    intro z hzi hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (dis i j.val j.property.symm) hzi hj
  have cov : Ioo a b ⊆ O i ∪ R := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hz)
    by_cases h : j=i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  exact ⟨i, (convex_Ioo a b).isPreconnected.subset_left_of_subset_union (op i) opR dr cov ⟨x,hx,hi⟩⟩

end TriLower
