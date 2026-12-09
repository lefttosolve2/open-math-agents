import DownTriangle

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem tile_along_ray {n : ℕ} {T : Fin n → Set Plane}
    (ht : ∀ i, IsClosed (T i)) {x y : Plane} (hc : openSegment ℝ x y ⊆ ⋃ i, T i) :
    ∃ i, x ∈ T i ∧ ∃ z ∈ openSegment ℝ x y, z ∈ T i := by
  classical
  let I := {i : Fin n // (openSegment ℝ x y ∩ T i).Nonempty}
  let R := ⋃ i : I, T i.val
  have hR : IsClosed R := isClosed_iUnion_of_finite fun i => ht i.val
  have incl : openSegment ℝ x y ⊆ R := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hz)
    exact mem_iUnion.mpr ⟨⟨i,z,hz,hi⟩,hi⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal incl hR
    (segment_subset_closure_openSegment (left_mem_segment ℝ x y)))
  obtain ⟨z,hz,hzT⟩ := i.property
  exact ⟨i.val,hi,z,hz,hzT⟩

theorem below_at_strict_base {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    {k : Fin 3} {x : Plane} (U : UpTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (dis : Disjoint (interior S) (interior T)) (hx : x ∈ T)
    (hk : b.coord k x = U.a k) (hs : ∀ i, i ≠ k → U.a i < b.coord i x)
    (p : Plane) (hp : p ∈ T) : b.coord k p ≤ U.a k := by
  have cv : Convex ℝ T := by
    obtain ⟨_,a,c,d,_,_,_,ht⟩ := hT
    rw [ht]; exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  let O := ⋂ i : {i : Fin 3 // i ≠ k}, {z | U.a i.val < b.coord i.val z}
  have op : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_barycentric_coord b i.val)
  have xin : x ∈ O := mem_iInter.mpr fun i => hs i.val i.property
  have xc := segment_subset_closure_openSegment (left_mem_segment ℝ x p)
  obtain ⟨z,hzO,hz⟩ := (mem_closure_iff.mp xc) O op xin
  by_contra! hgt
  apply disjoint_left.mp ((dis.closure_right isOpen_interior).mono_right reg) (U.interior_of_lt ?_)
    (cv.openSegment_subset hx hp hz)
  intro i
  by_cases he : i=k
  · subst i
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [apply_lineMap,lineMap_apply_ring,hk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hgt)]
  · exact mem_iInter.mp hzO ⟨i,he⟩

end TriLower
