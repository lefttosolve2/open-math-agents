import Adjacency
import ThreeBridge

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- When a convex union extends across a side of a simplex, the other closed set contains that side. -/
theorem simplex_side_subset_of_convex_union (b : AffineBasis (Fin 3) ℝ Plane)
    {V : Set Plane} (hc : IsClosed V) (hu : Convex ℝ (convexHull ℝ (range b) ∪ V))
    {x : Plane} (hx : x ∈ V) {i : Fin 3} (hi : b.coord i x < 0)
    {z : Plane} (hz : z ∈ convexHull ℝ (range b)) (hiz : b.coord i z = 0) : z ∈ V := by
  apply (closure_minimal (s := openSegment ℝ x z) ?_ hc)
    (segment_subset_closure_openSegment (right_mem_segment ..))
  intro y hy
  have hyU := hu.openSegment_subset (Or.inr hx) (Or.inl hz) hy
  apply hyU.resolve_left
  intro hyb
  rw [b.convexHull_eq_nonneg_coord] at hyb
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  have h := hyb i
  rw [apply_lineMap, lineMap_apply_ring, hiz, mul_zero, add_zero] at h
  exact (mul_neg_of_pos_of_neg (by linarith [ht.2]) hi).not_ge h

/-- A convex union of two closed triangles is the convex hull of at most four points. -/
theorem convex_two_triangle_union {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) : ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w) := by
  have hcl := equilateral_closed hV
  obtain ⟨hs,A,B,C,hab,hbc,hca,rfl⟩ := hU
  obtain ⟨_,D,E,F,_,_,_,rfl⟩ := hV
  let b := triangleBasis (equilateral_independent hs hab hbc hca)
  have he : range b = {A,B,C} := triangleBasis_range _
  rw [← he] at hc ⊢
  let U := convexHull ℝ (range b)
  let V := convexHull ℝ ({D,E,F} : Set Plane)
  change ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w)
  by_cases hsub : V ⊆ U
  · refine ⟨![A,B,C,C], ?_⟩
    rw [union_eq_left.mpr hsub]
    dsimp [U]
    rw [he]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    congr 1
    ext z
    simp
  · obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hsub
    change x ∉ convexHull ℝ (range b) at hxu
    rw [b.convexHull_eq_nonneg_coord] at hxu
    have hneg : ∃ i, b.coord i x < 0 := by
      by_contra! h
      exact hxu h
    obtain ⟨i,hi⟩ := hneg
    have hall (j : Fin 3) (hji : j ≠ i) : b j ∈ V := by
      apply simplex_side_subset_of_convex_union b hcl hc hx hi
        (subset_convexHull ℝ _ (mem_range_self j))
      simp [b.coord_apply, Ne.symm hji]
    let w : Fin 4 → Plane := ![b i,D,E,F]
    have hw : range w = insert (b i) ({D,E,F} : Set Plane) := by
      simp only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    refine ⟨w, ?_⟩
    have hV' : V ⊆ convexHull ℝ (range w) := convexHull_mono (by rw [hw]; exact subset_insert _ _)
    apply Subset.antisymm
    · apply union_subset _ hV'
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨j,rfl⟩
      by_cases hji : j = i
      · exact subset_convexHull ℝ _ (by simp [hw,hji])
      · exact hV' (hall j hji)
    · apply convexHull_min _ hc
      rw [hw]
      apply insert_subset
      · exact Or.inl (subset_convexHull ℝ _ (mem_range_self i))
      · exact (subset_convexHull ℝ _).trans subset_union_right

theorem not_five_extreme_two_triangles {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (U ∪ V).extremePoints ℝ) : False := by
  obtain ⟨w,hw⟩ := convex_two_triangle_union hU hV hc
  have hh (i : Fin 5) : v i ∈ range w := extremePoints_convexHull_subset (𝕜 := ℝ) (hw ▸ he i)
  change ∀ i, ∃ j, w j = v i at hh
  choose f hf using hh
  have inj : Function.Injective f := fun i j hij => hv ((hf i).symm.trans ((congrArg w hij).trans (hf j)))
  have hcard := Fintype.card_le_of_injective f inj
  norm_num at hcard

end TriLower
