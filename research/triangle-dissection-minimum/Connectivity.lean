import Adjacency
open Set OMA.S_oeis_a290653
namespace TriLower

private theorem dense_compl_line (y z : Plane) : Dense ((line[ℝ,y,z] : Set Plane)ᶜ) := by
  rw [dense_iff_closure_eq,closure_compl]
  suffices hempty : interior (line[ℝ,y,z] : Set Plane) = ∅ by rw [hempty,compl_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  have ha := (line[ℝ,y,z]).convex.interior_nonempty_iff_affineSpan_eq_top.1 hn
  rw [AffineSubspace.affineSpan_coe] at ha
  have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Plane Plane ha
  have hd := (collinear_pair ℝ y z).finrank_le_one
  rw [hv] at hd
  norm_num [Plane] at hd

private theorem line_closed (y z : Plane) : IsClosed (line[ℝ,y,z] : Set Plane) :=
  (line[ℝ,y,z]).isClosed_direction_iff.mp (line[ℝ,y,z]).direction.closed_of_finiteDimensional

/-- A convex planar region cannot be split into two closed regions with only countably many contacts. -/
theorem uncountable_inter_of_convex_union {U V : Set Plane} (hU : IsClosed U) (hV : IsClosed V)
    (hc : Convex ℝ (U ∪ V)) (ho : (interior U).Nonempty) {y : Plane} (hy : y ∈ V) (hyu : y ∉ U) :
    ¬ (U ∩ V).Countable := by
  intro hn
  let := hn.to_subtype
  let C (z : ↥(U ∩ V)) : Set Plane := (line[ℝ,y,z.val] : Set Plane)ᶜ
  have dense : Dense (⋂ z, C z) := dense_iInter_of_isOpen
    (fun z => (line_closed y z.val).isOpen_compl) (fun z => dense_compl_line y z.val)
  obtain ⟨x,hx,hxu⟩ := dense.exists_mem_open isOpen_interior ho
  have hsub := hc.segment_subset (x := y) (y := x) (Or.inr hy) (Or.inl (interior_subset hxu))
  obtain ⟨z,hz,hu,hv⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) y x).isPreconnected
    U V hU hV hsub ⟨x,right_mem_segment ..,interior_subset hxu⟩ ⟨y,left_mem_segment ..,hy⟩
  have hzline : z ∈ line[ℝ,y,x] := (line[ℝ,y,x]).convex.segment_subset
    (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hz
  have hne : z ≠ y := fun e => hyu (e ▸ hu)
  have hw := affineSpan_pair_eq_of_right_mem_of_ne hzline hne
  apply (mem_iInter.mp hx (⟨z,hu,hv⟩ : ↥(U ∩ V)))
  change x ∈ line[ℝ,y,z]
  rw [hw]
  exact right_mem_affineSpan_pair .. 

/-- Any property propagated by two distinct common points holds throughout a finite triangular tiling. -/
theorem propagate_across_sides {n : ℕ} {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hc : Convex ℝ (⋃ i,T i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (P : Fin n → Prop) (start : ∃ i, P i)
    (step : ∀ i j, P i → (∃ x ∈ T i ∩ T j, ∃ y ∈ T i ∩ T j, x ≠ y) → P j) :
    ∀ i, P i := by
  classical
  intro j
  by_contra hj
  let A := {i : Fin n // P i}
  let B := {i : Fin n // ¬ P i}
  let U := ⋃ i : A, T i.val
  let V := ⋃ i : B, T i.val
  have hu : IsClosed U := isClosed_iUnion_of_finite fun i => equilateral_closed (shape i.val)
  have hv : IsClosed V := isClosed_iUnion_of_finite fun i => equilateral_closed (shape i.val)
  have eq : (⋃ i, T i) = U ∪ V := by
    ext x
    constructor
    · rintro hx
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      by_cases hh : P m
      · exact Or.inl (mem_iUnion.mpr ⟨⟨m,hh⟩,hm⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨m,hh⟩,hm⟩)
    · rintro (h | h) <;> obtain ⟨m,hm⟩ := mem_iUnion.mp h <;> exact mem_iUnion.mpr ⟨m.val,hm⟩
  obtain ⟨a,ha⟩ := start
  have hop : (interior U).Nonempty := (equilateral_interior_nonempty (shape a)).mono
    (interior_mono (subset_iUnion (fun i : A => T i.val) ⟨a,ha⟩))
  obtain ⟨y,hy⟩ := equilateral_interior_nonempty (shape j)
  have hyV : y ∈ V := mem_iUnion.mpr ⟨⟨j,hj⟩,interior_subset hy⟩
  have hyU : y ∉ U := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hd := (dis i.val j (fun e => hj (e ▸ i.property))).closure_left isOpen_interior
    have cv : Convex ℝ (T i.val) := by
      obtain ⟨_,x,y,z,_,_,_,hull⟩ := shape i.val
      rw [hull]
      exact convex_convexHull _ _
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape i.val))] at hd
    exact disjoint_left.mp hd (subset_closure hi) hy
  apply uncountable_inter_of_convex_union hu hv (eq ▸ hc) hop hyV hyU
  have hf (a : A) (b : B) : (T a.val ∩ T b.val).Finite := by
    apply Subsingleton.finite
    by_contra! h
    exact b.property (step a.val b.val a.property h)
  apply ((finite_iUnion (fun a : A => finite_iUnion (fun b : B => hf a b))).subset ?_).countable
  rintro x ⟨hxA,hxB⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hxA
  obtain ⟨b,hb⟩ := mem_iUnion.mp hxB
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,ha,hb⟩⟩

end TriLower
