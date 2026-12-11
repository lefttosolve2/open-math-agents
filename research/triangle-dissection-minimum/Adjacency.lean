import Corner

open Set OMA.S_oeis_a290653

namespace TriLower

theorem equilateral_closed {s : ℝ} {T : Set Plane} (ht : IsEquilateralTriangle s T) :
    IsClosed T := by
  obtain ⟨_,A,B,C,_,_,_,rfl⟩ := ht
  exact ((finite_singleton C).insert B |>.insert A).isCompact_convexHull ℝ |>.isClosed

theorem collinear_inter_of_disjoint_interiors {U V : Set Plane} (hu : Convex ℝ U)
    (hv : Convex ℝ V) (hd : Disjoint (interior U) (interior V)) : Collinear ℝ (U ∩ V) := by
  rw [collinear_iff_finrank_le_one]
  by_contra! h
  have htop : vectorSpan ℝ (U ∩ V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hl := Submodule.finrank_le (vectorSpan ℝ (U ∩ V))
    rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at hl ⊢
    omega
  have hs := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane).2 htop
  obtain ⟨x,hx⟩ := (hu.inter hv).interior_nonempty_iff_affineSpan_eq_top.2 hs
  rw [interior_inter] at hx
  exact Set.disjoint_left.mp hd hx.1 hx.2

theorem other_tile_at_interior_edge {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n) {x : Plane}
    (hxS : x ∈ interior S) (hx : x ∉ interior (T i)) : ∃ j ≠ i, x ∈ T j := by
  let U := ⋂ j : {j : Fin n // j ≠ i}, (T j.val)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (ht j.val).isOpen_compl
  by_contra! hnone
  have hxU : x ∈ U := mem_iInter.mpr fun j => hnone j.val j.property
  have hsub : interior S ∩ U ⊆ T i := by
    rintro y ⟨hyS, hyU⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ interior_subset hyS)
    by_cases hji : j = i
    · simpa [hji] using hj
    · exact False.elim ((mem_iInter.mp hyU ⟨j,hji⟩) hj)
  exact hx (interior_maximal hsub (isOpen_interior.inter hU) ⟨hxS,hxU⟩)

theorem edge_neighbor {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n)
    {p q : Plane} (hpq : p ≠ q) (he : openSegment ℝ p q ⊆ interior S \ interior (T i)) :
    ∃ j ≠ i, ∃ x ∈ openSegment ℝ p q ∩ T j, ∃ y ∈ openSegment ℝ p q ∩ T j, x ≠ y := by
  let E := openSegment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = openSegment ℝ p q from rfl, openSegment_eq_image_lineMap]
    exact (Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image (AffineMap.lineMap_injective ℝ hpq).injOn
  let F (j : {j : Fin n // j ≠ i}) := E ∩ T j.val
  have hcover : E ⊆ ⋃ j, F j := by
    intro z hz
    obtain ⟨j,hji,hzj⟩ := other_tile_at_interior_edge ht hu i (he hz).1 (he hz).2
    exact mem_iUnion.mpr ⟨⟨j,hji⟩, hz, hzj⟩
  by_contra! h
  apply hinf
  apply (finite_iUnion (f := F) ?_).subset hcover
  intro j
  apply Subsingleton.finite
  intro x hx y hy
  exact h j.val j.property x hx y hy

end TriLower
