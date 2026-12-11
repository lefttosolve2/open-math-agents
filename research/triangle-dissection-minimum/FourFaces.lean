import OMAStatements.S_oeis_a290653

open Set OMA.S_oeis_a290653
namespace TriangleLower

private theorem affine_weighted (f : Plane →ᵃ[ℝ] ℝ) (x y : Plane) {a b : ℝ}
    (h : a + b = 1) : f (a • x + b • y) = a * f x + b * f y := by
  have he := f.apply_lineMap x y b
  simpa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using he

/-- A supporting line meeting the generators only at a specified point meets their hull there too. -/
theorem supporting_point (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane) (p : Plane)
    (h : ∀ i, 0 ≤ f (w i) ∧ (f (w i) = 0 → w i = p)) :
    ∀ x ∈ convexHull ℝ (range w), f x = 0 → x = p := by
  let C : Set Plane := {x | 0 ≤ f x ∧ (f x = 0 → x = p)}
  have hc : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change 0 ≤ f x ∧ _ at hx
    change 0 ≤ f y ∧ _ at hy
    change 0 ≤ f (a • x + b • y) ∧ _
    have he := affine_weighted f x y hab
    refine ⟨by rw [he]; exact add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1), ?_⟩
    intro hz
    have hx0 : f x = 0 := by
      by_contra! nh
      have hp := mul_pos ha (lt_of_le_of_ne hx.1 (Ne.symm nh))
      nlinarith [mul_nonneg hb.le hy.1]
    have hy0 : f y = 0 := by
      by_contra! nh
      have hp := mul_pos hb (lt_of_le_of_ne hy.1 (Ne.symm nh))
      nlinarith [mul_nonneg ha.le hx.1]
    rw [hx.2 hx0, hy.2 hy0, ← add_smul, hab, one_smul]
  have hh : convexHull ℝ (range w) ⊆ C := convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) hc
  exact fun x hx => (hh hx).2

/-- Two distinct points of contact with a supporting line force two generating vertices onto it. -/
theorem two_generators_on_face (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane)
    (h : ∀ i, 0 ≤ f (w i)) {x y : Plane} (hx : x ∈ convexHull ℝ (range w))
    (hy : y ∈ convexHull ℝ (range w)) (hfx : f x = 0) (hfy : f y = 0) (hxy : x ≠ y) :
    ∃ i j, i ≠ j ∧ f (w i) = 0 ∧ f (w j) = 0 := by
  by_contra! hs
  by_cases he : ∃ i, f (w i) = 0
  · obtain ⟨i, hi⟩ := he
    have hun (j) (hj : f (w j) = 0) : w j = w i := by
      by_contra! hne
      exact hs i j (fun heq => hne (heq ▸ rfl)) hi hj
    have hh := supporting_point f w (w i) (fun j => ⟨h j, hun j⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)
  · have hh := supporting_point f w (w 0) (fun j => ⟨h j, fun hj => (he ⟨j,hj⟩).elim⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)

/-- Two nontrivial side-contacts with a triangle force a vertex at the intersection of their lines. -/
theorem common_vertex_of_two_contacts (w : Fin 3 → Plane) (f g : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ i, 0 ≤ f (w i)) (hg : ∀ i, 0 ≤ g (w i))
    (cf : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      f x = 0 ∧ f y = 0 ∧ x ≠ y)
    (cg : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      g x = 0 ∧ g y = 0 ∧ x ≠ y) :
    ∃ i : Fin 3, f (w i) = 0 ∧ g (w i) = 0 := by
  obtain ⟨x,hx,y,hy,hfx,hfy,hxy⟩ := cf
  obtain ⟨x',hx',y',hy',hgx,hgy,hxy'⟩ := cg
  obtain ⟨i,j,hij,hi,hj⟩ := two_generators_on_face f w hf hx hy hfx hfy hxy
  obtain ⟨u,v,huv,hu,hv⟩ := two_generators_on_face g w hg hx' hy' hgx hgy hxy'
  have h : i = u ∨ i = v ∨ j = u ∨ j = v := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨i,hi,hu⟩
  · exact ⟨i,hi,hv⟩
  · exact ⟨j,hj,hu⟩
  · exact ⟨j,hj,hv⟩
end TriangleLower
