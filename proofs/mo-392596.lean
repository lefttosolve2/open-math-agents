import OMAStatements.S_mo_392596

-- Source: https://mathoverflow.net/questions/392596
-- Credit: Nandakumar R, for posing the question.
-- Slice through each non-extremal polygon vertex using a generic linear projection.

open Set
open OMA.S_mo_392596

namespace OMA.P392596

private theorem generic_projection (s : Finset Plane) :
    ∃ f : Plane →ₗ[ℝ] ℝ, Set.InjOn f (s : Set Plane) := by
  classical
  let slopes := (s ×ˢ s).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset slopes
  let f : Plane →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  refine ⟨f, ?_⟩
  intro x hx y hy he
  change x 0 + t * x 1 = y 0 + t * y 1 at he
  by_cases h1 : x 1 = y 1
  · have h0 : x 0 = y 0 := by simpa [h1] using he
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h1)).mpr
    linarith

private theorem same_slice (f : Plane →ₗ[ℝ] ℝ) {a b x : Plane}
    (ha : f a < f x) (hb : f x < f b) :
    ∃ y ∈ openSegment ℝ a b, f y = f x := by
  have h : f x ∈ openSegment ℝ (f a) (f b) := by
    rw [openSegment_eq_Ioo (ha.trans hb)]
    exact ⟨ha, hb⟩
  change f x ∈ openSegment ℝ (f.toAffineMap a) (f.toAffineMap b) at h
  rw [← image_openSegment ℝ f.toAffineMap a b] at h
  exact h

private theorem height_on_other_vertices (f : Plane →ₗ[ℝ] ℝ)
    (s : Finset Plane) (x z : Plane) (hx : x ∈ s) (hz : z ∈ hull s)
    (hne : z ≠ x) (he : f z = f x) (hinj : Set.InjOn f (s : Set Plane))
    (hc : s.card = 3) :
    ∃ a ∈ s, ∃ b ∈ s, f a < f x ∧ f x < f b := by
  classical
  let rest := s.erase x
  have hr : rest.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hx, hc]
    decide
  have hsplit : (s : Set Plane) = insert x (rest : Set Plane) := by
    simpa only [Finset.coe_insert] using congrArg (fun u : Finset Plane => (u : Set Plane))
      (Finset.insert_erase hx).symm
  unfold hull at hz
  rw [hsplit, convexHull_insert (show (rest : Set Plane).Nonempty from hr)] at hz
  obtain ⟨p, hp, y, hy, hseg⟩ := mem_convexJoin.mp hz
  have hpx : p = x := Set.mem_singleton_iff.mp hp
  subst p
  obtain ⟨u, v, hu, hv, huv, hsum⟩ := hseg
  have hvpos : 0 < v := by
    by_contra! hn
    have hzero : v = 0 := le_antisymm hn hv
    have hone : u = 1 := by linarith
    exact hne (by simpa [hzero, hone] using hsum.symm)
  have hyx : f y = f x := by
    have h := congrArg f hsum
    simp only [map_add, map_smul, smul_eq_mul, he] at h
    have hm : v * (f y - f x) = 0 := by
      linear_combination h - f x * huv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_gt hvpos))
  have diff_height : ∀ p ∈ rest, f p ≠ f x := by
    intro p hp h
    exact (Finset.mem_erase.mp hp).1 (hinj (Finset.mem_erase.mp hp).2 hx h)
  have has_lt : ∃ a ∈ rest, f a < f x := by
    by_contra! h
    have hs : (rest : Set Plane) ⊆ {p | f x < f p} :=
      fun p hp => lt_of_le_of_ne (h p hp) (Ne.symm (diff_height p hp))
    exact (ne_of_gt ((convexHull_min hs (convex_halfSpace_gt f.isLinear _)) hy)) hyx
  have has_gt : ∃ b ∈ rest, f x < f b := by
    by_contra! h
    have hs : (rest : Set Plane) ⊆ {p | f p < f x} :=
      fun p hp => lt_of_le_of_ne (h p hp) (diff_height p hp)
    exact (ne_of_lt ((convexHull_min hs (convex_halfSpace_lt f.isLinear _)) hy)) hyx
  obtain ⟨a, ha, hax⟩ := has_lt
  obtain ⟨b, hb, hxb⟩ := has_gt
  exact ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, hax, hxb⟩

private theorem unique_middle (f : Plane →ₗ[ℝ] ℝ) (s : Finset Plane) (hcard : s.card = 3)
    {x y : Plane} (hx : x ∈ s) (hy : y ∈ s)
    (hmx : ∃ a ∈ s, ∃ b ∈ s, f a < f x ∧ f x < f b)
    (hmy : ∃ a ∈ s, ∃ b ∈ s, f a < f y ∧ f y < f b) : x = y := by
  classical
  obtain ⟨a, ha, b, hb, hax, hxb⟩ := hmx
  have h₁ : a ≠ x := fun h => (ne_of_lt hax) (congrArg f h)
  have h₂ : a ≠ b := fun h => (ne_of_lt (hax.trans hxb)) (congrArg f h)
  have h₃ : x ≠ b := fun h => (ne_of_lt hxb) (congrArg f h)
  have hsub : ({a, x, b} : Finset Plane) ⊆ s := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hx
    · exact hb
  have hs : ({a, x, b} : Finset Plane) = s :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard, h₁, h₂, h₃])
  obtain ⟨c, hc, d, hd, hcy, hyd⟩ := hmy
  rw [← hs] at hy hc hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy hc hd
  rcases hy with rfl | rfl | rfl
  · rcases hc with rfl | rfl | rfl <;> linarith
  · rfl
  · rcases hd with rfl | rfl | rfl <;> linarith

end OMA.P392596

theorem OMA.solution : type_of% @OMA.S_mo_392596.main := by
  classical
  intro vertices m corners hcard hext htriangle hcover _ _
  let allCorners := vertices ∪ Finset.univ.biUnion corners
  obtain ⟨f, hf⟩ := OMA.P392596.generic_projection allCorners
  have hv : ∀ x ∈ vertices, x ∈ allCorners := by
    intro x hx
    exact Finset.mem_union_left _ hx
  have hc : ∀ i x, x ∈ corners i → x ∈ allCorners := by
    intro i x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hnon : vertices.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨lo, hlo, hmin⟩ := vertices.exists_min_image f hnon
  obtain ⟨hi, hhi, hmax⟩ := vertices.exists_max_image f hnon
  have hlohi : lo ≠ hi := by
    intro h
    have hs : vertices ⊆ {lo} := by
      intro x hx
      have he : f x = f lo := le_antisymm (h ▸ hmax x hx) (hmin x hx)
      exact Finset.mem_singleton.mpr (hf (hv x hx) (hv lo hlo) he)
    have := Finset.card_le_card hs
    simp at this
    omega
  let middle := (vertices.erase lo).erase hi
  have ht : ∀ x ∈ middle, ∃ i, x ∈ corners i ∧
      (∃ a ∈ corners i, ∃ b ∈ corners i, f a < f x ∧ f x < f b) := by
    intro x hx
    have hxh := Finset.mem_erase.mp hx
    have hxl := Finset.mem_erase.mp hxh.2
    have hlow : f lo < f x := lt_of_le_of_ne (hmin x hxl.2)
      (fun h => hxl.1 (hf (hv x hxl.2) (hv lo hlo) h.symm))
    have hhigh : f x < f hi := lt_of_le_of_ne (hmax x hxl.2)
      (fun h => hxh.1 (hf (hv x hxl.2) (hv hi hhi) h))
    have hxe : x ∈ (hull vertices).extremePoints ℝ := hext.symm ▸ hxl.2
    obtain ⟨y, hy, hyf⟩ := OMA.P392596.same_slice f hlow hhigh
    have hsub : (vertices : Set Plane) ⊆ hull vertices := subset_convexHull ℝ _
    have hxy : x ≠ y := by
      intro h
      exact hxl.1 ((mem_extremePoints.mp hxe).2 lo (hsub hlo) hi (hsub hhi) (h ▸ hy)).1.symm
    have hP : openSegment ℝ x y ⊆ hull vertices :=
      (convex_convexHull ℝ _).openSegment_subset (hsub hxl.2)
        ((convex_convexHull ℝ _).openSegment_subset (hsub hlo) (hsub hhi) hy)
    let other := ⋃ i : {i : Fin m // x ∉ hull (corners i)}, hull (corners i)
    have hclosed : IsClosed other := isClosed_iUnion_of_finite fun i =>
      (corners i).finite_toSet.isClosed_convexHull ℝ
    have hxnot : x ∉ other := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact i.property hi
    have hclos : x ∈ closure (openSegment ℝ x y) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ x y)
    obtain ⟨z, hz, hznot⟩ : ∃ z ∈ openSegment ℝ x y, z ∉ other := by
      by_contra! h
      exact hxnot ((closure_minimal h hclosed) hclos)
    have hzf : f z = f x := by
      have hh : f z ∈ f.toAffineMap '' openSegment ℝ x y := ⟨z, hz, rfl⟩
      rw [image_openSegment, LinearMap.coe_toAffineMap, hyf] at hh
      simpa using hh
    have hzx : z ≠ x := fun h => hxy (left_mem_openSegment_iff.mp (h ▸ hz))
    have hzp := hP hz
    rw [hcover] at hzp
    obtain ⟨i, hiz⟩ := mem_iUnion.mp hzp
    have hix : x ∈ hull (corners i) := by
      by_contra h
      exact hznot (mem_iUnion.mpr ⟨⟨i, h⟩, hiz⟩)
    have hiP : hull (corners i) ⊆ hull vertices := by
      rw [hcover]
      exact subset_iUnion (fun j : Fin m => hull (corners j)) i
    have hxext : x ∈ (hull (corners i)).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset hiP ⟨hix, hxe⟩
    have hxc : x ∈ corners i := extremePoints_convexHull_subset hxext
    exact ⟨i, hxc, OMA.P392596.height_on_other_vertices f (corners i) x z
      hxc hiz hzx hzf (fun a ha b hb => hf (hc i a ha) (hc i b hb)) (htriangle i).1⟩
  choose tile htile hbetween using fun x : ↑middle => ht x x.property
  have hinj : Function.Injective tile := by
    intro x y h
    apply Subtype.ext
    exact OMA.P392596.unique_middle f (corners (tile x)) (htriangle (tile x)).1
      (htile x) (h ▸ htile y) (hbetween x) (h ▸ hbetween y)
  have hcount := Fintype.card_le_of_injective tile hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hcount
  have hhi' : hi ∈ vertices.erase lo := Finset.mem_erase.mpr ⟨Ne.symm hlohi, hhi⟩
  dsimp [middle] at hcount
  rw [Finset.card_erase_of_mem hhi', Finset.card_erase_of_mem hlo] at hcount
  omega
