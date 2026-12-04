import OMAStatements.S_mo_227120
import Mathlib

/-!
Every nonempty product a ×ˢ b contained in the point set is one of the enumerated rectangles,
so any feasible family of products has its size among the enumerated sizes, which bounds the
minimum. The family of singletons is a feasible partition, so the sizes are nonempty and the
minimum is attained by some enumerated family.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  have R : ∀ (a : Finset A) (b : Finset B), (a ×ˢ b).Nonempty → a ×ˢ b ⊆ points →
      a ×ˢ b ∈ OMA.S_mo_227120.rectangles points := by
    intro a b hne hsub
    obtain ⟨⟨x0, y0⟩, h0⟩ := hne
    rw [Finset.mem_product] at h0
    unfold OMA.S_mo_227120.rectangles
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(a, b), ?_, rfl⟩, ⟨(x0, y0), Finset.mem_product.mpr h0⟩, hsub⟩
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · intro x hx
      exact Finset.mem_image.mpr ⟨(x, y0), hsub (Finset.mem_product.mpr ⟨hx, h0.2⟩), rfl⟩
    · intro y hy
      exact Finset.mem_image.mpr ⟨(x0, y), hsub (Finset.mem_product.mpr ⟨h0.1, hy⟩), rfl⟩
  have memsizes : ∀ family : Finset (Finset (A × B)),
      family ⊆ OMA.S_mo_227120.rectangles points →
      OMA.S_mo_227120.feasible points partition family →
      family.card ∈ OMA.S_mo_227120.sizes points partition := by
    intro family h1 h2
    unfold OMA.S_mo_227120.sizes
    exact Finset.mem_image.mpr ⟨family, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩, rfl⟩
  have F0mem : (points.image (fun pt => ({pt} : Finset (A × B)))).card ∈
      OMA.S_mo_227120.sizes points partition := by
    apply memsizes
    · intro r hr
      obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hr
      have e : ({pt} : Finset (A × B)) = {pt.1} ×ˢ {pt.2} :=
        Finset.singleton_product_singleton.symm
      rw [e]
      apply R
      · rw [← e]
        exact Finset.singleton_nonempty pt
      · rw [← e]
        exact Finset.singleton_subset_iff.mpr hpt
    · constructor
      · ext q
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨r, hr, hq⟩
          obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hr
          obtain rfl := Finset.mem_singleton.mp hq
          exact hpt
        · intro hq
          exact ⟨{q}, Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_singleton_self q⟩
      · intro _ r hr s hs hrs
        obtain ⟨p1, _, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨p2, _, rfl⟩ := Finset.mem_image.mp hs
        rw [Finset.disjoint_singleton]
        intro h
        exact hrs (by rw [h])
  have hne : (OMA.S_mo_227120.sizes points partition).Nonempty := ⟨_, F0mem⟩
  refine ⟨?_, ?_⟩
  · have hm := Finset.min'_mem _ hne
    unfold OMA.S_mo_227120.sizes at hm
    obtain ⟨family, hfam, hcard⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter, Finset.mem_powerset] at hfam
    refine ⟨family, hfam.1, hfam.2, ?_⟩
    unfold OMA.S_mo_227120.minimum
    rw [dif_pos hne]
    exact hcard
  · intro family hrect hF
    have hsub : family ⊆ OMA.S_mo_227120.rectangles points := by
      intro r hr
      obtain ⟨hne', a, b, rfl⟩ := hrect r hr
      have := Finset.subset_biUnion_of_mem id hr
      rw [hF.1] at this
      exact R a b hne' this
    have hm := memsizes family hsub hF
    unfold OMA.S_mo_227120.minimum
    rw [dif_pos hne]
    exact Finset.min'_le _ _ hm
