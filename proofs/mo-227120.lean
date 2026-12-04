import OMAStatements.S_mo_227120

open OMA.S_mo_227120 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  classical
  intro A B _ _ P part
  have memRect {r : Finset (A × B)} (hne : r.Nonempty) (hr : r ⊆ P)
      {a : Finset A} {b : Finset B} (hab : r = a ×ˢ b) : r ∈ rectangles P := by
    obtain ⟨⟨u,v⟩,hp⟩ := hne
    subst r
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩,rfl⟩,⟨_,hp⟩,hr⟩
    · exact fun x hx => mem_image.mpr ⟨(x,v),hr (mem_product.mpr ⟨hx,hv⟩),rfl⟩
    · exact fun y hy => mem_image.mpr ⟨(u,y),hr (mem_product.mpr ⟨hu,hy⟩),rfl⟩
  let family : Finset (Finset (A × B)) := P.image (fun p => {p})
  have hfeas : feasible P part family := by
    constructor
    · ext ⟨a,b⟩; simp [family]
    · intro _ r hr s hs hne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hr
      obtain ⟨v,_,rfl⟩ := mem_image.mp hs
      simpa using hne
  have hsizes {F : Finset (Finset (A × B))} (hr : F ⊆ rectangles P) (hf : feasible P part F) :
      F.card ∈ sizes P part := mem_image.mpr ⟨F,mem_filter.mpr ⟨mem_powerset.mpr hr,hf⟩,rfl⟩
  have hsub : family ⊆ rectangles P := by
    intro r hr
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hr
    apply memRect (singleton_nonempty _) (singleton_subset_iff.mpr hp) (a := {x}) (b := {y})
    simp
  have hn : (sizes P part).Nonempty := ⟨family.card,hsizes hsub hfeas⟩
  rw [show minimum P part = (sizes P part).min' hn by simp [minimum,hn]]
  constructor
  · obtain ⟨F,hF,he⟩ := mem_image.mp (min'_mem _ hn)
    obtain ⟨hs,hf⟩ := mem_filter.mp hF
    exact ⟨F,mem_powerset.mp hs,hf,he⟩
  · intro F hrect hf
    apply min'_le
    apply hsizes _ hf
    intro r hr
    obtain ⟨hne,a,b,hab⟩ := hrect r hr
    exact memRect hne (by intro x hx; rw [← hf.1]; exact mem_biUnion.mpr ⟨r,hr,hx⟩) hab
