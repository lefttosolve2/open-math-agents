import OMAStatements.S_mo_85040

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  open OMA.S_mo_85040 Set in
  constructor
  · intro G _ _ _ f
    let P (n : ℤ) (x : G) := x ^ n
    constructor
    · rintro ⟨hf,h⟩
      refine ⟨hf,fun S => ?_⟩
      let R (g : G → G) (x : S) := g x
      have hR : Continuous R := continuous_pi fun x => continuous_apply (x : G)
      have hh := image_closure_subset_closure_image (s := range P) hR (mem_image_of_mem R h)
      simpa only [← Set.range_comp,Function.comp_def,P,R] using hh
    · rintro ⟨hf,h⟩
      refine ⟨hf,?_⟩
      apply mem_closure_iff.2
      intro U hU hfU
      obtain ⟨S,W,hW,hsub⟩ := isOpen_pi_iff.mp hU f hfU
      let T : Set (S → G) := univ.pi (fun x : S => W x)
      have hT : IsOpen T := isOpen_set_pi (Set.toFinite _) fun x _ => (hW x x.property).1
      have hTf : (fun x : S => f x) ∈ T := fun x _ => (hW x x.property).2
      obtain ⟨g,hg,⟨n,rfl⟩⟩ := mem_closure_iff.mp (h S) T hT hTf
      refine ⟨P n,hsub ?_,mem_range_self n⟩
      intro x hx
      exact hg ⟨x,hx⟩ (mem_univ _)
  · intro G _ _ _ Y _ k
    have he : Continuous k ↔ Continuous (fun y => (k y).val) := continuous_induced_rng
    rw [he]
    exact continuous_pi_iff
