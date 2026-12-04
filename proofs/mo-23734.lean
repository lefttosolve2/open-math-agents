import OMAStatements.S_mo_23734

open OMA.S_mo_23734 Set

theorem OMA.solution : type_of% @OMA.S_mo_23734.main := by
  intro X _ T T' h hc k E R hE hR
  let E' := (h.prodCongr h) '' E
  have hci : Function.Semiconj h T.symm T'.symm := fun x => by
    apply T'.injective
    simpa using (hc (T.symm x)).symm
  have hp (x y : X) : (h x, h y) ∈ E' ↔ (x,y) ∈ E :=
    (h.prodCongr h).injective.mem_set_image (s := E) (a := (x,y))
  have pla (S S' : X ≃ₜ X) (hs : Function.Semiconj h S S') (A : Set X) (x y : X) :
      h y ∈ plaque S' E' (h '' A) (h x) ↔ y ∈ plaque S E A x := by
    change (_ ∧ ∀ n : ℕ, _) ↔ (_ ∧ ∀ n : ℕ, _)
    rw [h.injective.mem_set_image]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro n
    rw [← hs.iterate_right n x, ← hs.iterate_right n y]
    exact hp _ _
  have pf := pla T T' hc
  have pb := pla T.symm T'.symm hci
  obtain ⟨ho, hrefl, hsym, he⟩ := hE
  obtain ⟨hcov, hreg, hdis, hlocal, hdyn⟩ := hR
  refine ⟨⟨(h.prodCongr h).isOpenMap E ho, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := h.surjective x
    exact (hp _ _).2 (hrefl x)
  · intro x y
    obtain ⟨x,rfl⟩ := h.surjective x
    obtain ⟨y,rfl⟩ := h.surjective y
    exact fun hh => (hp _ _).2 (hsym _ _ ((hp _ _).1 hh))
  · intro x y
    obtain ⟨x,rfl⟩ := h.surjective x
    obtain ⟨y,rfl⟩ := h.surjective y
    intro hx hy
    apply congrArg h
    apply he x y
    · apply (pf univ x y).1
      simpa [E', image_univ_of_surjective h.surjective] using hx
    · apply (pb univ x y).1
      simpa [E', image_univ_of_surjective h.surjective] using hy
  · intro x
    obtain ⟨x,rfl⟩ := h.surjective x
    obtain ⟨i,hi⟩ := hcov x
    exact ⟨i, mem_image_of_mem _ hi⟩
  · intro i
    exact ⟨(hreg i).1.image _, by rw [← h.image_interior, ← h.image_closure, (hreg i).2]⟩
  · intro i j hij
    rw [← h.image_interior, ← h.image_interior]
    exact (hdis i j hij).image h.injective.injOn (subset_univ _) (subset_univ _)
  · rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨he',z,hz,hu⟩ := hlocal i x hx y hy
    refine ⟨(hp _ _).2 he', h z, ⟨(pf _ _ _).2 hz.1, (pb _ _ _).2 hz.2⟩, ?_⟩
    intro u hmem
    obtain ⟨u,rfl⟩ := h.surjective u
    exact congrArg h (hu u ⟨(pf _ _ _).1 hmem.1,(pb _ _ _).1 hmem.2⟩)
  · intro i j x
    obtain ⟨x,rfl⟩ := h.surjective x
    rw [← hc x, ← h.image_interior, ← h.image_interior,
      h.injective.mem_set_image, h.injective.mem_set_image]
    intro hx hy
    obtain ⟨h₁,h₂⟩ := hdyn i j x hx hy
    constructor
    · intro y hmem
      obtain ⟨y,rfl⟩ := h.surjective y
      rw [← hc y]
      exact (pf _ _ _).2 (h₁ _ ((pf _ _ _).1 hmem))
    · intro y hmem
      obtain ⟨y,rfl⟩ := h.surjective y
      rw [← hci y]
      exact (pb _ _ _).2 (h₂ _ ((pb _ _ _).1 hmem))
  · intro δ hδ hdist i
    apply Metric.hausdorffDist_le_of_mem_dist hδ
    · exact fun x hx => ⟨h x, mem_image_of_mem _ hx, hdist x⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simpa [dist_comm] using hdist x⟩
