import OMAStatements.S_mo_39939

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I U res
  have hle : ∀ f ∈ I, X.basicOpen (f : Γ(X, ⊤)) ≤ U := fun f hf =>
    le_iSup (fun g : I => X.basicOpen (g : Γ(X, ⊤))) ⟨f, hf⟩
  have hb : ∀ f ∈ I, X.basicOpen (res f) = X.basicOpen (f : Γ(X, ⊤)) := by
    intro f hf
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr (hle f hf)
  have hmap : Ideal.map res.hom I = Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) := rfl
  rw [hmap]
  constructor
  · intro hU
    rw [← hU.self_le_iSup_basicOpen_iff]
    refine iSup_le fun g => ?_
    rw [← hb g.1 g.2]
    exact le_iSup (fun h : (res.hom '' (I : Set Γ(X, ⊤))) => X.basicOpen h.1)
      ⟨res.hom g.1, ⟨g.1, g.2, rfl⟩⟩
  · intro hs
    refine isAffineOpen_of_isAffineOpen_basicOpen U _ hs ?_
    rintro _ ⟨f, hf, rfl⟩
    have := hb f hf
    simp only at this ⊢
    rw [show X.basicOpen (res.hom f) = X.basicOpen (res f) from rfl, this]
    exact (isAffineOpen_top X).basicOpen f
