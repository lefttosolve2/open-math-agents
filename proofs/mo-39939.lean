import OMAStatements.S_mo_39939

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I
  let U : X.Opens := ⨆ f : I, X.basicOpen (f : Γ(X, ⊤))
  let res := X.presheaf.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
  let s : Set Γ(X, U) := res '' (I : Set Γ(X, ⊤))
  change IsAffineOpen U ↔ Ideal.map res.hom I = ⊤
  have hbasic (f : I) : X.basicOpen (res f) = X.basicOpen (f : Γ(X, ⊤)) := by
    rw [Scheme.basicOpen_res, inf_eq_right]
    exact le_iSup (fun g : I => X.basicOpen (g : Γ(X, ⊤))) f
  have hcover : ⨆ f : s, X.basicOpen (f : Γ(X, U)) = U := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le f.1) ?_
    refine iSup_le fun f => ?_
    rw [← hbasic f]
    exact le_iSup (fun g : s => X.basicOpen (g : Γ(X, U))) ⟨res f, ⟨f, f.2, rfl⟩⟩
  have hspan : Ideal.span s = Ideal.map res.hom I := by
    change Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) = _
    rw [← Ideal.map_span, Ideal.span_eq]
  constructor
  · intro h
    rw [← hspan]
    exact h.iSup_basicOpen_eq_self_iff.mp hcover
  · intro h
    apply isAffineOpen_of_isAffineOpen_basicOpen U s (hspan.trans h)
    rintro _ ⟨f, hf, rfl⟩
    rw [hbasic ⟨f, hf⟩]
    exact (isAffineOpen_top X).basicOpen f
