import OMAStatements.S_mo_39939

namespace OMA.X_mo_39939

open AlgebraicGeometry CategoryTheory Opposite

theorem X_main : ∀ (X : Scheme) [IsAffine X] (I : Ideal Γ(X, ⊤)),
    let U : X.Opens := ⨆ f : I, X.basicOpen (f : Γ(X, ⊤))
    let res := X.presheaf.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
    IsAffineOpen U ↔ Ideal.map res.hom I = ⊤ := by
  intro X _ I U res
  have hle : ∀ f ∈ I, X.basicOpen f ≤ U := fun f hf ↦
    le_iSup (fun g : I ↦ X.basicOpen (g : Γ(X, ⊤))) ⟨f, hf⟩
  have hbo : ∀ f ∈ I, X.basicOpen (res.hom f) = X.basicOpen f := by
    intro f hf
    show X.basicOpen (X.presheaf.map _ f) = _
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.2 (hle f hf)
  have hmap : Ideal.map res.hom I = Ideal.span (res.hom '' I) := rfl
  constructor
  · intro hU
    rw [hmap, ← hU.iSup_basicOpen_eq_self_iff]
    apply le_antisymm
    · exact iSup_le fun g ↦ X.basicOpen_le _
    · refine iSup_le fun f ↦ ?_
      have hf : res.hom f.1 ∈ res.hom '' I := ⟨f.1, f.2, rfl⟩
      calc X.basicOpen (f : Γ(X, ⊤)) = X.basicOpen (res.hom f.1) := (hbo f.1 f.2).symm
        _ ≤ ⨆ g : (res.hom '' I : Set Γ(X, U)), X.basicOpen (g : Γ(X, U)) :=
          le_iSup (fun g : (res.hom '' I : Set Γ(X, U)) ↦ X.basicOpen (g : Γ(X, U))) ⟨_, hf⟩
  · intro h
    rw [hmap] at h
    apply isAffineOpen_of_isAffineOpen_basicOpen U _ h
    rintro _ ⟨f, hf, rfl⟩
    rw [hbo f hf]
    exact (isAffineOpen_top X).basicOpen f

end OMA.X_mo_39939

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := OMA.X_mo_39939.X_main
