import OMAStatements.S_mo_474055

open Set

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R,hR,_,f,hfs,hfR⟩
    let D : Set X := {x | R x x}
    change D → P at f
    have hD : IsClosed D := hR.preimage (continuous_id.prodMk continuous_id)
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    let t : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    letI : TopologicalSpace P := t
    have hf : Continuous f := continuous_coinduced_rng
    let A : Set (D × D) := {xy | R xy.1.val xy.2.val}
    have hA : IsClosed A := hR.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    let E : Set (D × D) := {xy | f xy.1 = f xy.2}
    have hE : IsClosed E := by
      have e : E = A ∩ Prod.swap ⁻¹' A := by
        ext xy
        exact ⟨fun h => ⟨(hfR _ _).mpr h.le, (hfR _ _).mpr h.ge⟩,
          fun h => le_antisymm ((hfR _ _).mp h.1) ((hfR _ _).mp h.2)⟩
      rw [e]
      exact hA.inter (hA.preimage continuous_swap)
    have hfcl : IsClosedMap f := by
      intro s hs
      apply isClosed_coinduced.mpr
      have he : f ⁻¹' (f '' s) = Prod.fst '' (E ∩ Prod.snd ⁻¹' s) := by
        ext x
        constructor
        · rintro ⟨y,hy,hxy⟩
          exact ⟨(x,y),⟨hxy.symm,hy⟩,rfl⟩
        · rintro ⟨⟨a,b⟩,⟨hab,hb⟩,rfl⟩
          exact ⟨b,hb,hab.symm⟩
      rw [he]
      exact isClosedMap_fst_of_compactSpace _ (hE.inter (hs.preimage continuous_snd))
    have hpr : IsProperMap f := by
      refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf,hfcl,fun y => ?_⟩
      obtain ⟨x,rfl⟩ := hfs y
      exact (hE.preimage (continuous_id.prodMk continuous_const)).isCompact
    let F : D × D → P × P := Prod.map f f
    have hF : IsClosedMap F := (hpr.prodMap hpr).isClosedMap
    have eE : F '' E = diagonal P := by
      ext ⟨a,b⟩
      constructor
      · rintro ⟨⟨x,y⟩,hxy,ee⟩
        have e₁ := congrArg Prod.fst ee
        have e₂ := congrArg Prod.snd ee
        change f x = a at e₁
        change f y = b at e₂
        exact e₁.symm.trans (hxy.trans e₂)
      · intro hab
        change a = b at hab
        subst b
        obtain ⟨x,rfl⟩ := hfs a
        exact ⟨(x,x),rfl,rfl⟩
    have eA : F '' A = {uv : P × P | uv.1 ≤ uv.2} := by
      ext ⟨a,b⟩
      constructor
      · rintro ⟨⟨x,y⟩,hxy,ee⟩
        have e₁ := congrArg Prod.fst ee
        have e₂ := congrArg Prod.snd ee
        change f x = a at e₁
        change f y = b at e₂
        simpa [e₁,e₂] using (hfR x y).mp hxy
      · intro hab
        obtain ⟨x,rfl⟩ := hfs a
        obtain ⟨y,rfl⟩ := hfs b
        exact ⟨(x,y),(hfR x y).mpr hab,rfl⟩
    exact ⟨D,t,hD,t2_iff_isClosed_diagonal.mpr (eE ▸ hF _ hE),eA ▸ hF _ hA,f,hf,hfs⟩
  · rintro ⟨D,t,hD,hT,hL,f,hf,hfs⟩
    letI : TopologicalSpace P := t
    letI : T2Space P := hT
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    let F : D × D → X × X := fun p => (p.1.val,p.2.val)
    let A : Set (D × D) := {p | f p.1 ≤ f p.2}
    have hA : IsClosed A := hL.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
    have hF : Continuous F := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    let R (x y : X) : Prop := (x,y) ∈ F '' A
    have hR {x y : X} : R x y ↔ ∃ hx : x ∈ D, ∃ hy : y ∈ D, f ⟨x,hx⟩ ≤ f ⟨y,hy⟩ := by
      constructor
      · rintro ⟨⟨a,b⟩,h,ee⟩
        have e₁ : a.val = x := congrArg Prod.fst ee
        have e₂ : b.val = y := congrArg Prod.snd ee
        subst x
        subst y
        exact ⟨a.property,b.property,h⟩
      · rintro ⟨hx,hy,h⟩
        exact ⟨(⟨x,hx⟩,⟨y,hy⟩),h,rfl⟩
    have hRR (x : X) : R x x ↔ x ∈ D :=
      ⟨fun hx => (hR.mp hx).choose, fun hx => hR.mpr ⟨hx,hx,le_rfl⟩⟩
    refine ⟨R,(hA.isCompact.image hF).isClosed, ?_,
      fun x => f ⟨x.val,(hRR x.val).mp x.property⟩, ?_, ?_⟩
    · intro x y z h₁ h₂
      obtain ⟨hx,hy,e₁⟩ := hR.mp h₁
      obtain ⟨_,hz,e₂⟩ := hR.mp h₂
      exact hR.mpr ⟨hx,hz,e₁.trans e₂⟩
    · intro y
      obtain ⟨⟨x,hx⟩,rfl⟩ := hfs y
      exact ⟨⟨x,(hRR x).mpr hx⟩,rfl⟩
    · intro x y
      constructor
      · intro h
        obtain ⟨_,_,hh⟩ := hR.mp h
        exact hh
      · intro h
        exact hR.mpr ⟨_,_,h⟩
