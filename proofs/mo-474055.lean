import OMAStatements.S_mo_474055

open Set

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR, _, f, hsur, horder⟩
    let D : Set X := {x | R x x}
    have hD : IsClosed D :=
      hR.preimage (continuous_id.prodMk continuous_id)
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    letI t := TopologicalSpace.coinduced f inferInstance
    change D → P at f
    have hf : Continuous f := continuous_coinduced_rng
    let S : Set (D × D) := {xy | R xy.1.val xy.2.val}
    have hS : IsClosed S :=
      hR.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    let E : Set (D × D) := {xy | f xy.1 = f xy.2}
    have hE : IsClosed E := by
      have he : E = S ∩ Prod.swap ⁻¹' S := by
        ext xy
        change f xy.1 = f xy.2 ↔ R xy.1.val xy.2.val ∧ R xy.2.val xy.1.val
        rw [horder, horder, le_antisymm_iff]
      rw [he]
      exact hS.inter (hS.preimage continuous_swap)
    have hclosed : IsClosedMap f := by
      intro C hC
      apply isClosed_coinduced.mpr
      have he : f ⁻¹' (f '' C) =
          Prod.fst '' (E ∩ Prod.snd ⁻¹' C) := by
        ext x
        constructor
        · rintro ⟨y, hy, he⟩
          exact ⟨(x, y), ⟨he.symm, hy⟩, rfl⟩
        · rintro ⟨⟨u, y⟩, ⟨he, hy⟩, rfl⟩
          exact ⟨y, hy, he.symm⟩
      rw [he]
      exact isClosedMap_fst_of_compactSpace _ (hE.inter (hC.preimage continuous_snd))
    have hT2 : T2Space P := by
      constructor
      intro a b hab
      obtain ⟨x, hx⟩ := hsur a
      obtain ⟨y, hy⟩ := hsur b
      have hCa : IsClosed (f ⁻¹' {a}) := by
        rw [← hx]
        exact hE.preimage (continuous_id.prodMk continuous_const)
      have hCb : IsClosed (f ⁻¹' {b}) := by
        rw [← hy]
        exact hE.preimage (continuous_id.prodMk continuous_const)
      have hCd : Disjoint (f ⁻¹' {a}) (f ⁻¹' {b}) := by
        rw [Set.disjoint_left]
        intro z hz hz'
        exact hab (hz.symm.trans hz')
      obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact hCa.isCompact hCb.isCompact hCd
      refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
        (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
      · rintro ⟨z, hz, he⟩
        exact hz (haU he)
      · rintro ⟨z, hz, he⟩
        exact hz (hbV he)
      · rw [Set.disjoint_left]
        intro c hc hc'
        obtain ⟨z, rfl⟩ := hsur c
        have hzU : z ∈ U := by
          by_contra hz
          exact hc ⟨z, hz, rfl⟩
        have hzV : z ∈ V := by
          by_contra hz
          exact hc' ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp hUV hzU hzV
    letI := hT2
    refine ⟨D, t, hD, hT2, ?_, f, hf, hsur⟩
    have hi : {uv : P × P | uv.1 ≤ uv.2} = (Prod.map f f) '' S := by
      ext uv
      obtain ⟨u, hu⟩ := hsur uv.1
      obtain ⟨v, hv⟩ := hsur uv.2
      constructor
      · intro h
        refine ⟨(u, v), (horder _ _).mpr ?_, Prod.ext hu hv⟩
        change uv.1 ≤ uv.2 at h
        simpa only [hu, hv] using h
      · rintro ⟨⟨u', v'⟩, h, rfl⟩
        exact (horder _ _).mp h
    rw [hi]
    exact (hS.isCompact.image (hf.prodMap hf)).isClosed
  · rintro ⟨D, t, hD, hT2, hOrder, f, hf, hsur⟩
    letI := t
    letI := hT2
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    let R (x y : X) := ∃ hx : x ∈ D, ∃ hy : y ∈ D, f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    have hdiag (x : X) : R x x ↔ x ∈ D :=
      ⟨fun ⟨hx, _, _⟩ => hx, fun hx => ⟨hx, hx, le_rfl⟩⟩
    refine ⟨R, ?_, ?_, fun x => f ⟨x, (hdiag x).mp x.property⟩, ?_, ?_⟩
    · let C : Set (D × D) := {xy | f xy.1 ≤ f xy.2}
      have hC : IsClosed C := hOrder.preimage (hf.prodMap hf)
      have he : {xy : X × X | R xy.1 xy.2} = (Prod.map Subtype.val Subtype.val) '' C := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨hx, hy, h⟩
          exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), h, rfl⟩
        · rintro ⟨⟨x', y'⟩, h, heq⟩
          rw [← heq]
          exact ⟨x'.property, y'.property, h⟩
      rw [he]
      exact (hC.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
    · rintro x y z ⟨hx, hy, h₁⟩ ⟨_, hz, h₂⟩
      exact ⟨hx, hz, h₁.trans h₂⟩
    · intro p
      obtain ⟨x, hx⟩ := hsur p
      exact ⟨⟨x, (hdiag x).mpr x.property⟩, hx⟩
    · intro x y
      exact ⟨fun ⟨_, _, h⟩ => h,
        fun h => ⟨(hdiag x).mp x.property, (hdiag y).mp y.property, h⟩⟩
