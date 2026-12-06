import OMAStatements.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Proof that the empty-pullback condition on étale monomorphisms into a scheme `S`
is equivalent to `PreirreducibleSpace S`, using `IsOpenImmersion.of_flat_of_mono` to identify
étale monomorphisms with open immersions (`S.Opens`). -/
theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  constructor
  · intro hS A B f g _ _ _ _
    have : IsOpenImmersion f := IsOpenImmersion.of_flat_of_mono f
    have : IsOpenImmersion g := IsOpenImmersion.of_flat_of_mono g
    rw [AlgebraicGeometry.isInitial_iff_isEmpty, AlgebraicGeometry.isInitial_iff_isEmpty,
      AlgebraicGeometry.isInitial_iff_isEmpty, AlgebraicGeometry.Scheme.isEmpty_pullback_iff]
    constructor
    · intro hdisj
      have hU : IsOpen (Set.range ⇑f) := f.opensRange.isOpen
      have hV : IsOpen (Set.range ⇑g) := g.opensRange.isOpen
      by_contra hne
      push Not at hne
      rcases hne with ⟨hA, hB⟩
      have hneA : (Set.univ ∩ Set.range ⇑f).Nonempty := by
        rw [Set.univ_inter]
        obtain ⟨a⟩ := hA
        exact ⟨f a, a, rfl⟩
      have hneB : (Set.univ ∩ Set.range ⇑g).Nonempty := by
        rw [Set.univ_inter]
        obtain ⟨b⟩ := hB
        exact ⟨g b, b, rfl⟩
      have hinter := hS.isPreirreducible_univ (Set.range ⇑f) (Set.range ⇑g) hU hV hneA hneB
      rw [Set.univ_inter] at hinter
      exact hdisj.notMem_of_mem_left hinter.choose_spec.1 hinter.choose_spec.2
    · intro h
      rcases h with hA | hB
      · simp [Set.range_eq_empty_iff.mpr hA]
      · simp [Set.range_eq_empty_iff.mpr hB]
  · intro h
    refine ⟨fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ => ?_⟩
    let U' : S.Opens := ⟨U, hU⟩
    let V' : S.Opens := ⟨V, hV⟩
    have hiff := h (↑U') (↑V') U'.ι V'.ι
    rw [AlgebraicGeometry.isInitial_iff_isEmpty, AlgebraicGeometry.isInitial_iff_isEmpty,
      AlgebraicGeometry.isInitial_iff_isEmpty, AlgebraicGeometry.Scheme.isEmpty_pullback_iff] at hiff
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.univ_inter] at hempty
    have hdisjUV : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr hempty
    have hdisj : Disjoint (Set.range ⇑U'.ι) (Set.range ⇑V'.ι) := by
      refine hdisjUV.mono ?_ ?_
      · intro z hz
        have : z ∈ (Scheme.Hom.opensRange U'.ι : Set S) := hz
        simpa [U'] using this
      · intro z hz
        have : z ∈ (Scheme.Hom.opensRange V'.ι : Set S) := hz
        simpa [V'] using this
    rcases hiff.mp hdisj with hA | hB
    · have hne : Nonempty ↥(↑U' : Scheme) := (Scheme.Opens.nonempty_iff U').mpr ⟨x, hxU⟩
      exact hne.elim fun a => hA.false a
    · have hne : Nonempty ↥(↑V' : Scheme) := (Scheme.Opens.nonempty_iff V').mpr ⟨y, hyV⟩
      exact hne.elim fun b => hB.false b
