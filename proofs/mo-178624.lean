import OMAStatements.S_mo_178624

theorem OMA.solution : type_of% @OMA.S_mo_178624.main := by
  intro A _ G _
  have hp : ∀ x : A, ((GradedRing.projZeroRingHom' G x : G 0) : A) = DirectSum.decompose G x 0 := by
    intro x; rfl
  refine ⟨GradedRing.projZeroRingHom' G, GradedRing.projZeroRingHom'_surjective G, ?_, ?_, ?_,
    ⟨RingHom.quotientKerEquivOfSurjective (GradedRing.projZeroRingHom'_surjective G)⟩, ?_⟩
  · intro x; exact GradedRing.projZeroRingHom'_apply_coe G x
  · intro n hn x hx
    apply Subtype.ext
    rw [hp]
    have := DirectSum.decompose_of_mem_ne G hx (Nat.pos_iff_ne_zero.mp hn)
    simpa using this
  · intro x
    rw [← Subtype.coe_inj, hp]
    simp
  · letI := Module.compHom (G 0) (GradedRing.projZeroRingHom' G)
    refine ⟨fun a x => rfl, ?_, ?_⟩
    · intro n m a ha x h0 h1
      by_cases hm : m = 0
      · subst hm
        have hn : n ≠ 0 := by simpa using h1
        show GradedRing.projZeroRingHom' G a * x = 0
        have : GradedRing.projZeroRingHom' G a = 0 := by
          apply Subtype.ext
          rw [hp]
          simpa using DirectSum.decompose_of_mem_ne G ha hn
        rw [this, zero_mul]
      · have : x = 0 := h0 hm
        subst this
        exact smul_zero _
    · have : RingHomSurjective (GradedRing.projZeroRingHom' G) :=
        ⟨GradedRing.projZeroRingHom'_surjective G⟩
      let e : G 0 →ₛₗ[GradedRing.projZeroRingHom' G] G 0 :=
        { AddMonoidHom.id (G 0) with map_smul' := fun _ _ => rfl }
      rw [IsSemisimpleRing, e.isSemisimpleModule_iff_of_bijective Function.bijective_id]
