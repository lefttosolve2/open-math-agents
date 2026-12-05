import OMAStatements.S_mo_288073

-- Problem: Universal vectorial bi-extension as a scheme
-- Upstream: formal-conjectures statements/mo-288073.lean:0 (declaration OMA.S_mo_288073.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The image of the closed immersion `z` is closed, so its complement `U` is an open subscheme of
`L`. Take `Q = E ×_B U` (the pullback of `e` along `U ↪ L → B`). A map `b : T → L` avoiding
the image of `z` factors uniquely through the open immersion `U ↪ L`, and the pullback's
universal property does the rest.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_288073.main := by
  intro B L E q z hz e
  have hclosed : IsClosed (Set.range z) := z.isClosedEmbedding.isClosed_range
  let U : L.Opens := ⟨(Set.range z)ᶜ, hclosed.isOpen_compl⟩
  refine ⟨pullback e (U.ι ≫ q), pullback.fst _ _, pullback.snd _ _ ≫ U.ι, ?_, ?_, ?_⟩
  · rw [pullback.condition, Category.assoc]
  · intro x
    have hx : (pullback.snd e (U.ι ≫ q) ≫ U.ι) x ∈ U := by
      rw [Scheme.Hom.comp_apply]
      exact (pullback.snd e (U.ι ≫ q) x).2
    exact hx
  · intro T a b hab hb
    have hsub : Set.range b ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hb x
    let b' : T ⟶ U := IsOpenImmersion.lift U.ι b hsub
    have hb' : b' ≫ U.ι = b := IsOpenImmersion.lift_fac _ _ _
    have hcond : a ≫ e = b' ≫ U.ι ≫ q := by rw [hab, ← Category.assoc, hb']
    refine ⟨pullback.lift a b' hcond, ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · rw [← Category.assoc, pullback.lift_snd, hb']
    · rintro h' ⟨h1, h2⟩
      apply pullback.hom_ext
      · rw [h1, pullback.lift_fst]
      · rw [pullback.lift_snd]
        apply (cancel_mono U.ι).mp
        rw [Category.assoc, h2, hb']
