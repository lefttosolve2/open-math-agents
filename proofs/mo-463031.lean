import OMAStatements.S_mo_463031

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  have hs : IsIso (Q.map ψ.s) := Localization.inverts Q P.isoModSerre _ ψ.hs
  have hφ : Q.map ψ.s ≫ φ = Q.map ψ.f := by
    rw [hψ, MorphismProperty.RightFraction.map_s_comp_map]
  refine ⟨ψ.X', ψ.s, ψ.f, ψ.hs, hφ, ?_, ?_⟩
  · have h0 : (Q.map (kernel.ι ψ.f) ≫ Q.map ψ.s) ≫ φ = 0 := by
      rw [Category.assoc, hφ, ← Q.map_comp, kernel.condition, Q.map_zero]
    refine ⟨h0, ⟨?_⟩⟩
    have := ObjectProperty.SerreClassLocalization.preservesKernel Q P ψ.f
    have hlim := isLimitOfHasKernelOfPreservesLimit Q ψ.f
    have hc : ∀ {W' : D} (g' : W' ⟶ Q.obj X), g' ≫ φ = 0 →
        (g' ≫ inv (Q.map ψ.s)) ≫ Q.map ψ.f = 0 := by
      intro W' g' h
      rw [Category.assoc, ← hφ, IsIso.inv_hom_id_assoc, h]
    refine KernelFork.IsLimit.ofι _ h0
      (fun g' h => (KernelFork.IsLimit.lift' hlim _ (hc g' h)).1) ?_ ?_
    · intro W' g' h
      have := (KernelFork.IsLimit.lift' hlim _ (hc g' h)).2
      simp only [Fork.ι_ofι] at this
      rw [← Category.assoc, this, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro W' g' h m hm
      apply Fork.IsLimit.hom_ext hlim
      have := (KernelFork.IsLimit.lift' hlim _ (hc g' h)).2
      simp only [Fork.ι_ofι] at this ⊢
      rw [this, ← hm, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · have h0 : φ ≫ Q.map (cokernel.π ψ.f) = 0 := by
      rw [← cancel_epi (Q.map ψ.s), ← Category.assoc, hφ, ← Q.map_comp, cokernel.condition,
        Q.map_zero, comp_zero]
    refine ⟨h0, ⟨?_⟩⟩
    have := ObjectProperty.SerreClassLocalization.preservesCokernel Q P ψ.f
    have hcol := isColimitOfHasCokernelOfPreservesColimit Q ψ.f
    have hc : ∀ {Z' : D} (g' : Q.obj Y ⟶ Z'), φ ≫ g' = 0 → Q.map ψ.f ≫ g' = 0 := by
      intro Z' g' h
      rw [← hφ, Category.assoc, h, comp_zero]
    refine CokernelCofork.IsColimit.ofπ _ h0
      (fun g' h => (CokernelCofork.IsColimit.desc' hcol _ (hc g' h)).1) ?_ ?_
    · intro Z' g' h
      have := (CokernelCofork.IsColimit.desc' hcol _ (hc g' h)).2
      simpa only [Cofork.π_ofπ] using this
    · intro Z' g' h m hm
      apply Cofork.IsColimit.hom_ext hcol
      have := (CokernelCofork.IsColimit.desc' hcol _ (hc g' h)).2
      simp only [Cofork.π_ofπ] at this ⊢
      rw [this, hm]
