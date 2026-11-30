import OMAStatements.S_mo_463031

open CategoryTheory CategoryTheory.Limits ObjectProperty.SerreClassLocalization

theorem OMA.solution : type_of% @OMA.S_mo_463031.main := by
  intro C _ _ D _ _ P _ Q _ _ X Y φ
  obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q P.isoModSerre φ
  have hs := Localization.inverts Q P.isoModSerre _ ψ.hs
  let e := asIso (Q.map ψ.s)
  have he : Q.map ψ.s ≫ φ = Q.map ψ.f := by
    rw [hψ, MorphismProperty.RightFraction.map_s_comp_map]
  have hk := preservesKernel Q P ψ.f
  have hc := preservesCokernel Q P ψ.f
  have hkl := KernelFork.mapIsLimit _ (kernelIsKernel ψ.f) Q
  have hcl := CokernelCofork.mapIsColimit _ (cokernelIsCokernel ψ.f) Q
  refine ⟨_, ψ.s, ψ.f, ψ.hs, he, ⟨?_, ⟨?_⟩⟩, ⟨?_, ⟨?_⟩⟩⟩
  · rw [Category.assoc, he, ← Q.map_comp, kernel.condition, Q.map_zero]
  · exact IsKernel.ofIso _ hkl _ e (Iso.refl _) (Iso.refl _) (by simpa [e] using he)
      (by change 𝟙 _ ≫ (Q.map (kernel.ι ψ.f) ≫ Q.map ψ.s) = _; rw [Category.id_comp]; rfl)
  · rw [← cancel_epi (Q.map ψ.s), ← Category.assoc, he, ← Q.map_comp, cokernel.condition,
      Q.map_zero, comp_zero]
  · exact IsCokernel.ofIso _ hcl _ e (Iso.refl _) (Iso.refl _) (by simpa [e] using he)
      (by change 𝟙 _ ≫ Q.map (cokernel.π ψ.f) = Q.map (cokernel.π ψ.f) ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
