import OMAStatements.S_mo_390428

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by
  intro C _ _ _ _ hunit X Y f hf s h
  by_contra hs
  let t : 𝟙_ C ⟶ 𝟙_ C := s - 𝟙 _
  have ht : t ≠ 0 := sub_ne_zero.mpr hs
  have : IsIso t := hunit t ht
  have hid : (ρ_ X).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ Y).hom = f := by
    simp
  have he : f ⊗ₘ s = f ⊗ₘ 𝟙 (𝟙_ C) := by
    apply (cancel_mono (ρ_ Y).hom).mp
    apply (cancel_epi (ρ_ X).inv).mp
    simpa only [Category.assoc] using h.trans hid.symm
  have hz : f ⊗ₘ t = 0 := by
    have ha := MonoidalPreadditive.tensor_add f t (𝟙 (𝟙_ C))
    have ht' : t + 𝟙 (𝟙_ C) = s := sub_add_cancel _ _
    rw [ht', he] at ha
    exact add_right_cancel (show f ⊗ₘ t + (f ⊗ₘ 𝟙 (𝟙_ C)) = 0 + (f ⊗ₘ 𝟙 (𝟙_ C)) by
      simpa only [zero_add] using ha.symm)
  have hzero : f ⊗ₘ 𝟙 (𝟙_ C) = 0 := by
    have hh := congrArg (fun g : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C => g ≫ (𝟙 Y ⊗ₘ inv t)) hz
    simpa only [tensorHom_comp_tensorHom, Category.comp_id, IsIso.hom_inv_id, Limits.zero_comp] using hh
  exact hf (by rw [← hid, hzero]; simp)
