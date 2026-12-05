import OMAStatements.S_mo_391557

-- Problem: mo-391557
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hX Y Z ⟨φ⟩
  have htot : (biprod.inl ≫ φ.hom ≫ biprod.fst) ≫ (biprod.inl ≫ φ.inv ≫ biprod.fst) +
      (biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst) = 𝟙 X := by
    calc (biprod.inl ≫ φ.hom ≫ biprod.fst) ≫ (biprod.inl ≫ φ.inv ≫ biprod.fst) +
          (biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)
        = biprod.inl ≫ φ.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            φ.inv ≫ biprod.fst := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = 𝟙 X := by
          rw [biprod.total, Category.id_comp, Iso.hom_inv_id_assoc, biprod.inl_fst]
  obtain ⟨q, hq⟩ := hX (biprod.inl ≫ φ.hom ≫ biprod.fst) (biprod.inl ≫ φ.inv ≫ biprod.fst)
    ((biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)) htot
  let E : X ⊞ Z ≅ X ⊞ Z :=
    { hom := 𝟙 _ + biprod.snd ≫ ((biprod.inr ≫ φ.inv ≫ biprod.fst) ≫ q) ≫ biprod.inl
      inv := 𝟙 _ - biprod.snd ≫ ((biprod.inr ≫ φ.inv ≫ biprod.fst) ≫ q) ≫ biprod.inl
      hom_inv_id := by
        simp [Preadditive.add_comp, Preadditive.comp_sub]
      inv_hom_id := by
        simp [Preadditive.sub_comp, Preadditive.comp_add] }
  have hiso : IsIso (biprod.inl ≫ (φ ≪≫ E).hom ≫ biprod.fst) := by
    have e : biprod.inl ≫ (φ ≪≫ E).hom ≫ biprod.fst =
        (biprod.inl ≫ φ.hom ≫ biprod.fst) +
          ((biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)) ≫ q := by
      simp [E, Preadditive.comp_add, Preadditive.add_comp]
    rw [e]
    exact hq
  exact ⟨Biprod.isoElim (φ ≪≫ E)⟩
