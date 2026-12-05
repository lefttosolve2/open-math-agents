import OMAStatements.S_mo_391557

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X stable Y Z ⟨f⟩
  let a : X ⟶ X := biprod.inl ≫ f.hom ≫ biprod.fst
  let s : X ⟶ Z := biprod.inl ≫ f.hom ≫ biprod.snd
  let p : X ⟶ X := biprod.inl ≫ f.inv ≫ biprod.fst
  let t : Z ⟶ X := biprod.inr ≫ f.inv ≫ biprod.fst
  have h : a ≫ p + s ≫ t = 𝟙 X := by
    calc
      _ = (biprod.inl ≫ f.hom) ≫
          (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          (f.inv ≫ biprod.fst) := by
        simp only [a, s, p, t, Category.assoc, Preadditive.add_comp, Preadditive.comp_add]
      _ = 𝟙 X := by rw [biprod.total, Category.id_comp]; simp
  obtain ⟨q, hq⟩ := stable a p (s ≫ t) h
  let g := f.trans (Biprod.unipotentLower (t ≫ q))
  have hg : biprod.inl ≫ g.hom ≫ biprod.fst = a + (s ≫ t) ≫ q := by
    simp [g, a, s, Preadditive.comp_add]
  have : IsIso (biprod.inl ≫ g.hom ≫ biprod.fst) := hg.symm ▸ hq
  exact ⟨Biprod.isoElim g⟩
