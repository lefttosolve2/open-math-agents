import OMAStatements.S_mo_391557
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hsr Y Z ⟨φ⟩
  have hsum : (biprod.inl ≫ φ.hom ≫ biprod.fst) ≫ (biprod.inl ≫ φ.inv ≫ biprod.fst) +
      (biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst) = 𝟙 X := by
    calc _ = (biprod.inl : X ⟶ X ⊞ Y) ≫ φ.hom ≫
          (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ φ.inv ≫ biprod.fst := by
            simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      _ = 𝟙 X := by rw [biprod.total]; simp
  obtain ⟨q, hq⟩ := hsr _ _ _ hsum
  let E : X ⊞ Z ≅ X ⊞ Z := Biprod.unipotentLower ((biprod.inr ≫ φ.inv ≫ biprod.fst) ≫ q)
  have hu : biprod.inl ≫ (φ ≪≫ E).hom ≫ biprod.fst =
      (biprod.inl ≫ φ.hom ≫ biprod.fst) +
        ((biprod.inl ≫ φ.hom ≫ biprod.snd) ≫ (biprod.inr ≫ φ.inv ≫ biprod.fst)) ≫ q := by
    simp only [E, Biprod.unipotentLower, Iso.trans_hom, Category.assoc, Biprod.ofComponents_fst,
      Preadditive.comp_add, Category.comp_id]
  have : IsIso (biprod.inl ≫ (φ ≪≫ E).hom ≫ biprod.fst) := by rw [hu]; exact hq
  exact ⟨Biprod.isoElim (φ ≪≫ E)⟩
