import OMAStatements.S_mo_391557
import Mathlib


namespace OMA.X_mo_391557
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

theorem sol : ∀ (C : Type*) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X : C),
  (∀ (a p b : X ⟶ X), a ≫ p + b = 𝟙 X → ∃ q : X ⟶ X, IsIso (a + b ≫ q)) →
  ∀ (Y Z : C), Nonempty (X ⊞ Y ≅ X ⊞ Z) → Nonempty (Y ≅ Z) := by
  intro C _ _ _ X hsr Y Z ⟨φ⟩
  set α : X ⟶ X := biprod.inl ≫ φ.hom ≫ biprod.fst
  set β : X ⟶ Z := biprod.inl ≫ φ.hom ≫ biprod.snd
  set α' : X ⟶ X := biprod.inl ≫ φ.inv ≫ biprod.fst
  set γ' : Z ⟶ X := biprod.inr ≫ φ.inv ≫ biprod.fst
  have hrel : α ≫ α' + (β ≫ γ') = 𝟙 X := by
    have h1 : biprod.inl ≫ φ.hom ≫ φ.inv ≫ biprod.fst = 𝟙 X := by simp
    rw [← h1, ← Category.id_comp (φ.inv ≫ biprod.fst), ← biprod.total]
    simp only [α, α', β, γ', add_comp, comp_add, Category.assoc]
  obtain ⟨q, hq⟩ := hsr α α' (β ≫ γ') hrel
  let ψ : X ⊞ Y ≅ X ⊞ Z := φ ≪≫ Biprod.unipotentLower (γ' ≫ q)
  have hcomp : biprod.inl ≫ ψ.hom ≫ biprod.fst = α + (β ≫ γ') ≫ q := by
    simp only [ψ, Iso.trans_hom, Biprod.unipotentLower_hom, Category.assoc,
      Biprod.ofComponents_fst, comp_add, Category.comp_id, α, β]
  haveI : IsIso (biprod.inl ≫ ψ.hom ≫ biprod.fst) := by rw [hcomp]; exact hq
  exact ⟨Biprod.isoElim ψ⟩

end OMA.X_mo_391557

theorem OMA.solution : type_of% @OMA.S_mo_391557.main := OMA.X_mo_391557.sol
