import OMAStatements.S_mo_218036

open OMA.S_mo_218036

namespace OMA.P_mo_218036
open CategoryTheory

theorem key {G₁ G₂ : Type} [Group G₁] [Group G₂]
    {A : Rep ℚ G₁} {B : Rep ℚ G₂}
    (ι : G₁ →* G₂) (ρ : G₂ →* G₁) (h : ρ.comp ι = MonoidHom.id G₁)
    (φ : A ⟶ Rep.res ι B) (ψ : B ⟶ Rep.res ρ A)
    (hφψ : (φ ≫ (Rep.resFunctor ι).map ψ).hom.toLinearMap = (𝟙 A : A ⟶ A).hom.toLinearMap) (n : ℕ) :
    groupHomology.map ι φ n ≫ groupHomology.map ρ ψ n = 𝟙 _ := by
  rw [← groupHomology.map_comp, groupHomology.map_congr h hφψ n, groupHomology.map_id]

theorem comp_id {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (ι : G₁ →* G₂) (ρ : G₂ →* G₁) (h : ρ.comp ι = MonoidHom.id G₁) (n : ℕ) :
    rationalMap ι n ≫ rationalMap ρ n = 𝟙 _ := by
  unfold rationalMap
  apply key ι ρ h
  rfl

end OMA.P_mo_218036

theorem OMA.solution : type_of% @OMA.S_mo_218036.main := by
  intro G₁ G₂ _ _ ι ρ h n
  have hc := OMA.P_mo_218036.comp_id ι ρ h n
  refine ⟨hc, ?_⟩
  intro x y hxy
  have h1 := congrArg (CategoryTheory.ConcreteCategory.hom (rationalMap ρ n)) hxy
  have hx : (CategoryTheory.ConcreteCategory.hom (rationalMap ρ n))
      ((CategoryTheory.ConcreteCategory.hom (rationalMap ι n)) x) = x := by
    rw [← CategoryTheory.comp_apply, hc, CategoryTheory.id_apply]
  have hy : (CategoryTheory.ConcreteCategory.hom (rationalMap ρ n))
      ((CategoryTheory.ConcreteCategory.hom (rationalMap ι n)) y) = y := by
    rw [← CategoryTheory.comp_apply, hc, CategoryTheory.id_apply]
  rw [hx, hy] at h1
  exact h1
