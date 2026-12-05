import OMAStatements.S_mo_390428
open OMA.S_mo_390428
open CategoryTheory MonoidalCategory
universe v u
namespace OMAAux_S_mo_390428
open CategoryTheory MonoidalCategory
theorem main_aux : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    {X Y : C} (f : X ⟶ Y),
    (∃ i : 𝟙_ C ⟶ X, Mono (i ≫ f)) →
    ∀ (a : 𝟙_ C ⟶ 𝟙_ C),
    (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = f → a = 𝟙 (𝟙_ C)  := by
  intro C _ _ X Y f ⟨i, hi⟩ a h
  set g := i ≫ f with hg
  have key : a ≫ g = g := by
    have e1 : g = i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom := by rw [h]
    have e2 : i ≫ (ρ_ X).inv ≫ (f ⊗ₘ a) ≫ (ρ_ Y).hom = (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ a) ≫ (ρ_ Y).hom := by
      rw [rightUnitor_inv_naturality_assoc i, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    have e3 : (ρ_ (𝟙_ C)).inv ≫ (g ⊗ₘ a) ≫ (ρ_ Y).hom = a ≫ g := by
      rw [tensorHom_def', Category.assoc, rightUnitor_naturality, ← unitors_inv_equal,
        ← unitors_equal]
      rw [← Category.assoc (𝟙_ C ◁ a), leftUnitor_naturality, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← e3, ← e2, ← e1]
  exact (cancel_mono g).mp (by rw [key, Category.id_comp])
end OMAAux_S_mo_390428

theorem OMA.solution : type_of% @OMA.S_mo_390428.main := by exact @OMAAux_S_mo_390428.main_aux
