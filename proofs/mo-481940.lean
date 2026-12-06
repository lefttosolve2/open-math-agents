import OMAStatements.S_mo_481940
import Mathlib

open CategoryTheory

universe u

def OMA.D (C : Type u) [SmallCategory C] : Type u := Σ _ : Arrow C, Fin 2

instance OMA.instD (C : Type u) [SmallCategory C] : PartialOrder (OMA.D C) :=
  inferInstanceAs (PartialOrder (Σ _ : Arrow C, Fin 2))

theorem OMA.le_aux {C : Type u} [SmallCategory C] {x y : OMA.D C} (h : x ≤ y) :
    x.1 = y.1 ∧ x.2 ≤ y.2 := by
  cases h with
  | fiber i a b h => exact ⟨rfl, h⟩

def OMA.pF (C : Type u) [SmallCategory C] : OMA.D C ⥤ C where
  obj x := (ComposableArrows.mk₁ x.1.hom).obj x.2
  map {x y} h := eqToHom (by rw [(OMA.le_aux (leOfHom h)).1]) ≫
    (ComposableArrows.mk₁ y.1.hom).map (homOfLE (OMA.le_aux (leOfHom h)).2)
  map_id x := by
    rw [eqToHom_refl, Category.id_comp]
    exact (ComposableArrows.mk₁ x.1.hom).map_id x.2
  map_comp {x y z} f g := by
    obtain ⟨xa, xb⟩ := x
    obtain ⟨ya, yb⟩ := y
    obtain ⟨za, zb⟩ := z
    have h1 := (OMA.le_aux (leOfHom f)).1
    have h2 := (OMA.le_aux (leOfHom g)).1
    simp only at h1 h2
    subst h1 h2
    simp only [eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  refine ⟨OMA.D C, inferInstance, OMA.pF C, ?_, ?_⟩
  · intro c
    exact ⟨(⟨Arrow.mk (𝟙 c), 0⟩ : Σ _ : Arrow C, Fin 2), rfl⟩
  · intro f
    have hle : ((⟨f, 0⟩ : Σ _ : Arrow C, Fin 2) : OMA.D C) ≤ (⟨f, 1⟩ : Σ _ : Arrow C, Fin 2) :=
      Sigma.mk_le_mk_iff.mpr (by decide)
    refine ⟨_, _, homOfLE hle, ?_⟩
    have key : (OMA.pF C).map (homOfLE hle) = f.hom := by
      simp [OMA.pF]
      exact Category.id_comp _
    cases f
    exact Arrow.ext rfl rfl (by erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; exact key)
