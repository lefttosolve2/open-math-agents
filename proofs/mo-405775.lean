import OMAStatements.S_mo_405775
open OMA.S_mo_405775
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory
universe u v u' v'
namespace OMAAux_S_mo_405775
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory
theorem main_aux : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P),
    let F := P ⋙ coyoneda.obj (op (𝟙_ V))
    Nonempty (IsTerminal (op (F.elementsMk (op L)
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)))))  := by
  intro V _ _ C _ _ P L i F
  set u : F.obj (op L) := eHomEquiv V (𝟙 L) ≫ i.hom.app (op L) with hu
  have comp : ∀ {X : C} (g : X ⟶ L), eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V g L =
      eHomEquiv V g := by
    intro X g
    have e : eHomEquiv V g = (λ_ _).inv ≫ (eHomEquiv V g ⊗ₘ eHomEquiv V (𝟙 L)) ≫ eComp V X L L := by
      rw [← eHomEquiv_comp, Category.comp_id]
    rw [e, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]
  have key : ∀ (X : Cᵒᵖ) (f : op L ⟶ X),
      F.map f u = eHomEquiv V f.unop ≫ i.hom.app X := by
    intro X f
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => eHomEquiv V (𝟙 L) ≫ t) (i.hom.naturality f).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ i.hom.app X) (comp f.unop))))
  have uniq : ∀ (Y : F.Elements), Nonempty (Unique (F.elementsMk (op L) u ⟶ Y)) := by
    rintro ⟨X, x⟩
    let x' : 𝟙_ V ⟶ P.obj X := x
    let g : X.unop ⟶ L := (eHomEquiv V).symm (x' ≫ i.inv.app X)
    have hg : F.map g.op u = x := by
      rw [key]
      show eHomEquiv V g ≫ i.hom.app X = x'
      simp only [g, Equiv.apply_symm_apply]
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun t => x' ≫ t) (i.inv_hom_id_app X)).trans (Category.comp_id _))
    refine ⟨{ default := ⟨g.op, hg⟩, uniq := fun m => ?_ }⟩
    apply CategoryOfElements.ext
    show m.val = g.op
    have hm : F.map m.val u = x := m.property
    rw [key] at hm
    apply Quiver.Hom.unop_inj
    apply (eHomEquiv V).injective
    show eHomEquiv V m.val.unop = eHomEquiv V g
    simp only [g, Equiv.apply_symm_apply]
    have := congrArg (fun t => t ≫ i.inv.app X) hm
    exact (Category.comp_id _).symm.trans
      ((congrArg (fun t => eHomEquiv V m.val.unop ≫ t) (i.hom_inv_id_app X)).symm.trans
        ((Category.assoc _ _ _).symm.trans this))
  have h : IsInitial (F.elementsMk (op L) u) := by
    have : ∀ Y, Unique (F.elementsMk (op L) u ⟶ Y) := fun Y => Classical.choice (uniq Y)
    exact IsInitial.ofUnique _
  exact ⟨terminalOpOfInitial h⟩
end OMAAux_S_mo_405775

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by exact @OMAAux_S_mo_405775.main_aux
