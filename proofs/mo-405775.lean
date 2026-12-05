import OMAStatements.S_mo_405775

-- Problem: Are weighted limits terminal in a category of cones?
-- Upstream: formal-conjectures statements/mo-405775.lean:0 (declaration OMA.S_mo_405775.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_405775.ProofWL

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

universe u v u' v'

lemma eHomEquiv_whiskerRight {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    {X X' Y : C} (f : X ⟶ X') (g : X' ⟶ Y) :
    eHomEquiv V g ≫ eHomWhiskerRight V f Y = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
  simp [Category.assoc]

theorem main' : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P),
    let F := P ⋙ coyoneda.obj (op (𝟙_ V))
    Nonempty (IsTerminal (op (F.elementsMk (op L)
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L))))) := by
  intro V _ _ C _ _ P L i F
  let G := (eHomFunctor V C).flip.obj L
  let u : 𝟙_ V ⟶ G.obj (op L) := eHomEquiv V (𝟙 L)
  have hu : ∀ {Y : C} (f : Y ⟶ L), u ≫ G.map f.op = (eHomEquiv V f : 𝟙_ V ⟶ G.obj (op Y)) := by
    intro Y f
    change eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V f L = _
    rw [eHomEquiv_whiskerRight, Category.comp_id]
  have key : ∀ {Y : C} (f : Y ⟶ L),
      F.map f.op (u ≫ i.hom.app (op L)) = (eHomEquiv V f : 𝟙_ V ⟶ G.obj (op Y)) ≫ i.hom.app (op Y) := by
    intro Y f
    change (u ≫ i.hom.app (op L)) ≫ P.map f.op = _
    rw [Category.assoc, ← i.hom.naturality f.op, ← Category.assoc, hu]
    rfl
  change Nonempty (IsTerminal (op (F.elementsMk (op L) (u ≫ i.hom.app (op L)))))
  refine ⟨(IsInitial.ofUniqueHom
    (X := F.elementsMk (op L) (u ≫ i.hom.app (op L)))
    (fun Y => CategoryOfElements.homMk _ _
      ((eHomEquiv V).symm (Y.2 ≫ i.inv.app Y.1) : Y.1.unop ⟶ L).op ?_) ?_).op⟩
  · rw [key]
    change (eHomEquiv V ((eHomEquiv V).symm (Y.2 ≫ i.inv.app Y.1)) : 𝟙_ V ⟶ G.obj Y.1) ≫ _ = _
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).trans
      ((congrArg (Y.2 ≫ ·) (i.inv_hom_id_app Y.1)).trans (Category.comp_id _))
  · intro Y m
    apply CategoryOfElements.ext
    apply Quiver.Hom.unop_inj
    have hm : F.map m.1.unop.op (u ≫ i.hom.app (op L)) = Y.2 := m.2
    rw [key] at hm
    change m.1.unop = (eHomEquiv V).symm (Y.2 ≫ i.inv.app Y.1)
    rw [Equiv.eq_symm_apply]
    refine Eq.trans ?_ (congrArg (· ≫ i.inv.app Y.1) hm)
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (i.hom_inv_id_app (op Y.1.unop))).trans (Category.comp_id _))).symm

end OMA.S_mo_405775.ProofWL

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := OMA.S_mo_405775.ProofWL.main'
