import OMAStatements.S_mo_405775

namespace OMA.P_mo_405775

open OMA.S_mo_405775 CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

universe u v u' v'

theorem solution : type_of% @OMA.S_mo_405775.main.{u, v, u', v'} := by
  intro V _ _ C _ _ P L i
  dsimp only
  let F : Cᵒᵖ ⥤ Type v := P ⋙ coyoneda.obj (op (𝟙_ V))
  let x₀ : F.obj (op L) := eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)
  let t : F.Elements := F.elementsMk (op L) x₀
  -- Show op t is terminal in F.Elementsᵒᵖ, i.e., t is initial in F.Elements!
  suffices hinit : IsInitial t from ⟨hinit.op⟩
  refine IsInitial.ofUniqueHom (fun s => ?_) (fun s m => ?_)
  · -- s : F.Elements has s.1 : Cᵒᵖ and s.2 : 𝟙_ V ⟶ P.obj s.1
    let f : unop s.1 ⟶ L := (eHomEquiv V).symm (s.2 ≫ i.inv.app s.1)
    refine ⟨f.op, ?_⟩
    change x₀ ≫ P.map f.op = s.2
    -- Use naturality of i.hom at f.op!
    have hnat : ((eHomFunctor V C).flip.obj L).map f.op ≫ i.hom.app s.1 =
        i.hom.app (op L) ≫ P.map f.op := i.hom.naturality f.op
    have h1 : eHomEquiv V (𝟙 L) ≫ ((eHomFunctor V C).flip.obj L).map f.op = eHomEquiv V f := by
      have hf : f = f ≫ 𝟙 L := (Category.comp_id f).symm
      conv_rhs => rw [hf, eHomEquiv_comp, tensorHom_def']
      dsimp only [eHomFunctor, Functor.flip, eHomWhiskerRight]
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      rfl
    calc x₀ ≫ P.map f.op
        = eHomEquiv V (𝟙 L) ≫ (i.hom.app (op L) ≫ P.map f.op) := by
          dsimp only [x₀]; exact Category.assoc _ _ _
      _ = eHomEquiv V (𝟙 L) ≫ (((eHomFunctor V C).flip.obj L).map f.op ≫ i.hom.app s.1) := by
          congr 1; exact hnat.symm
      _ = (eHomEquiv V (𝟙 L) ≫ ((eHomFunctor V C).flip.obj L).map f.op) ≫ i.hom.app s.1 :=
          (Category.assoc _ _ _).symm
      _ = eHomEquiv V f ≫ i.hom.app s.1 := by rw [h1]; rfl
      _ = (s.2 ≫ i.inv.app s.1) ≫ i.hom.app s.1 := by dsimp only [f]; rw [Equiv.apply_symm_apply]; rfl
      _ = s.2 := by simp
  · -- Uniqueness of m : t ⟶ s in F.Elements!
    rcases s with ⟨⟨X⟩, y⟩
    let g : X ⟶ L := m.val.unop
    have hm : x₀ ≫ P.map g.op = y := m.property
    ext
    change g.op = ((eHomEquiv V).symm (y ≫ i.inv.app (op X))).op
    apply congrArg Quiver.Hom.op
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply]
    have hnat : ((eHomFunctor V C).flip.obj L).map g.op ≫ i.hom.app (op X) =
        i.hom.app (op L) ≫ P.map g.op := i.hom.naturality g.op
    have h1 : eHomEquiv V (𝟙 L) ≫ ((eHomFunctor V C).flip.obj L).map g.op =
        eHomEquiv V g := by
      have hf : g = g ≫ 𝟙 L := (Category.comp_id g).symm
      conv_rhs => rw [hf, eHomEquiv_comp, tensorHom_def']
      dsimp only [eHomFunctor, Functor.flip, eHomWhiskerRight]
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      rfl
    have h2 : eHomEquiv V g ≫ i.hom.app (op X) = y := by
      calc eHomEquiv V g ≫ i.hom.app (op X)
          = (eHomEquiv V (𝟙 L) ≫ ((eHomFunctor V C).flip.obj L).map g.op) ≫ i.hom.app (op X) := by
            rw [← h1]; rfl
        _ = eHomEquiv V (𝟙 L) ≫ (((eHomFunctor V C).flip.obj L).map g.op ≫ i.hom.app (op X)) :=
            Category.assoc _ _ _
        _ = eHomEquiv V (𝟙 L) ≫ (i.hom.app (op L) ≫ P.map g.op) :=
            congrArg (eHomEquiv V (𝟙 L) ≫ ·) hnat
        _ = x₀ ≫ P.map g.op := (Category.assoc _ _ _).symm
        _ = y := hm
    have h3 : eHomEquiv V g = eHomEquiv V g ≫ (i.hom.app (op X) ≫ i.inv.app (op X)) :=
      (Category.comp_id _).symm.trans (congrArg (eHomEquiv V g ≫ ·) (Iso.hom_inv_id_app i (op X)).symm)
    exact h3.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.inv.app (op X)) h2))

end OMA.P_mo_405775

theorem OMA.solution : type_of% @OMA.S_mo_405775.main :=
  OMA.P_mo_405775.solution
