import OMAStatements.S_mo_297158

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.P_mo_297158

/-- The affine case `X = Spec A`. -/
lemma spec_case (A : CommRingCat.{u}) (I : Type u) [SmallCategory I] (R : I ⥤ CommRingCat.{u})
    (g : ∀ i, Spec (R.obj i) ⟶ Spec A)
    (hg : ∀ (i j : I) (φ : i ⟶ j), Spec.map (R.map φ) ≫ g i = g j) :
    ∃! h : Spec (limit R) ⟶ Spec A, ∀ i, Spec.map (limit.π R i) ≫ h = g i := by
  let a : ∀ i, A ⟶ R.obj i := fun i => Spec.preimage (g i)
  have ha : ∀ i, Spec.map (a i) = g i := fun i => Spec.map_preimage (g i)
  have hc : ∀ (i j : I) (φ : i ⟶ j), a i ≫ R.map φ = a j := by
    intro i j φ
    apply Spec.map_injective
    rw [Spec.map_comp, ha, ha, hg]
  let c : Cone R := ⟨A, { app := a, naturality := fun i j φ => by simp [hc] }⟩
  refine ⟨Spec.map (limit.lift R c), ?_, ?_⟩
  · intro i
    rw [← Spec.map_comp, limit.lift_π]
    exact ha i
  · intro h hh
    rw [← Spec.map_preimage h]
    congr 1
    apply limit.hom_ext
    intro i
    rw [limit.lift_π]
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hh]
    exact (ha i).symm

lemma affine_case (X : Scheme.{u}) [IsAffine X] (I : Type u) [SmallCategory I]
    (R : I ⥤ CommRingCat.{u}) (g : ∀ i, Spec (R.obj i) ⟶ X)
    (hg : ∀ (i j : I) (φ : i ⟶ j), Spec.map (R.map φ) ≫ g i = g j) :
    ∃! h : Spec (limit R) ⟶ X, ∀ i, Spec.map (limit.π R i) ≫ h = g i := by
  let e := X.isoSpec
  obtain ⟨h, hh, huniq⟩ := spec_case _ I R (fun i => g i ≫ e.hom) (by
    intro i j φ
    rw [← Category.assoc, hg])
  refine ⟨h ≫ e.inv, ?_, ?_⟩
  · intro i
    rw [← Category.assoc, hh]
    simp
  · intro h' hh'
    have : h' ≫ e.hom = h := huniq _ (by intro i; rw [← Category.assoc, hh'])
    rw [← this]
    simp

end OMA.P_mo_297158

open OMA.P_mo_297158 in
theorem OMA.solution : type_of% @OMA.S_mo_297158.main := by
  intro X
  constructor
  · intro hX I _ R g hg
    exact affine_case X I R g hg
  · intro H
    let R : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat :=
      (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf
    let cc := Scheme.AffineZariskiSite.cocone X
    have hcc := Scheme.AffineZariskiSite.isColimitCocone X
    obtain ⟨f, hf, -⟩ := H X.AffineZariskiSiteᵒᵖ R (fun U => cc.ι.app U.unop) (by
      intro U V φ
      exact cc.ι.naturality φ.unop |>.trans (Category.comp_id _))
    have hnat : ∀ (U V : X.AffineZariskiSite) (φ : U ⟶ V),
        (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec).map φ ≫
          Spec.map (limit.π R (Opposite.op V)) = Spec.map (limit.π R (Opposite.op U)) ≫ 𝟙 _ := by
      intro U V φ
      dsimp
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      exact limit.w R φ.op
    let c' : Cocone (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙
        Scheme.Spec) := ⟨Spec (limit R),
          { app := fun U => Spec.map (limit.π R (Opposite.op U)), naturality := hnat }⟩
    let g : X ⟶ Spec (limit R) := hcc.desc c'
    have h1 : g ≫ f = 𝟙 X := by
      apply hcc.hom_ext
      intro U
      have e : U.2.fromSpec ≫ g = Spec.map (limit.π R (Opposite.op U)) := hcc.fac c' U
      change U.2.fromSpec ≫ g ≫ f = U.2.fromSpec ≫ 𝟙 X
      rw [← Category.assoc, e, Category.comp_id]
      exact hf (Opposite.op U)
    have h2 : f ≫ g = 𝟙 _ := by
      obtain ⟨k, -, hk⟩ := spec_case (limit R) _ R (fun U => Spec.map (limit.π R U)) (by
        intro U V φ
        rw [← Spec.map_comp, limit.w])
      have e1 := hk (f ≫ g) (by
        intro U
        rw [← Category.assoc, hf]
        exact hcc.fac c' U.unop)
      have e2 := hk (𝟙 _) (by intro U; simp)
      rw [e1, e2]
    have : IsIso g := ⟨⟨f, h1, h2⟩⟩
    exact .of_isIso g
