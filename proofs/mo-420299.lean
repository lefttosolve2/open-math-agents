import OMAStatements.S_mo_420299

open CategoryTheory OMA.S_mo_420299

universe v₁ v₂ u₁ u₂

namespace EMLift

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {T : Monad C} {T' : Monad C'} {F : C ⥤ C'}
  (α : F ⋙ T'.toFunctor ≅ T.toFunctor ⋙ F)

def objMap
    (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X))
    (A : T.Algebra) : T'.Algebra where
  A := F.obj A.A
  a := α.hom.app A.A ≫ F.map A.a
  unit := by
    rw [← Category.assoc, hη, ← F.map_comp, A.unit]
    exact F.map_id _
  assoc := by
    have h1 : T'.map (F.map A.a) ≫ α.hom.app A.A = α.hom.app (T.obj A.A) ≫ F.map (T.map A.a) :=
      α.hom.naturality A.a
    have h2 := hμ A.A
    have h3 := A.assoc
    refine Eq.symm ?_
    calc T'.map (α.hom.app A.A ≫ F.map A.a) ≫ α.hom.app A.A ≫ F.map A.a
        = T'.map (α.hom.app A.A) ≫ (T'.map (F.map A.a) ≫ α.hom.app A.A) ≫ F.map A.a := by
          simp
      _ = T'.map (α.hom.app A.A) ≫ α.hom.app (T.obj A.A) ≫ F.map (T.map A.a ≫ A.a) := by
          rw [h1]; simp
      _ = T'.map (α.hom.app A.A) ≫ α.hom.app (T.obj A.A) ≫ F.map (T.μ.app A.A ≫ A.a) := by
          rw [← h3]
      _ = (T'.map (α.hom.app A.A) ≫ α.hom.app (T.obj A.A) ≫ F.map (T.μ.app A.A)) ≫ F.map A.a := by
          simp
      _ = T'.μ.app (F.obj A.A) ≫ α.hom.app A.A ≫ F.map A.a := by
          rw [← h2]; simp

def lift
    (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)) :
    T.Algebra ⥤ T'.Algebra where
  obj A := objMap α hη hμ A
  map {A B} f :=
    { f := F.map f.f
      h := by
        have h1 : T'.map (F.map f.f) ≫ α.hom.app B.A = α.hom.app A.A ≫ F.map (T.map f.f) :=
          α.hom.naturality f.f
        have h2 := f.h
        show T'.map (F.map f.f) ≫ α.hom.app B.A ≫ F.map B.a =
          (α.hom.app A.A ≫ F.map A.a) ≫ F.map f.f
        rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, h2] }
  map_id A := by
    apply Monad.Algebra.Hom.ext
    exact F.map_id A.A
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    exact F.map_comp f.f g.f

def freeIso
    (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)) :
    F ⋙ T'.free ≅ T.free ⋙ lift α hη hμ :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (α.app X) (by
    show T'.map (α.hom.app X) ≫ (α.hom.app (T.obj X) ≫ F.map (T.μ.app X)) =
      T'.μ.app (F.obj X) ≫ α.hom.app X
    exact (hμ X).symm)) (by
    intro X Y f
    apply Monad.Algebra.Hom.ext
    exact α.hom.naturality f)

def forgetIso
    (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)) :
    T.forget ⋙ F ≅ lift α hη hμ ⋙ T'.forget :=
  NatIso.ofComponents (fun d => Iso.refl _)
    (by intro d d' f; exact (Category.comp_id _).trans (Category.id_comp _).symm)

end EMLift

theorem OMA.solution : type_of% @OMA.S_mo_420299.main := by
  intro C _ C' _ T T' F α hη hμ
  refine ⟨EMLift.lift α hη hμ, EMLift.forgetIso α hη hμ, EMLift.freeIso α hη hμ, ?_⟩
  intro d
  have e1 : T'.adj.unit.app (F.obj d.A) = T'.η.app (F.obj d.A) := by
    simp
    rfl
  have e2 : T'.forget.map ((EMLift.freeIso α hη hμ).hom.app d.A) = α.hom.app d.A := rfl
  have e3 : T'.forget.map ((EMLift.lift α hη hμ).map (T.adj.counit.app d)) = F.map d.a := by
    show F.map (T.map (𝟙 d.A) ≫ d.a) = F.map d.a
    rw [T.map_id, Category.id_comp]
  have e4 : (EMLift.forgetIso α hη hμ).hom.app d = 𝟙 (F.obj d.A) := rfl
  rw [e4]
  show 𝟙 (F.obj d.A) = T'.adj.unit.app (F.obj d.A) ≫
    T'.forget.map ((EMLift.freeIso α hη hμ).hom.app d.A) ≫
      T'.forget.map ((EMLift.lift α hη hμ).map (T.adj.counit.app d))
  rw [e1, e2]
  erw [e3]
  have key : T'.η.app (F.obj d.A) ≫ α.hom.app d.A ≫ F.map d.a = 𝟙 (F.obj d.A) := by
    rw [← Category.assoc, hη, ← F.map_comp, d.unit]
    exact F.map_id _
  exact key.symm
