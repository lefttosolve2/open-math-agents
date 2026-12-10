import OMAStatements.S_mo_256392

namespace OMA.S_mo_256392.Proof

open CategoryTheory

universe u

/-- Free endomap on a type `X`: `(X × ULift ℕ, (x, n) ↦ (x, n + 1))`. -/
private def freeEndo : Type u ⥤ Endo.{u} where
  obj X :=
    { a := X × ULift.{u} ℕ
      str := TypeCat.ofHom fun p => (p.1, ULift.up (p.2.down + 1)) }
  map f :=
    { f := TypeCat.ofHom fun p => (f p.1, p.2)
      h := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free endomap functor is left adjoint to the forgetful functor `U : Endo ⥤ Type u`. -/
private def freeEndoAdj : freeEndo.{u} ⊣ U.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun φ => TypeCat.ofHom fun x => φ.f (x, ULift.up 0)
          invFun := fun g =>
            { f := TypeCat.ofHom fun p => Y.str^[p.2.down] (g p.1)
              h := by
                ext ⟨x, ⟨n⟩⟩
                exact (Function.iterate_succ_apply' Y.str n (g x)).symm }
          left_inv := fun φ => by
            apply Endofunctor.Algebra.Hom.ext
            ext ⟨x, ⟨n⟩⟩
            change Y.str^[n] (φ.f (x, ULift.up 0)) = φ.f (x, ULift.up n)
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih]
              exact congrArg (fun h => h (x, ULift.up n)) φ.h
          right_inv := fun g => by
            ext x
            rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Cleanly typed endomap structure `U.obj X ⟶ U.obj X`. -/
private def endoStr (X : Endo.{u}) : U.obj X ⟶ U.obj X := X.str

private lemma endoHom_comm {X Y : Endo.{u}} (φ : X ⟶ Y) :
    U.map φ ≫ endoStr Y = endoStr X ≫ U.map φ :=
  φ.h

/-- Cleanly typed unit `A ⟶ U.obj (F.obj A)`. -/
private def η {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (A : Type u) : A ⟶ U.obj (F.obj A) :=
  adj.unit.app A

/-- Cleanly typed counit `F.obj (U.obj X) ⟶ X`. -/
private def ε {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (X : Endo.{u}) : F.obj (U.obj X) ⟶ X :=
  adj.counit.app X

private lemma η_naturality {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u})
    {A B : Type u} (f : A ⟶ B) :
    f ≫ η adj B = η adj A ≫ U.map (F.map f) :=
  adj.unit.naturality f

private lemma triangle {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (X : Endo.{u}) :
    η adj (U.obj X) ≫ U.map (ε adj X) = 𝟙 (U.obj X) :=
  adj.right_triangle_components X

/-- Cleanly typed structure map `U.obj (F.obj M.A) ⟶ M.A` of an `adj.toMonad`-algebra. -/
private def algMap {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (M : adj.toMonad.Algebra) :
    U.obj (F.obj M.A) ⟶ M.A :=
  M.a

private lemma alg_unit {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (M : adj.toMonad.Algebra) :
    η adj M.A ≫ algMap adj M = 𝟙 M.A :=
  M.unit

private lemma alg_assoc {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (M : adj.toMonad.Algebra) :
    U.map (ε adj (F.obj M.A)) ≫ algMap adj M = U.map (F.map (algMap adj M)) ≫ algMap adj M :=
  M.assoc

/-- Recovering the endomap structure of `X` from its `T`-algebra action. -/
private lemma str_eq_unit_str_counit {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (X : Endo.{u}) :
    η adj (U.obj X) ≫ endoStr (F.obj (U.obj X)) ≫ U.map (ε adj X) = endoStr X := by
  rw [← endoHom_comm (ε adj X), ← Category.assoc, triangle adj X, Category.id_comp]

/-- Every `T`-algebra structure map `α` is an endomap morphism `F A ⟶ (A, η_A ≫ σ_{FA} ≫ α)`. -/
private lemma alg_str_hom {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) (M : adj.toMonad.Algebra) :
    algMap adj M ≫ (η adj M.A ≫ endoStr (F.obj M.A) ≫ algMap adj M) =
      endoStr (F.obj M.A) ≫ algMap adj M := by
  calc
    algMap adj M ≫ η adj M.A ≫ endoStr (F.obj M.A) ≫ algMap adj M
      = (algMap adj M ≫ η adj M.A) ≫ endoStr (F.obj M.A) ≫ algMap adj M := by
        simp only [Category.assoc]
    _ = η adj (U.obj (F.obj M.A)) ≫
          (U.map (F.map (algMap adj M)) ≫ endoStr (F.obj M.A)) ≫ algMap adj M := by
        rw [η_naturality adj (algMap adj M)]; simp only [Category.assoc]
    _ = η adj (U.obj (F.obj M.A)) ≫
          endoStr (F.obj (U.obj (F.obj M.A))) ≫ (U.map (F.map (algMap adj M)) ≫ algMap adj M) := by
        rw [endoHom_comm (F.map (algMap adj M))]; simp only [Category.assoc]
    _ = η adj (U.obj (F.obj M.A)) ≫
          (endoStr (F.obj (U.obj (F.obj M.A))) ≫ U.map (ε adj (F.obj M.A))) ≫ algMap adj M := by
        rw [← alg_assoc adj M]; simp only [Category.assoc]
    _ = (η adj (U.obj (F.obj M.A)) ≫ U.map (ε adj (F.obj M.A))) ≫
          endoStr (F.obj M.A) ≫ algMap adj M := by
        rw [← endoHom_comm (ε adj (F.obj M.A))]; simp only [Category.assoc]
    _ = endoStr (F.obj M.A) ≫ algMap adj M := by
        rw [triangle adj (F.obj M.A), Category.id_comp]

private lemma comparison_obj_bijective {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) :
    Function.Bijective (Monad.comparison adj).obj := by
  constructor
  · intro X Y hXY
    cases X with
    | mk A f =>
      cases Y with
      | mk B g =>
        have hA : A = B := congrArg Monad.Algebra.A hXY
        subst hA
        have ha : U.map (ε adj ⟨A, f⟩) = U.map (ε adj ⟨A, g⟩) := by
          have hheq : HEq ((Monad.comparison adj).obj ⟨A, f⟩).a
              ((Monad.comparison adj).obj ⟨A, g⟩).a := by
            rw [hXY]
          exact eq_of_heq hheq
        have hfg : endoStr ⟨A, f⟩ = endoStr ⟨A, g⟩ := by
          rw [← str_eq_unit_str_counit adj ⟨A, f⟩, ← str_eq_unit_str_counit adj ⟨A, g⟩]
          exact congrArg (fun h => η adj A ≫ endoStr (F.obj A) ≫ h) ha
        change f = g at hfg
        rw [hfg]
  · intro M
    let X : Endo.{u} := ⟨M.A, η adj M.A ≫ endoStr (F.obj M.A) ≫ algMap adj M⟩
    refine ⟨X, ?_⟩
    let φ : F.obj (U.obj X) ⟶ X := ⟨algMap adj M, alg_str_hom adj M⟩
    have hφ : φ = ε adj X := by
      apply (adj.homEquiv (U.obj X) X).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      change η adj M.A ≫ algMap adj M = η adj (U.obj X) ≫ U.map (ε adj X)
      rw [alg_unit adj M, triangle adj X]
      rfl
    have ha : U.map (ε adj X) = algMap adj M := congrArg U.map hφ.symm
    cases M with
    | mk A a unit assoc =>
      dsimp [Monad.comparison, X, ε, algMap] at ha ⊢
      congr 1

private lemma comparison_full {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) :
    (Monad.comparison adj).Full where
  map_surjective {X Y} g := by
    let gf : U.obj X ⟶ U.obj Y := g.f
    have hgh : U.map (F.map gf) ≫ U.map (ε adj Y) = U.map (ε adj X) ≫ gf := g.h
    have hcomm : gf ≫ endoStr Y = endoStr X ≫ gf := by
      calc
        gf ≫ endoStr Y
          = gf ≫ η adj (U.obj Y) ≫ endoStr (F.obj (U.obj Y)) ≫ U.map (ε adj Y) := by
            rw [str_eq_unit_str_counit adj Y]
        _ = η adj (U.obj X) ≫ (U.map (F.map gf) ≫ endoStr (F.obj (U.obj Y))) ≫
              U.map (ε adj Y) := by
            rw [← Category.assoc, η_naturality adj gf]; simp only [Category.assoc]
        _ = η adj (U.obj X) ≫ endoStr (F.obj (U.obj X)) ≫
              (U.map (F.map gf) ≫ U.map (ε adj Y)) := by
            rw [endoHom_comm (F.map gf)]; simp only [Category.assoc]
        _ = (η adj (U.obj X) ≫ endoStr (F.obj (U.obj X)) ≫ U.map (ε adj X)) ≫ gf := by
            rw [hgh]; simp only [Category.assoc]
        _ = endoStr X ≫ gf := by
            rw [str_eq_unit_str_counit adj X]
    exact ⟨⟨gf, hcomm⟩, rfl⟩

private lemma comparison_faithful {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U.{u}) :
    (Monad.comparison adj).Faithful where
  map_injective h := Endofunctor.Algebra.Hom.ext (congrArg Monad.Algebra.Hom.f h)

end OMA.S_mo_256392.Proof

theorem OMA.solution : type_of% @OMA.S_mo_256392.main :=
  ⟨⟨OMA.S_mo_256392.Proof.freeEndo, ⟨OMA.S_mo_256392.Proof.freeEndoAdj⟩⟩,
   fun _ adj =>
     ⟨OMA.S_mo_256392.Proof.comparison_obj_bijective adj,
      OMA.S_mo_256392.Proof.comparison_full adj,
      OMA.S_mo_256392.Proof.comparison_faithful adj⟩⟩
