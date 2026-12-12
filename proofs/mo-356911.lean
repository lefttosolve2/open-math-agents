import OMAStatements.S_mo_356911
open CategoryTheory OMA.S_mo_356911
private theorem sqx {I J : Type*} {A : I → Cat} {B : J → Cat}
    {P Q : MirrorPair A B} {f g : Square P Q}
    (hl : f.left = g.left) (hr : f.right = g.right)
    (hc : ∀ X, f.comparison.hom.app X ≫ eqToHom (congrArg (fun L : A P.complex ⥤ A Q.complex => Q.mirror.functor.obj (L.obj X)) hl) =
        eqToHom (congrArg (fun R : B P.symplectic ⥤ B Q.symplectic => R.obj (P.mirror.functor.obj X)) hr) ≫ g.comparison.hom.app X) : f = g := by
  cases f; cases g
  dsimp at hl hr
  subst hl; subst hr
  congr 1
  ext X
  simpa using hc X
theorem OMA.solution : type_of% @OMA.S_mo_356911.main := by
  intro I J A B
  refine ⟨{ squareStruct A B with id_comp := ?_, comp_id := ?_, assoc := ?_ }, rfl⟩
  · intro P Q f
    change squareComp (squareId P) f = f
    refine sqx (f := squareComp (squareId P) f) (g := f)
      (Functor.id_comp f.left) (Functor.id_comp f.right) ?_
    intro X
    simp [squareComp, squareId]
    exact (Category.id_comp _).symm
  · intro P Q f
    change squareComp f (squareId Q) = f
    refine sqx (f := squareComp f (squareId Q)) (g := f)
      (Functor.comp_id f.left) (Functor.comp_id f.right) ?_
    intro X
    simp [squareComp, squareId]
    exact (Category.id_comp _).symm
  · intro P Q R S f g h
    change squareComp (squareComp f g) h = squareComp f (squareComp g h)
    apply sqx (Functor.assoc ..) (Functor.assoc ..)
    intro X
    simp [squareComp]; erw [eqToHom_refl, Category.id_comp]
