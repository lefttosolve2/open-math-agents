import OMAStatements.S_mo_352712

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Bicategory
open scoped Pseudofunctor.StrongTrans
open OMA.S_mo_352712

theorem OMA.solution : type_of% @OMA.S_mo_352712.main := by
  intro C _ D _ F G a b
  let J := WalkingMulticospan (incidence C)
  let K := (cells a b).multicospan
  let E := endDiagram a b
  let p (j : J) : end_ E → K.obj j := end_.π E j
  have hp (x : end_ E) {i j : J} (f : i ⟶ j) : K.map f (p i x) = p j x := by
    have h := ConcreteCategory.congr_hom (end_.condition E f) x
    exact h
  let decode (x : end_ E) : StrongTrans.Modification a b := {
    app X := (p (.left X) x).down
    naturality := fun {X Y} f => by
      let g : (incidence C).R := (⟨X,Y,f⟩ : Σ X Y : C, X ⟶ Y)
      have hf := (hp x (WalkingMulticospan.Hom.fst (J := incidence C) g)).trans
        (hp x (WalkingMulticospan.Hom.snd (J := incidence C) g)).symm
      exact (congrArg ULift.down hf).symm }
  let val (m : StrongTrans.Modification a b) (j : J) : K.obj j :=
    match j with
    | .left X => ULift.up (m.app X)
    | .right ⟨X,Y,f⟩ => ULift.up ((a.naturality f).hom ≫ m.app X ▷ G.map f)
  let L (m : StrongTrans.Modification a b) (j : J) :
      PUnit ⟶ (E.obj (Opposite.op j)).obj j := TypeCat.ofHom fun _ => val m j
  have hL (m : StrongTrans.Modification a b) :
      ∀ ⦃i j : WalkingMulticospan (incidence C)⦄ (f : i ⟶ j),
        L m i ≫ (E.obj (Opposite.op i)).map f = L m j ≫ (E.map f.op).app j := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro u
    change K.map f (val m i) = val m j
    change WalkingMulticospan.Hom i j at f
    cases f with
    | id => rfl
    | fst => rfl
    | snd g =>
      rcases g with ⟨X,Y,g⟩
      exact congrArg ULift.up (m.naturality g)
  let encode (m : StrongTrans.Modification a b) : end_ E :=
    end_.lift (L m) (hL m) PUnit.unit
  have hto (m : StrongTrans.Modification a b) (j : J) : p j (encode m) = val m j :=
    ConcreteCategory.congr_hom (end_.lift_π (L m) (hL m) j) PUnit.unit
  have hext (x y : end_ E) (h : ∀ j : J, p j x = p j y) : x = y := by
    let f : PUnit ⟶ end_ E := TypeCat.ofHom fun _ => x
    let g : PUnit ⟶ end_ E := TypeCat.ofHom fun _ => y
    have hfg : f = g := end_.hom_ext (fun j => by ext u; exact h j)
    exact ConcreteCategory.congr_hom hfg PUnit.unit
  let e : StrongTrans.Modification a b ≃ end_ E := {
    toFun := encode
    invFun := decode
    left_inv m := by
      ext X
      exact congrArg ULift.down (hto m (.left X))
    right_inv x := by
      apply hext
      intro j
      rw [hto]
      cases j with
      | left X => rfl
      | right g =>
        rcases g with ⟨X,Y,f⟩
        exact hp x (WalkingMulticospan.Hom.fst (J := incidence C) (⟨X,Y,f⟩ : Σ X Y : C, X ⟶ Y)) }
  exact ⟨e,fun m X => hto m (.left X)⟩
