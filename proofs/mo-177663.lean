import OMAStatements.S_mo_177663

namespace OMA.P_mo_177663

open OMA.S_mo_177663

private lemma natTrans_ext {C : SmallCat} {F G : Endofunctor C} {α β : NatTrans F G}
    (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α
  cases β
  congr
  exact funext h

private def idNat {C : SmallCat} (F : Endofunctor C) : NatTrans F F where
  app := fun X => C.id (F.obj X)
  naturality := fun f => by rw [C.comp_id, C.id_comp]

private def compNat {C : SmallCat} {F G H : Endofunctor C}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun X => C.comp (β.app X) (α.app X)
  naturality := fun f => by
    rw [← C.comp_assoc, β.naturality, C.comp_assoc, α.naturality, ← C.comp_assoc]

private def ptTensorNat (C : SymMonCat) {F₁ G₁ F₂ G₂ : Endofunctor C.toSmallCat}
    (α : NatTrans F₁ G₁) (β : NatTrans F₂ G₂) :
    NatTrans (ptTensorEndo C F₁ F₂) (ptTensorEndo C G₁ G₂) where
  app := fun X => C.tensorHom (α.app X) (β.app X)
  naturality := fun f => by
    change C.comp (C.tensorHom (G₁.map f) (G₂.map f)) (C.tensorHom (α.app _) (β.app _)) =
      C.comp (C.tensorHom (α.app _) (β.app _)) (C.tensorHom (F₁.map f) (F₂.map f))
    rw [← C.tensor_comp, ← C.tensor_comp, α.naturality, β.naturality]

private lemma iso_inv_nat {C : SmallCat} {X₁ Y₁ X₂ Y₂ : C.Obj}
    (e₁ : Iso C X₁ Y₁) (e₂ : Iso C X₂ Y₂)
    (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂)
    (h : C.comp g e₁.hom = C.comp e₂.hom f) :
    C.comp f e₁.inv = C.comp e₂.inv g := by
  have h1 : C.comp e₂.inv (C.comp g e₁.hom) = C.comp e₂.inv (C.comp e₂.hom f) :=
    congrArg (C.comp e₂.inv) h
  rw [← C.comp_assoc e₂.inv e₂.hom f, e₂.inv_hom, C.id_comp] at h1
  have h2 : C.comp (C.comp e₂.inv (C.comp g e₁.hom)) e₁.inv = C.comp f e₁.inv :=
    congrArg (fun k => C.comp k e₁.inv) h1
  rw [C.comp_assoc e₂.inv (C.comp g e₁.hom) e₁.inv,
      C.comp_assoc g e₁.hom e₁.inv, e₁.hom_inv, C.comp_id] at h2
  exact h2.symm

/-! ### Part 1(a): Pointwise symmetric monoidal structure on `End(C)` -/

private def ptEndSymMonCat (C : SymMonCat) : SymMonCat where
  Obj := Endofunctor C.toSmallCat
  Hom := fun F G => NatTrans F G
  id := fun F => idNat F
  comp := fun β α => compNat β α
  id_comp := fun α => natTrans_ext (fun X => C.id_comp (α.app X))
  comp_id := fun α => natTrans_ext (fun X => C.comp_id (α.app X))
  comp_assoc := fun γ β α => natTrans_ext (fun X => C.comp_assoc (γ.app X) (β.app X) (α.app X))
  tensorObj := fun F G => ptTensorEndo C F G
  tensorHom := fun α β => ptTensorNat C α β
  tensor_id := fun F G => natTrans_ext (fun X => C.tensor_id (F.obj X) (G.obj X))
  tensor_comp := fun g₁ f₁ g₂ f₂ =>
    natTrans_ext (fun X => C.tensor_comp (g₁.app X) (f₁.app X) (g₂.app X) (f₂.app X))
  unit := constEndo C.toSmallCat C.unit
  assoc := fun F G H =>
    { hom := { app := fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).hom
               naturality := fun f => C.assoc_nat (F.map f) (G.map f) (H.map f) }
      inv := { app := fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.assoc (F.obj _) (G.obj _) (H.obj _))
                   (C.assoc (F.obj _) (G.obj _) (H.obj _))
                   (C.tensorHom (C.tensorHom (F.map f) (G.map f)) (H.map f))
                   (C.tensorHom (F.map f) (C.tensorHom (G.map f) (H.map f)))
                   (C.assoc_nat (F.map f) (G.map f) (H.map f)) }
      hom_inv := natTrans_ext (fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).inv_hom) }
  assoc_nat := fun α β γ =>
    natTrans_ext (fun X => C.assoc_nat (α.app X) (β.app X) (γ.app X))
  leftUnitor := fun F =>
    { hom := { app := fun X => (C.leftUnitor (F.obj X)).hom
               naturality := fun f => C.leftUnitor_nat (F.map f) }
      inv := { app := fun X => (C.leftUnitor (F.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.leftUnitor (F.obj _)) (C.leftUnitor (F.obj _))
                   (C.tensorHom (C.id C.unit) (F.map f)) (F.map f)
                   (C.leftUnitor_nat (F.map f)) }
      hom_inv := natTrans_ext (fun X => (C.leftUnitor (F.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.leftUnitor (F.obj X)).inv_hom) }
  leftUnitor_nat := fun α => natTrans_ext (fun X => C.leftUnitor_nat (α.app X))
  rightUnitor := fun F =>
    { hom := { app := fun X => (C.rightUnitor (F.obj X)).hom
               naturality := fun f => C.rightUnitor_nat (F.map f) }
      inv := { app := fun X => (C.rightUnitor (F.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.rightUnitor (F.obj _)) (C.rightUnitor (F.obj _))
                   (C.tensorHom (F.map f) (C.id C.unit)) (F.map f)
                   (C.rightUnitor_nat (F.map f)) }
      hom_inv := natTrans_ext (fun X => (C.rightUnitor (F.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.rightUnitor (F.obj X)).inv_hom) }
  rightUnitor_nat := fun α => natTrans_ext (fun X => C.rightUnitor_nat (α.app X))
  braiding := fun F G =>
    { hom := { app := fun X => (C.braiding (F.obj X) (G.obj X)).hom
               naturality := fun f => C.braiding_nat (F.map f) (G.map f) }
      inv := { app := fun X => (C.braiding (F.obj X) (G.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.braiding (F.obj _) (G.obj _)) (C.braiding (F.obj _) (G.obj _))
                   (C.tensorHom (F.map f) (G.map f)) (C.tensorHom (G.map f) (F.map f))
                   (C.braiding_nat (F.map f) (G.map f)) }
      hom_inv := natTrans_ext (fun X => (C.braiding (F.obj X) (G.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.braiding (F.obj X) (G.obj X)).inv_hom) }
  braiding_nat := fun α β => natTrans_ext (fun X => C.braiding_nat (α.app X) (β.app X))
  braiding_symm := fun F G => natTrans_ext (fun X => C.braiding_symm (F.obj X) (G.obj X))
  pentagon := fun F G H K => natTrans_ext (fun X => C.pentagon (F.obj X) (G.obj X) (H.obj X) (K.obj X))
  triangle := fun F G => natTrans_ext (fun X => C.triangle (F.obj X) (G.obj X))
  hexagon := fun F G H => natTrans_ext (fun X => C.hexagon (F.obj X) (G.obj X) (H.obj X))

private lemma part1a :
    ∀ C : SymMonCat,
      ∃ E : SymMonCat,
        ∃ (eObj : E.Obj ≃ Endofunctor C.toSmallCat),
          (∀ F G : E.Obj, eObj (E.tensorObj F G) = ptTensorEndo C (eObj F) (eObj G)) ∧
          eObj E.unit = constEndo C.toSmallCat C.unit ∧
          ∀ F G : E.Obj, Nonempty (E.Hom F G ≃ NatTrans (eObj F) (eObj G)) := by
  intro C
  exact ⟨ptEndSymMonCat C, Equiv.refl _, fun _ _ => rfl, rfl, fun _ _ => ⟨Equiv.refl _⟩⟩

/-! ### Part 1(b): Coherent involutive commutativity of translation endofunctors -/

private def leftTensorSwap (C : SymMonCat) (A B : C.Obj) :
    NatTrans (compEndo (leftTensorEndo C A) (leftTensorEndo C B))
             (compEndo (leftTensorEndo C B) (leftTensorEndo C A)) where
  app := fun X =>
    C.comp (C.assoc B A X).hom
      (C.comp (C.tensorHom (C.braiding A B).hom (C.id X)) (C.assoc A B X).inv)
  naturality := fun {X Y} f => by
    change C.comp (C.tensorHom (C.id B) (C.tensorHom (C.id A) f))
        (C.comp (C.assoc B A X).hom
          (C.comp (C.tensorHom (C.braiding A B).hom (C.id X)) (C.assoc A B X).inv)) =
      C.comp
        (C.comp (C.assoc B A Y).hom
          (C.comp (C.tensorHom (C.braiding A B).hom (C.id Y)) (C.assoc A B Y).inv))
        (C.tensorHom (C.id A) (C.tensorHom (C.id B) f))
    rw [← C.comp_assoc (C.tensorHom (C.id B) (C.tensorHom (C.id A) f)) (C.assoc B A X).hom]
    rw [C.assoc_nat (C.id B) (C.id A) f]
    rw [C.comp_assoc (C.assoc B A Y).hom]
    rw [C.comp_assoc (C.assoc B A Y).hom]
    congr 1
    rw [← C.comp_assoc (C.tensorHom (C.tensorHom (C.id B) (C.id A)) f)
          (C.tensorHom (C.braiding A B).hom (C.id X))]
    rw [← C.tensor_comp (C.tensorHom (C.id B) (C.id A)) (C.braiding A B).hom f (C.id X)]
    rw [C.braiding_nat (C.id A) (C.id B), C.comp_id, ← C.id_comp f]
    rw [C.tensor_comp (C.braiding A B).hom (C.tensorHom (C.id A) (C.id B)) (C.id Y) f]
    rw [C.comp_assoc (C.tensorHom (C.braiding A B).hom (C.id Y))]
    rw [C.comp_assoc (C.tensorHom (C.braiding A B).hom (C.id Y))]
    congr 1
    rw [C.id_comp]
    exact iso_inv_nat (C.assoc A B X) (C.assoc A B Y)
      (C.tensorHom (C.tensorHom (C.id A) (C.id B)) f)
      (C.tensorHom (C.id A) (C.tensorHom (C.id B) f))
      (C.assoc_nat (C.id A) (C.id B) f)

private lemma leftTensorSwap_inv (C : SymMonCat) (A B X : C.Obj) :
    C.comp ((leftTensorSwap C A B).app X) ((leftTensorSwap C B A).app X) =
      C.id (C.tensorObj B (C.tensorObj A X)) := by
  change C.comp
      (C.comp (C.assoc B A X).hom
        (C.comp (C.tensorHom (C.braiding A B).hom (C.id X)) (C.assoc A B X).inv))
      (C.comp (C.assoc A B X).hom
        (C.comp (C.tensorHom (C.braiding B A).hom (C.id X)) (C.assoc B A X).inv)) =
    C.id (C.tensorObj B (C.tensorObj A X))
  rw [C.comp_assoc (C.assoc B A X).hom]
  rw [C.comp_assoc (C.tensorHom (C.braiding A B).hom (C.id X)) (C.assoc A B X).inv]
  rw [← C.comp_assoc (C.assoc A B X).inv (C.assoc A B X).hom]
  rw [(C.assoc A B X).inv_hom, C.id_comp]
  rw [← C.comp_assoc (C.tensorHom (C.braiding A B).hom (C.id X))
        (C.tensorHom (C.braiding B A).hom (C.id X))]
  rw [← C.tensor_comp (C.braiding A B).hom (C.braiding B A).hom (C.id X) (C.id X)]
  rw [C.braiding_symm B A, C.id_comp, C.tensor_id, C.id_comp, (C.assoc B A X).hom_inv]

private lemma part1b :
    ∀ (C : SymMonCat) (A B : C.Obj),
      ∃ s : NatIso (compEndo (leftTensorEndo C A) (leftTensorEndo C B))
                   (compEndo (leftTensorEndo C B) (leftTensorEndo C A)),
        ∀ X : C.Obj, C.comp (s.hom.app X) (s.inv.app X) = C.id (C.tensorObj B (C.tensorObj A X)) ∧
          ∀ Y : C.Obj, ∀ (f : C.Hom X Y),
            C.comp (C.tensorHom (C.id B) (C.tensorHom (C.id A) f)) (s.hom.app X) =
              C.comp (s.hom.app Y) (C.tensorHom (C.id A) (C.tensorHom (C.id B) f)) := by
  intro C A B
  refine ⟨⟨leftTensorSwap C A B, leftTensorSwap C B A,
    fun X => leftTensorSwap_inv C A B X,
    fun X => leftTensorSwap_inv C B A X⟩, ?_⟩
  intro X
  exact ⟨leftTensorSwap_inv C A B X, fun _ f => (leftTensorSwap C A B).naturality f⟩

/-! ### Part 1(c): Negative witness — composition on `End(BoolDiscCat)` is not symmetric -/

private lemma part1c :
    ∃ F G : Endofunctor BoolDiscCat, IsEmpty (NatTrans (compEndo F G) (compEndo G F)) := by
  refine ⟨constEndo BoolDiscCat false, constEndo BoolDiscCat true, ⟨fun η => ?_⟩⟩
  have h : false = true := (η.app false).down
  exact Bool.noConfusion h

/-! ### Part 2(a): Negative witness — componentwise dagger fails on non-dagger endofunctors -/

private lemma part2a :
    ∃ (F G : Endofunctor BoolPairDagCat.toSmallCat) (η : NatTrans F G),
      ¬ (∀ {X Y : BoolPairDagCat.Obj} (f : BoolPairDagCat.Hom X Y),
          BoolPairDagCat.comp (F.map f) (BoolPairDagCat.dag (η.app X)) =
            BoolPairDagCat.comp (BoolPairDagCat.dag (η.app Y)) (G.map f)) := by
  let F : Endofunctor BoolPairDagCat.toSmallCat :=
    { obj := fun _ => ()
      map := fun f => (f.1, f.1)
      map_id := fun _ => rfl
      map_comp := fun g f => by cases g; cases f; rfl }
  let G : Endofunctor BoolPairDagCat.toSmallCat := idEndo BoolPairDagCat.toSmallCat
  let η : NatTrans F G :=
    { app := fun _ => (true, false)
      naturality := fun f => by cases f with | mk a b => cases a <;> cases b <;> rfl }
  refine ⟨F, G, η, fun h => ?_⟩
  have hbad := h (X := ()) (Y := ()) (true, false)
  change (false, true) = (false, false) at hbad
  have h2 := congrArg Prod.snd hbad
  exact Bool.noConfusion h2

/-! ### Part 2(b): Positive — dagger symmetric monoidal structure on `End_†(C)` -/

private def dagNat (C : DaggerCat) {F G : DaggerEndofunctor C}
    (η : NatTrans F.toEndofunctor G.toEndofunctor) :
    NatTrans G.toEndofunctor F.toEndofunctor where
  app := fun X => C.dag (η.app X)
  naturality := fun {X Y} f => by
    have h1 : C.comp (F.map f) (C.dag (η.app X)) =
        C.dag (C.comp (η.app X) (C.dag (F.map f))) := by
      rw [C.dag_comp, C.dag_dag]
    have h2 : C.comp (C.dag (η.app Y)) (G.map f) =
        C.dag (C.comp (C.dag (G.map f)) (η.app Y)) := by
      rw [C.dag_comp, C.dag_dag]
    rw [h1, h2, ← F.map_dag f, ← G.map_dag f]
    exact congrArg C.dag (η.naturality (C.dag f)).symm

private def ptEndDaggerSymMonCat (C : DaggerSymMonCat) : DaggerSymMonCat where
  Obj := DaggerEndofunctor C.toDaggerCat
  Hom := fun F G => NatTrans F.toEndofunctor G.toEndofunctor
  id := fun F => idNat F.toEndofunctor
  comp := fun β α => compNat β α
  id_comp := fun α => natTrans_ext (fun X => C.id_comp (α.app X))
  comp_id := fun α => natTrans_ext (fun X => C.comp_id (α.app X))
  comp_assoc := fun γ β α => natTrans_ext (fun X => C.comp_assoc (γ.app X) (β.app X) (α.app X))
  tensorObj := fun F G => ptTensorDaggerEndo C F G
  tensorHom := fun α β => ptTensorNat C.toSymMonCat α β
  tensor_id := fun F G => natTrans_ext (fun X => C.tensor_id (F.obj X) (G.obj X))
  tensor_comp := fun g₁ f₁ g₂ f₂ =>
    natTrans_ext (fun X => C.tensor_comp (g₁.app X) (f₁.app X) (g₂.app X) (f₂.app X))
  unit := constUnitDaggerEndo C
  assoc := fun F G H =>
    { hom := { app := fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).hom
               naturality := fun f => C.assoc_nat (F.map f) (G.map f) (H.map f) }
      inv := { app := fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.assoc (F.obj _) (G.obj _) (H.obj _))
                   (C.assoc (F.obj _) (G.obj _) (H.obj _))
                   (C.tensorHom (C.tensorHom (F.map f) (G.map f)) (H.map f))
                   (C.tensorHom (F.map f) (C.tensorHom (G.map f) (H.map f)))
                   (C.assoc_nat (F.map f) (G.map f) (H.map f)) }
      hom_inv := natTrans_ext (fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.assoc (F.obj X) (G.obj X) (H.obj X)).inv_hom) }
  assoc_nat := fun α β γ =>
    natTrans_ext (fun X => C.assoc_nat (α.app X) (β.app X) (γ.app X))
  leftUnitor := fun F =>
    { hom := { app := fun X => (C.leftUnitor (F.obj X)).hom
               naturality := fun f => C.leftUnitor_nat (F.map f) }
      inv := { app := fun X => (C.leftUnitor (F.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.leftUnitor (F.obj _)) (C.leftUnitor (F.obj _))
                   (C.tensorHom (C.id C.unit) (F.map f)) (F.map f)
                   (C.leftUnitor_nat (F.map f)) }
      hom_inv := natTrans_ext (fun X => (C.leftUnitor (F.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.leftUnitor (F.obj X)).inv_hom) }
  leftUnitor_nat := fun α => natTrans_ext (fun X => C.leftUnitor_nat (α.app X))
  rightUnitor := fun F =>
    { hom := { app := fun X => (C.rightUnitor (F.obj X)).hom
               naturality := fun f => C.rightUnitor_nat (F.map f) }
      inv := { app := fun X => (C.rightUnitor (F.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.rightUnitor (F.obj _)) (C.rightUnitor (F.obj _))
                   (C.tensorHom (F.map f) (C.id C.unit)) (F.map f)
                   (C.rightUnitor_nat (F.map f)) }
      hom_inv := natTrans_ext (fun X => (C.rightUnitor (F.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.rightUnitor (F.obj X)).inv_hom) }
  rightUnitor_nat := fun α => natTrans_ext (fun X => C.rightUnitor_nat (α.app X))
  braiding := fun F G =>
    { hom := { app := fun X => (C.braiding (F.obj X) (G.obj X)).hom
               naturality := fun f => C.braiding_nat (F.map f) (G.map f) }
      inv := { app := fun X => (C.braiding (F.obj X) (G.obj X)).inv
               naturality := fun f =>
                 iso_inv_nat (C.braiding (F.obj _) (G.obj _)) (C.braiding (F.obj _) (G.obj _))
                   (C.tensorHom (F.map f) (G.map f)) (C.tensorHom (G.map f) (F.map f))
                   (C.braiding_nat (F.map f) (G.map f)) }
      hom_inv := natTrans_ext (fun X => (C.braiding (F.obj X) (G.obj X)).hom_inv)
      inv_hom := natTrans_ext (fun X => (C.braiding (F.obj X) (G.obj X)).inv_hom) }
  braiding_nat := fun α β => natTrans_ext (fun X => C.braiding_nat (α.app X) (β.app X))
  braiding_symm := fun F G => natTrans_ext (fun X => C.braiding_symm (F.obj X) (G.obj X))
  pentagon := fun F G H K => natTrans_ext (fun X => C.pentagon (F.obj X) (G.obj X) (H.obj X) (K.obj X))
  triangle := fun F G => natTrans_ext (fun X => C.triangle (F.obj X) (G.obj X))
  hexagon := fun F G H => natTrans_ext (fun X => C.hexagon (F.obj X) (G.obj X) (H.obj X))
  dag := fun η => dagNat C.toDaggerCat η
  dag_id := fun F => natTrans_ext (fun X => C.dag_id (F.obj X))
  dag_comp := fun β α => natTrans_ext (fun X => C.dag_comp (β.app X) (α.app X))
  dag_dag := fun α => natTrans_ext (fun X => C.dag_dag (α.app X))
  dag_tensor := fun α β => natTrans_ext (fun X => C.dag_tensor (α.app X) (β.app X))
  assoc_unitary := fun F G H => natTrans_ext (fun X => C.assoc_unitary (F.obj X) (G.obj X) (H.obj X))
  leftUnitor_unitary := fun F => natTrans_ext (fun X => C.leftUnitor_unitary (F.obj X))
  rightUnitor_unitary := fun F => natTrans_ext (fun X => C.rightUnitor_unitary (F.obj X))
  braiding_unitary := fun F G => natTrans_ext (fun X => C.braiding_unitary (F.obj X) (G.obj X))

private lemma part2b :
    ∀ C : DaggerSymMonCat,
      ∃ E : DaggerSymMonCat,
        ∃ (eObj : E.Obj ≃ DaggerEndofunctor C.toDaggerCat)
          (eHom : ∀ F G : E.Obj, E.Hom F G ≃ NatTrans (eObj F).toEndofunctor (eObj G).toEndofunctor),
          (∀ F G : E.Obj, eObj (E.tensorObj F G) = ptTensorDaggerEndo C (eObj F) (eObj G)) ∧
          eObj E.unit = constUnitDaggerEndo C ∧
          (∀ (F G : E.Obj) (η : E.Hom F G) (X : C.Obj),
            (eHom G F (E.dag η)).app X = C.dag ((eHom F G η).app X)) := by
  intro C
  exact ⟨ptEndDaggerSymMonCat C, Equiv.refl _, fun _ _ => Equiv.refl _,
    fun _ _ => rfl, rfl, fun _ _ _ _ => rfl⟩

/-! ### Part 3(a): Positive — dagger compact closed structure on `End_†(C)` for unitary `C` -/

private def dualDaggerEndo (C : DaggerCompactCat)
    (F : DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat) :
    DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat where
  obj := fun X => C.dual (F.obj X)
  map := fun f => C.dualHom (F.map (C.dag f))
  map_id := fun X => by
    change C.dualHom (F.map (C.dag (C.id X))) = C.id (C.dual (F.obj X))
    have h1 : C.dag (C.id X) = C.id X := C.dag_id X
    have h2 : F.map (C.id X) = C.id (F.obj X) := F.map_id X
    rw [h1, h2]
    exact C.dualHom_id (F.obj X)
  map_comp := fun g f => by
    change C.dualHom (F.map (C.dag (C.comp g f))) =
      C.comp (C.dualHom (F.map (C.dag g))) (C.dualHom (F.map (C.dag f)))
    have h1 : C.dag (C.comp g f) = C.comp (C.dag f) (C.dag g) := C.dag_comp g f
    have h2 : F.map (C.comp (C.dag f) (C.dag g)) = C.comp (F.map (C.dag f)) (F.map (C.dag g)) :=
      F.map_comp (C.dag f) (C.dag g)
    rw [h1, h2]
    exact C.dualHom_comp (F.map (C.dag f)) (F.map (C.dag g))
  map_dag := fun f => by
    change C.dualHom (F.map (C.dag (C.dag f))) = C.dag (C.dualHom (F.map (C.dag f)))
    have h1 : C.dag (C.dag f) = f := C.dag_dag f
    have h2 : F.map (C.dag f) = C.dag (F.map f) := F.map_dag f
    rw [h1, h2]
    have h3 : C.dualHom (C.dag (F.map f)) = C.dag (C.dualHom (F.map f)) := C.dualHom_dag (F.map f)
    rw [h3]
    exact (C.dag_dag (C.dualHom (F.map f))).symm

private def dualNat (C : DaggerCompactCat)
    {F G : DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat}
    (τ : NatTrans F.toEndofunctor G.toEndofunctor) :
    NatTrans (dualDaggerEndo C G).toEndofunctor (dualDaggerEndo C F).toEndofunctor where
  app := fun X => C.dualHom (τ.app X)
  naturality := fun {X Y} f => by
    change C.comp (C.dualHom (F.map (C.dag f))) (C.dualHom (τ.app X)) =
      C.comp (C.dualHom (τ.app Y)) (C.dualHom (G.map (C.dag f)))
    have h1 := (C.dualHom_comp (τ.app X) (F.map (C.dag f))).symm
    have h2 := (C.dualHom_comp (G.map (C.dag f)) (τ.app Y)).symm
    rw [h1, h2]
    exact congrArg C.dualHom (τ.naturality (C.dag f)).symm

private lemma eta_nat_aux (C : DaggerCompactCat) {A B : C.Obj}
    (mf : C.Hom A B) (mdf : C.Hom B A) (hunit : C.comp mf mdf = C.id B) :
    C.comp (C.tensorHom (C.dualHom mdf) mf) (C.eta A) =
      C.comp (C.eta B) (C.id C.unit) := by
  rw [C.comp_id]
  have hstep : C.tensorHom (C.dualHom mdf) mf =
      C.comp (C.tensorHom (C.id (C.dual B)) mf)
        (C.tensorHom (C.dualHom mdf) (C.id A)) := by
    rw [← C.tensor_comp, C.id_comp, C.comp_id]
  rw [hstep, C.comp_assoc, C.sliding_eta mdf, ← C.comp_assoc, ← C.tensor_comp,
      C.id_comp, hunit, C.tensor_id, C.id_comp]

private lemma eps_nat_aux (C : DaggerCompactCat) {A B : C.Obj}
    (mf : C.Hom A B) (mdf : C.Hom B A) (hunit : C.comp mdf mf = C.id A) :
    C.comp (C.id C.unit) (C.eps A) =
      C.comp (C.eps B) (C.tensorHom mf (C.dualHom mdf)) := by
  rw [C.id_comp]
  have hstep : C.tensorHom mf (C.dualHom mdf) =
      C.comp (C.tensorHom mf (C.id (C.dual B)))
        (C.tensorHom (C.id A) (C.dualHom mdf)) := by
    rw [← C.tensor_comp, C.comp_id, C.id_comp]
  rw [hstep, ← C.comp_assoc, C.sliding_eps mf, C.comp_assoc, ← C.tensor_comp,
      C.id_comp, ← C.dualHom_comp, hunit, C.dualHom_id, C.tensor_id, C.comp_id]

private def etaNat (C : DaggerCompactCat)
    (hU : IsUnitaryDaggerCat C.toDaggerSymMonCat.toDaggerCat)
    (F : DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat) :
    NatTrans (constUnitDaggerEndo C.toDaggerSymMonCat).toEndofunctor
      (ptTensorDaggerEndo C.toDaggerSymMonCat (dualDaggerEndo C F) F).toEndofunctor where
  app := fun X => C.eta (F.obj X)
  naturality := fun {X Y} f => by
    have hunit : C.comp (F.map f) (F.map (C.dag f)) = C.id (F.obj Y) := by
      have h1 : C.comp (F.map f) (F.map (C.dag f)) = F.map (C.comp f (C.dag f)) :=
        (F.map_comp f (C.dag f)).symm
      have h2 : C.comp f (C.dag f) = C.id Y := (hU f).2
      rw [h1, h2]
      exact F.map_id Y
    exact eta_nat_aux C (F.map f) (F.map (C.dag f)) hunit

private def epsNat (C : DaggerCompactCat)
    (hU : IsUnitaryDaggerCat C.toDaggerSymMonCat.toDaggerCat)
    (F : DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat) :
    NatTrans (ptTensorDaggerEndo C.toDaggerSymMonCat F (dualDaggerEndo C F)).toEndofunctor
      (constUnitDaggerEndo C.toDaggerSymMonCat).toEndofunctor where
  app := fun X => C.eps (F.obj X)
  naturality := fun {X Y} f => by
    have hunit : C.comp (F.map (C.dag f)) (F.map f) = C.id (F.obj X) := by
      have h1 : C.comp (F.map (C.dag f)) (F.map f) = F.map (C.comp (C.dag f) f) :=
        (F.map_comp (C.dag f) f).symm
      have h2 : C.comp (C.dag f) f = C.id X := (hU f).1
      rw [h1, h2]
      exact F.map_id X
    exact eps_nat_aux C (F.map f) (F.map (C.dag f)) hunit

private def ptEndDaggerCompactCat (C : DaggerCompactCat)
    (hU : IsUnitaryDaggerCat C.toDaggerSymMonCat.toDaggerCat) : DaggerCompactCat where
  toDaggerSymMonCat := ptEndDaggerSymMonCat C.toDaggerSymMonCat
  dual := fun F => dualDaggerEndo C F
  dualHom := fun τ => dualNat C τ
  dualHom_id := fun F => natTrans_ext (fun X => C.dualHom_id (F.obj X))
  dualHom_comp := fun β α => natTrans_ext (fun X => C.dualHom_comp (β.app X) (α.app X))
  dualHom_dag := fun α => natTrans_ext (fun X => C.dualHom_dag (α.app X))
  eta := fun F => etaNat C hU F
  eps := fun F => epsNat C hU F
  snake_left := fun F => natTrans_ext (fun X => C.snake_left (F.obj X))
  snake_right := fun F => natTrans_ext (fun X => C.snake_right (F.obj X))
  eps_dag_compat := fun F => natTrans_ext (fun X => C.eps_dag_compat (F.obj X))
  sliding_eta := fun α => natTrans_ext (fun X => C.sliding_eta (α.app X))
  sliding_eps := fun α => natTrans_ext (fun X => C.sliding_eps (α.app X))

private lemma part3a :
    ∀ C : DaggerCompactCat, IsUnitaryDaggerCat C.toDaggerSymMonCat.toDaggerCat →
      ∃ E : DaggerCompactCat,
        ∃ (eObj : E.Obj ≃ DaggerEndofunctor C.toDaggerSymMonCat.toDaggerCat)
          (eHom : ∀ F G : E.Obj, E.Hom F G ≃ NatTrans (eObj F).toEndofunctor (eObj G).toEndofunctor),
          (∀ F G : E.Obj,
            eObj (E.tensorObj F G) = ptTensorDaggerEndo C.toDaggerSymMonCat (eObj F) (eObj G)) ∧
          eObj E.unit = constUnitDaggerEndo C.toDaggerSymMonCat ∧
          (∀ (F G : E.Obj) (η : E.Hom F G) (X : C.Obj),
            (eHom G F (E.dag η)).app X = C.dag ((eHom F G η).app X)) ∧
          (∀ F : E.Obj, ∀ X : C.Obj, (eObj (E.dual F)).obj X = C.dual ((eObj F).obj X)) := by
  intro C hU
  exact ⟨ptEndDaggerCompactCat C hU, Equiv.refl _, fun _ _ => Equiv.refl _,
    fun _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

/-! ### Part 3(b): Negative witness — `Id_C` has no dual in `End_†(BoolAndCompactCat)` -/

private lemma part3b :
    ∀ (G : DaggerEndofunctor BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat)
      (η : NatTrans (constUnitDaggerEndo BoolAndCompactCat.toDaggerSymMonCat).toEndofunctor
             (ptTensorDaggerEndo BoolAndCompactCat.toDaggerSymMonCat G
               (idDaggerEndo BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat)).toEndofunctor),
      η.app () = false ∧
      ¬ ∃ (ε : NatTrans (ptTensorDaggerEndo BoolAndCompactCat.toDaggerSymMonCat
                  (idDaggerEndo BoolAndCompactCat.toDaggerSymMonCat.toDaggerCat) G).toEndofunctor
                (constUnitDaggerEndo BoolAndCompactCat.toDaggerSymMonCat).toEndofunctor),
        BoolAndCompactCat.comp (BoolAndCompactCat.tensorHom (ε.app ()) (BoolAndCompactCat.id ()))
          (BoolAndCompactCat.tensorHom (BoolAndCompactCat.id ()) (η.app ())) =
          BoolAndCompactCat.id () := by
  intro G η
  have hnat : ((G.map (X := ()) (Y := ()) false && false) && η.app ()) = (η.app () && true) :=
    η.naturality (X := ()) (Y := ()) false
  have hfalse : η.app () = false := by
    have haux : ∀ (a b : Bool), ((a && false) && b) = (b && true) → b = false := by
      intro a b h
      cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
    exact haux (G.map (X := ()) (Y := ()) false) (η.app ()) hnat
  refine ⟨hfalse, ?_⟩
  rintro ⟨ε, hsnake⟩
  have hs : ((ε.app () && true) && (true && η.app ())) = true := hsnake
  rw [hfalse] at hs
  have haux2 : ∀ a : Bool, ((a && true) && (true && false)) = true → False := by
    intro a h
    cases a <;> exact Bool.noConfusion h
  exact haux2 (ε.app ()) hs

/-! ### Part 4: Non-degenerate positive witness on `Z2UnitaryCompactCat` -/

private lemma part4 :
    IsUnitaryDaggerCat Z2UnitaryCompactCat.toDaggerSymMonCat.toDaggerCat ∧
    (∃ f g : Z2UnitaryCompactCat.Hom () (), f ≠ g) ∧
    (∃ F G : DaggerEndofunctor Z2UnitaryCompactCat.toDaggerSymMonCat.toDaggerCat,
      ∃ f : Z2UnitaryCompactCat.Hom () (), F.map f ≠ G.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f
    cases f <;> exact ⟨rfl, rfl⟩
  · exact ⟨false, true, fun h => Bool.noConfusion h⟩
  · refine ⟨idDaggerEndo Z2UnitaryCompactCat.toDaggerSymMonCat.toDaggerCat,
      constUnitDaggerEndo Z2UnitaryCompactCat.toDaggerSymMonCat, true, ?_⟩
    intro h
    exact Bool.noConfusion h

end OMA.P_mo_177663

theorem OMA.solution : type_of% @OMA.S_mo_177663.main :=
  ⟨OMA.P_mo_177663.part1a, OMA.P_mo_177663.part1b, OMA.P_mo_177663.part1c,
   OMA.P_mo_177663.part2a, OMA.P_mo_177663.part2b,
   OMA.P_mo_177663.part3a, OMA.P_mo_177663.part3b,
   OMA.P_mo_177663.part4⟩
