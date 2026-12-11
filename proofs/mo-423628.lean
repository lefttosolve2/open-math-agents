import OMAStatements.S_mo_423628

/-!
# Proof of MO 423628: Colimits of Diagrams of Categories and Functors Between Them

We prove both halves of `OMA.S_mo_423628.main`:
1. **Counterexample (Part 1)**: On the discrete two-object category `I = Bool` with constant
   diagram of the complete/cocomplete two-element poset `0 < 1` and the constant functor `F_i ≡ 1`,
   `F` commutes strictly with both left and right adjoints, yet `ins_false ⋙ limitMap m` and
   `F_false ⋙ ins_false` are not naturally isomorphic because `F` does not preserve the initial
   object `0`.
2. **Positive Theorem (Part 2)**: When each `F_i` admits a right adjoint `F_i ⊣ G_i` and `m` is
   compatible with left adjoints via Beck–Chevalley mates, the mates `mateIso α : D.psi α ⋙ G_i ≅
   G_j ⋙ C.psi α` assemble into a `DiagramMor D C`, inducing a right adjoint `Gtilde = limitMap mG`
   to `limitMap m` with `Gtilde ⋙ ev C i = ev D i ⋙ G i`. Uniqueness of left adjoints immediately
   yields `insC i ⋙ limitMap m ≅ m.F i ⋙ insD i`, and the colimit universal property yields
   `F' ≅ limitMap m`.
-/

namespace OMA.P_mo_423628

open CategoryTheory OMA.S_mo_423628

universe u v

/-! ### Part 1: Counterexample when `F_i` is not continuous -/

section Counterexample

private structure DiscBool : Type 0 where
  val : Bool
  deriving DecidableEq

private instance : Category.{0} DiscBool where
  Hom i j := PLift (i = j)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private structure Poset2 : Type 0 where
  val : Bool

private instance : Category.{0} Poset2 where
  Hom a b := PLift (a.val = false ∨ b.val = true)
  id a := ⟨by cases ha : a.val <;> simp⟩
  comp {a b c} f g := ⟨by
    cases ha : a.val <;> cases hb : b.val <;> cases hc : c.val
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases f.down with
      | inl h => rw [ha] at h; cases h
      | inr h => rw [hb] at h; cases h
    · exact Or.inr rfl
    · cases g.down with
      | inl h => rw [hb] at h; cases h
      | inr h => rw [hc] at h; cases h
    · exact Or.inr rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private lemma poset2HomEq {a b : Poset2} (f g : a ⟶ b) : f = g := by
  cases f
  cases g
  rfl

private def constDiag : AdjointDiagram.{0, 0} DiscBool where
  C _ := Poset2
  catC _ := inferInstance
  phi _ := 𝟭 Poset2
  psi _ := 𝟭 Poset2
  adj _ := Adjunction.id
  psiId _ := Iso.refl _
  psiComp _ _ := Iso.refl _

private def constTrue : Poset2 ⥤ Poset2 where
  obj _ := ⟨true⟩
  map _ := ⟨Or.inr rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def constMor : DiagramMor constDiag constDiag where
  F _ := constTrue
  commPsi _ := Iso.refl _
  commPsi_id _ _ := rfl
  commPsi_comp _ _ _ := rfl

private def constCompat : CompatibleWithLeftAdjoints constMor where
  commPhi _ := Iso.refl _
  mate_eq _ _ := rfl

private lemma limitHomEqCE {X Y : LimitCat constDiag} (f g : X ⟶ Y) : f = g := by
  cases f
  cases g
  congr
  funext j
  exact poset2HomEq _ _

private def insBool (i : DiscBool) : constDiag.C i ⥤ LimitCat constDiag where
  obj x := {
    val := fun j => if j = i then x else ⟨false⟩
    trans := fun {j k} α => by
      cases α with
      | up h =>
        cases h
        exact Iso.refl _
    trans_id := fun _ => poset2HomEq _ _
    trans_comp := fun _ _ => poset2HomEq _ _
  }
  map {x y} f := {
    app := fun j => by
      dsimp only
      by_cases h : j = i
      · simp only [h, ↓reduceIte]
        exact f
      · simp only [h, ↓reduceIte]
        exact ⟨Or.inl rfl⟩
    comm := fun _ => poset2HomEq _ _
  }
  map_id _ := limitHomEqCE _ _
  map_comp _ _ := limitHomEqCE _ _

private def insBoolAdj (i : DiscBool) : insBool i ⊣ ev constDiag i :=
  Adjunction.mkOfUnitCounit {
    unit := {
      app := fun x => by
        change x ⟶ (if i = i then x else (⟨false⟩ : Poset2))
        simp only [↓reduceIte]
        exact 𝟙 x
      naturality := fun _ _ _ => poset2HomEq _ _
    }
    counit := {
      app := fun Y => {
        app := fun j => by
          change (if j = i then Y.val i else (⟨false⟩ : Poset2)) ⟶ Y.val j
          by_cases h : j = i
          · subst h
            simp only [↓reduceIte]
            exact 𝟙 (Y.val j)
          · simp only [h, ↓reduceIte]
            exact ⟨Or.inl rfl⟩
        comm := fun _ => poset2HomEq _ _
      }
      naturality := fun _ _ _ => limitHomEqCE _ _
    }
    left_triangle := by
      ext x
      exact limitHomEqCE _ _
    right_triangle := by
      ext Y
      exact poset2HomEq _ _
  }

private theorem counterexample_part :
    ∃ (I : Type 0) (_ : Category.{0} I) (C D : AdjointDiagram.{0, 0} I)
      (m : DiagramMor C D) (_ : CompatibleWithLeftAdjoints m)
      (insC : ∀ i : I, C.C i ⥤ LimitCat C) (insD : ∀ i : I, D.C i ⥤ LimitCat D)
      (_ : ∀ i : I, insC i ⊣ ev C i) (_ : ∀ i : I, insD i ⊣ ev D i)
      (i : I),
      IsEmpty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i) := by
  refine ⟨DiscBool, inferInstance, constDiag, constDiag, constMor, constCompat,
    insBool, insBool, insBoolAdj, insBoolAdj, ⟨false⟩, ⟨fun e => ?_⟩⟩
  have h := (e.hom.app (⟨false⟩ : Poset2)).app (⟨true⟩ : DiscBool)
  change PLift ((⟨true⟩ : Poset2).val = false ∨ (⟨false⟩ : Poset2).val = true) at h
  cases h.down with
  | inl h1 => cases h1
  | inr h2 => cases h2

end Counterexample

/-! ### Part 2: Positive theorem when each `F_i` admits a right adjoint `G_i` -/

section Positive

variable {I : Type u} [Category.{v} I]
variable {C D : AdjointDiagram.{u, v} I}
variable (m : DiagramMor C D) (hL : CompatibleWithLeftAdjoints m)
variable (G : ∀ i : I, D.C i ⥤ C.C i) (adjF : ∀ i : I, m.F i ⊣ G i)

private lemma limitHom_ext {E : AdjointDiagram.{u, v} I} {X Y : LimitCat E}
    {f g : X ⟶ Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact h i

/-- The component of the Beck–Chevalley mate `G j ⋙ C.psi α ⟶ D.psi α ⋙ G i` derived from
`(m.commPsi α).hom` along `adjF`. -/
private def mateInv {i j : I} (α : i ⟶ j) : G j ⋙ C.psi α ⟶ D.psi α ⋙ G i where
  app Y :=
    ((adjF i).homEquiv ((C.psi α).obj ((G j).obj Y)) ((D.psi α).obj Y))
      ((m.commPsi α).hom.app ((G j).obj Y) ≫ (D.psi α).map ((adjF j).counit.app Y))
  naturality Y₁ Y₂ f := by
    apply ((adjF i).homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.comp_map, Functor.map_comp, Category.assoc]
    have hc1 := ((adjF i).homEquiv ((C.psi α).obj ((G j).obj Y₁)) ((D.psi α).obj Y₁)).symm_apply_apply
      ((m.commPsi α).hom.app ((G j).obj Y₁) ≫ (D.psi α).map ((adjF j).counit.app Y₁))
    have hc2 := ((adjF i).homEquiv ((C.psi α).obj ((G j).obj Y₂)) ((D.psi α).obj Y₂)).symm_apply_apply
      ((m.commPsi α).hom.app ((G j).obj Y₂) ≫ (D.psi α).map ((adjF j).counit.app Y₂))
    simp only [Adjunction.homEquiv_counit] at hc1 hc2
    rw [hc2, (adjF i).counit_naturality ((D.psi α).map f),
      ← Category.assoc _ _ ((D.psi α).map f), hc1]
    have hnat1 : (m.F i).map ((C.psi α).map ((G j).map f)) ≫
        (m.commPsi α).hom.app ((G j).obj Y₂) =
        (m.commPsi α).hom.app ((G j).obj Y₁) ≫ (D.psi α).map ((m.F j).map ((G j).map f)) :=
      (m.commPsi α).hom.naturality ((G j).map f)
    have hnat2 := (adjF j).counit_naturality f
    rw [← Category.assoc, hnat1, Category.assoc, Category.assoc, ← Functor.map_comp, hnat2,
      Functor.map_comp]

/-- The inverse direction `D.psi α ⋙ G i ⟶ G j ⋙ C.psi α` obtained as the total mate of
`(hL.commPhi α).hom` along `(C.adj α).comp (adjF j)` and `(adjF i).comp (D.adj α)`. -/
private def mateHom {i j : I} (α : i ⟶ j) : D.psi α ⋙ G i ⟶ G j ⋙ C.psi α where
  app Y :=
    (((C.adj α).comp (adjF j)).homEquiv ((D.psi α ⋙ G i).obj Y) Y)
      ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) ≫ ((adjF i).comp (D.adj α)).counit.app Y)
  naturality Y₁ Y₂ f := by
    let adjL := (C.adj α).comp (adjF j)
    let adjR := (adjF i).comp (D.adj α)
    apply (adjL.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hc1 := (adjL.homEquiv ((D.psi α ⋙ G i).obj Y₁) Y₁).symm_apply_apply
      ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y₁) ≫ adjR.counit.app Y₁)
    have hc2 := (adjL.homEquiv ((D.psi α ⋙ G i).obj Y₂) Y₂).symm_apply_apply
      ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y₂) ≫ adjR.counit.app Y₂)
    simp only [Adjunction.homEquiv_counit] at hc1 hc2
    change (C.phi α ⋙ m.F j).map ((D.psi α ⋙ G i).map f) ≫
        ((C.phi α ⋙ m.F j).map ((adjL.homEquiv ((D.psi α ⋙ G i).obj Y₂) Y₂)
          ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y₂) ≫ adjR.counit.app Y₂)) ≫
          adjL.counit.app Y₂) =
      (C.phi α ⋙ m.F j).map ((adjL.homEquiv ((D.psi α ⋙ G i).obj Y₁) Y₁)
        ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y₁) ≫ adjR.counit.app Y₁)) ≫
        (C.phi α ⋙ m.F j).map ((G j ⋙ C.psi α).map f) ≫ adjL.counit.app Y₂
    rw [hc2, adjL.counit_naturality f,
      ← Category.assoc _ _ f, hc1, ← Category.assoc,
      (hL.commPhi α).hom.naturality ((D.psi α ⋙ G i).map f), Category.assoc,
      adjR.counit_naturality f, Category.assoc]

/-- `mateInv α` coincides with the total mate of `(hL.commPhi α).inv`. -/
private lemma mateInv_eq_totalMate {i j : I} (α : i ⟶ j) (Y : D.C j) :
    (mateInv m G adjF α).app Y =
      (((adjF i).comp (D.adj α)).homEquiv ((G j ⋙ C.psi α).obj Y) Y)
        ((hL.commPhi α).inv.app ((G j ⋙ C.psi α).obj Y) ≫ ((C.adj α).comp (adjF j)).counit.app Y) := by
  dsimp only [mateInv]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hu : ((adjF i).comp (D.adj α)).unit.app ((G j ⋙ C.psi α).obj Y) =
      (adjF i).unit.app ((C.psi α).obj ((G j).obj Y)) ≫
        (G i).map ((D.adj α).unit.app ((m.F i).obj ((C.psi α).obj ((G j).obj Y)))) := by
    simp [Adjunction.comp]
  have hc : ((C.adj α).comp (adjF j)).counit.app Y =
      (m.F j).map ((C.adj α).counit.app ((G j).obj Y)) ≫ (adjF j).counit.app Y := by
    simp [Adjunction.comp]
  rw [hu, hc, hL.mate_eq α ((G j).obj Y)]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc]

/-- `mateHom α` and `mateInv α` are mutually inverse natural isomorphisms. -/
private def mateIso {i j : I} (α : i ⟶ j) : D.psi α ⋙ G i ≅ G j ⋙ C.psi α where
  hom := mateHom m hL G adjF α
  inv := mateInv m G adjF α
  hom_inv_id := by
    let adjL := (C.adj α).comp (adjF j)
    let adjR := (adjF i).comp (D.adj α)
    ext Y
    apply (adjR.homEquiv _ _).symm.injective
    dsimp only [NatTrans.comp_app, NatTrans.id_app]
    rw [mateInv_eq_totalMate m hL G adjF α Y]
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hR := (adjR.homEquiv ((G j ⋙ C.psi α).obj Y) Y).symm_apply_apply
      ((hL.commPhi α).inv.app ((G j ⋙ C.psi α).obj Y) ≫ adjL.counit.app Y)
    simp only [Adjunction.homEquiv_counit] at hR
    rw [hR, ← Category.assoc, (hL.commPhi α).inv.naturality ((mateHom m hL G adjF α).app Y),
      Category.assoc]
    have hL' := (adjL.homEquiv ((D.psi α ⋙ G i).obj Y) Y).symm_apply_apply
      ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) ≫ adjR.counit.app Y)
    simp only [Adjunction.homEquiv_counit] at hL'
    change (hL.commPhi α).inv.app ((D.psi α ⋙ G i).obj Y) ≫
        ((C.phi α ⋙ m.F j).map ((mateHom m hL G adjF α).app Y) ≫ adjL.counit.app Y) =
      (m.F i ⋙ D.phi α).map (𝟙 ((D.psi α ⋙ G i).obj Y)) ≫ adjR.counit.app Y
    rw [show (mateHom m hL G adjF α).app Y =
        (adjL.homEquiv ((D.psi α ⋙ G i).obj Y) Y)
          ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) ≫ adjR.counit.app Y) from rfl,
      hL', ← Category.assoc]
    have hid : (hL.commPhi α).inv.app ((D.psi α ⋙ G i).obj Y) ≫
        (hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) = 𝟙 _ :=
      Iso.inv_hom_id_app (hL.commPhi α) ((D.psi α ⋙ G i).obj Y)
    rw [hid, Category.id_comp, Functor.map_id, Category.id_comp]
  inv_hom_id := by
    let adjL := (C.adj α).comp (adjF j)
    let adjR := (adjF i).comp (D.adj α)
    ext Y
    apply (adjL.homEquiv _ _).symm.injective
    dsimp only [NatTrans.comp_app, NatTrans.id_app]
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hL' := (adjL.homEquiv ((D.psi α ⋙ G i).obj Y) Y).symm_apply_apply
      ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) ≫ adjR.counit.app Y)
    simp only [Adjunction.homEquiv_counit] at hL'
    change (C.phi α ⋙ m.F j).map ((mateInv m G adjF α).app Y) ≫
        ((C.phi α ⋙ m.F j).map ((mateHom m hL G adjF α).app Y) ≫ adjL.counit.app Y) =
      (C.phi α ⋙ m.F j).map (𝟙 ((G j ⋙ C.psi α).obj Y)) ≫ adjL.counit.app Y
    rw [show (mateHom m hL G adjF α).app Y =
        (adjL.homEquiv ((D.psi α ⋙ G i).obj Y) Y)
          ((hL.commPhi α).hom.app ((D.psi α ⋙ G i).obj Y) ≫ adjR.counit.app Y) from rfl,
      hL', ← Category.assoc, (hL.commPhi α).hom.naturality ((mateInv m G adjF α).app Y),
      Category.assoc, mateInv_eq_totalMate m hL G adjF α Y]
    have hR := (adjR.homEquiv ((G j ⋙ C.psi α).obj Y) Y).symm_apply_apply
      ((hL.commPhi α).inv.app ((G j ⋙ C.psi α).obj Y) ≫ adjL.counit.app Y)
    simp only [Adjunction.homEquiv_counit] at hR
    rw [hR, ← Category.assoc]
    have hid : (hL.commPhi α).hom.app ((G j ⋙ C.psi α).obj Y) ≫
        (hL.commPhi α).inv.app ((G j ⋙ C.psi α).obj Y) = 𝟙 _ :=
      Iso.hom_inv_id_app (hL.commPhi α) ((G j ⋙ C.psi α).obj Y)
    rw [hid, Category.id_comp, Functor.map_id, Category.id_comp]

private lemma mateInv_counit {i j : I} (α : i ⟶ j) (Y : D.C j) :
    (m.F i).map ((mateInv m G adjF α).app Y) ≫ (adjF i).counit.app ((D.psi α).obj Y) =
      (m.commPsi α).hom.app ((G j).obj Y) ≫ (D.psi α).map ((adjF j).counit.app Y) := by
  have h := ((adjF i).homEquiv ((C.psi α).obj ((G j).obj Y)) ((D.psi α).obj Y)).symm_apply_apply
    ((m.commPsi α).hom.app ((G j).obj Y) ≫ (D.psi α).map ((adjF j).counit.app Y))
  simpa only [mateInv, Adjunction.homEquiv_counit] using h

/-- The right-adjoint diagram morphism `mG : DiagramMor D C` with `mG.F = G`. -/
private def rightAdjDiagramMor : DiagramMor D C where
  F := G
  commPsi := fun α => mateIso m hL G adjF α
  commPsi_id := fun i Y => by
    have hinv : (C.psiId i).hom.app ((G i).obj Y) =
        (mateInv m G adjF (𝟙 i)).app Y ≫ (G i).map ((D.psiId i).hom.app Y) := by
      apply ((adjF i).homEquiv _ _).symm.injective
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      have hcn := (adjF i).counit_naturality ((D.psiId i).hom.app Y)
      dsimp only [Functor.id_obj] at hcn
      rw [hcn, ← Category.assoc, mateInv_counit m G adjF (𝟙 i) Y, Category.assoc]
      have hnat : (D.psi (𝟙 i)).map ((adjF i).counit.app Y) ≫ (D.psiId i).hom.app Y =
          (D.psiId i).hom.app ((m.F i).obj ((G i).obj Y)) ≫ (adjF i).counit.app Y :=
        (D.psiId i).hom.naturality ((adjF i).counit.app Y)
      rw [hnat, ← Category.assoc, m.commPsi_id i ((G i).obj Y)]
    dsimp only [mateIso]
    rw [hinv, ← Category.assoc]
    have hid : (mateHom m hL G adjF (𝟙 i)).app Y ≫ (mateInv m G adjF (𝟙 i)).app Y = 𝟙 _ :=
      Iso.hom_inv_id_app (mateIso m hL G adjF (𝟙 i)) Y
    rw [hid]
    exact Category.id_comp _
  commPsi_comp := fun {i j k} α β Y => by
    have hinv : (C.psiComp α β).hom.app ((G k).obj Y) ≫
        (C.psi α).map ((mateInv m G adjF β).app Y) ≫
        (mateInv m G adjF α).app ((D.psi β).obj Y) =
        (mateInv m G adjF (α ≫ β)).app Y ≫ (G i).map ((D.psiComp α β).hom.app Y) := by
      apply ((adjF i).homEquiv _ _).symm.injective
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
      have hcn := (adjF i).counit_naturality ((D.psiComp α β).hom.app Y)
      dsimp only [Functor.comp_obj] at hcn
      rw [mateInv_counit m G adjF α ((D.psi β).obj Y), hcn,
        ← Category.assoc ((m.F i).map ((mateInv m G adjF (α ≫ β)).app Y)),
        mateInv_counit m G adjF (α ≫ β) Y, Category.assoc ((m.commPsi (α ≫ β)).hom.app _)]
      have hnatD : (D.psi (α ≫ β)).map ((adjF k).counit.app Y) ≫ (D.psiComp α β).hom.app Y =
          (D.psiComp α β).hom.app ((m.F k).obj ((G k).obj Y)) ≫
            (D.psi α).map ((D.psi β).map ((adjF k).counit.app Y)) :=
        (D.psiComp α β).hom.naturality ((adjF k).counit.app Y)
      rw [hnatD, ← Category.assoc ((m.commPsi (α ≫ β)).hom.app _),
        ← m.commPsi_comp α β ((G k).obj Y)]
      have hnatM : (m.F i).map ((C.psi α).map ((mateInv m G adjF β).app Y)) ≫
          (m.commPsi α).hom.app ((G j).obj ((D.psi β).obj Y)) =
          (m.commPsi α).hom.app ((C.psi β).obj ((G k).obj Y)) ≫
            (D.psi α).map ((m.F j).map ((mateInv m G adjF β).app Y)) :=
        (m.commPsi α).hom.naturality ((mateInv m G adjF β).app Y)
      rw [← Category.assoc ((m.F i).map ((C.psi α).map _)), hnatM, Category.assoc,
        ← Functor.map_comp, mateInv_counit m G adjF β Y, Functor.map_comp]
      simp only [Category.assoc]
    have hid1 : (mateHom m hL G adjF (α ≫ β)).app Y ≫ (mateInv m G adjF (α ≫ β)).app Y =
        𝟙 ((G i).obj ((D.psi (α ≫ β)).obj Y)) :=
      Iso.hom_inv_id_app (mateIso m hL G adjF (α ≫ β)) Y
    have hid2 : (mateInv m G adjF α).app ((D.psi β).obj Y) ≫
        (mateHom m hL G adjF α).app ((D.psi β).obj Y) =
        𝟙 ((C.psi α).obj ((G j).obj ((D.psi β).obj Y))) :=
      Iso.inv_hom_id_app (mateIso m hL G adjF α) ((D.psi β).obj Y)
    have hid3 : (mateInv m G adjF β).app Y ≫ (mateHom m hL G adjF β).app Y =
        𝟙 ((C.psi β).obj ((G k).obj Y)) :=
      Iso.inv_hom_id_app (mateIso m hL G adjF β) Y
    dsimp only [mateIso]
    calc (G i).map ((D.psiComp α β).hom.app Y) ≫
            (mateHom m hL G adjF α).app ((D.psi β).obj Y) ≫
            (C.psi α).map ((mateHom m hL G adjF β).app Y)
        = (𝟙 ((G i).obj ((D.psi (α ≫ β)).obj Y)) ≫ (G i).map ((D.psiComp α β).hom.app Y)) ≫
            (mateHom m hL G adjF α).app ((D.psi β).obj Y) ≫
            (C.psi α).map ((mateHom m hL G adjF β).app Y) := by rw [Category.id_comp]
      _ = ((mateHom m hL G adjF (α ≫ β)).app Y ≫ (mateInv m G adjF (α ≫ β)).app Y) ≫
            (G i).map ((D.psiComp α β).hom.app Y) ≫
            (mateHom m hL G adjF α).app ((D.psi β).obj Y) ≫
            (C.psi α).map ((mateHom m hL G adjF β).app Y) := by rw [← hid1, Category.assoc]
      _ = (mateHom m hL G adjF (α ≫ β)).app Y ≫
            ((mateInv m G adjF (α ≫ β)).app Y ≫ (G i).map ((D.psiComp α β).hom.app Y)) ≫
            (mateHom m hL G adjF α).app ((D.psi β).obj Y) ≫
            (C.psi α).map ((mateHom m hL G adjF β).app Y) := by simp only [Category.assoc]
      _ = (mateHom m hL G adjF (α ≫ β)).app Y ≫
            (C.psiComp α β).hom.app ((G k).obj Y) ≫
            (C.psi α).map ((mateInv m G adjF β).app Y) ≫
            ((mateInv m G adjF α).app ((D.psi β).obj Y) ≫
              (mateHom m hL G adjF α).app ((D.psi β).obj Y)) ≫
            (C.psi α).map ((mateHom m hL G adjF β).app Y) := by
              rw [← hinv]
              simp only [Category.assoc]
      _ = (mateHom m hL G adjF (α ≫ β)).app Y ≫
            (C.psiComp α β).hom.app ((G k).obj Y) ≫
            ((C.psi α).map ((mateInv m G adjF β).app Y) ≫
              (C.psi α).map ((mateHom m hL G adjF β).app Y)) := by
              rw [hid2]
              exact congrArg _ (congrArg _ (congrArg _ (Category.id_comp _)))
      _ = (mateHom m hL G adjF (α ≫ β)).app Y ≫ (C.psiComp α β).hom.app ((G k).obj Y) := by
              rw [← Functor.map_comp, hid3, Functor.map_id]
              exact congrArg _ (Category.comp_id _)

/-- The adjunction `limitMap m ⊣ limitMap (rightAdjDiagramMor m hL G adjF)`. -/
private def limitMapAdj :
    limitMap m ⊣ limitMap (rightAdjDiagramMor m hL G adjF) :=
  Adjunction.mkOfUnitCounit {
    unit := {
      app := fun X => {
        app := fun i => (adjF i).unit.app (X.val i)
        comm := fun {i j} α => by
          dsimp only [limitMap, rightAdjDiagramMor, Functor.comp_obj, Functor.id_obj,
            Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, mateIso]
          change (C.psi α).map ((adjF j).unit.app (X.val j)) ≫
              (mateInv m G adjF α).app ((m.F j).obj (X.val j)) ≫
              (G i).map ((m.commPsi α).inv.app (X.val j) ≫ (m.F i).map (X.trans α).hom) =
            (X.trans α).hom ≫ (adjF i).unit.app (X.val i)
          apply ((adjF i).homEquiv _ _).symm.injective
          simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
          rw [(adjF i).left_triangle_components (X.val i), Category.comp_id]
          have hcn := (adjF i).counit_naturality ((m.commPsi α).inv.app (X.val j))
          dsimp only [Functor.comp_obj] at hcn
          rw [(adjF i).counit_naturality ((m.F i).map (X.trans α).hom),
            ← Category.assoc ((m.F i).map ((G i).map ((m.commPsi α).inv.app (X.val j)))),
            hcn,
            ← Category.assoc ((m.F i).map ((mateInv m G adjF α).app _)),
            ← Category.assoc ((m.F i).map ((mateInv m G adjF α).app _)),
            mateInv_counit m G adjF α ((m.F j).obj (X.val j))]
          have hnat : (m.F i).map ((C.psi α).map ((adjF j).unit.app (X.val j))) ≫
              (m.commPsi α).hom.app ((G j).obj ((m.F j).obj (X.val j))) =
              (m.commPsi α).hom.app (X.val j) ≫
                (D.psi α).map ((m.F j).map ((adjF j).unit.app (X.val j))) :=
            (m.commPsi α).hom.naturality ((adjF j).unit.app (X.val j))
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hnat,
            Category.assoc ((m.commPsi α).hom.app (X.val j)), ← Functor.map_comp,
            (adjF j).left_triangle_components (X.val j), Functor.map_id]
          have hcid : (m.commPsi α).hom.app (X.val j) ≫
              𝟙 ((D.psi α).obj ((m.F j).obj (X.val j))) = (m.commPsi α).hom.app (X.val j) :=
            Category.comp_id _
          have hid : (m.commPsi α).hom.app (X.val j) ≫ (m.commPsi α).inv.app (X.val j) = 𝟙 _ :=
            Iso.hom_inv_id_app (m.commPsi α) (X.val j)
          rw [hcid, hid]
          exact Category.id_comp _
      }
      naturality := fun X₁ X₂ f => limitHom_ext (fun i => (adjF i).unit.naturality (f.app i))
    }
    counit := {
      app := fun Y => {
        app := fun i => (adjF i).counit.app (Y.val i)
        comm := fun {i j} α => by
          dsimp only [limitMap, rightAdjDiagramMor, Functor.comp_obj, Functor.id_obj,
            Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, mateIso]
          change (D.psi α).map ((adjF j).counit.app (Y.val j)) ≫ (Y.trans α).hom =
            ((m.commPsi α).inv.app ((G j).obj (Y.val j)) ≫
              (m.F i).map ((mateInv m G adjF α).app (Y.val j) ≫ (G i).map (Y.trans α).hom)) ≫
            (adjF i).counit.app (Y.val i)
          rw [Functor.map_comp, Category.assoc, Category.assoc,
            (adjF i).counit_naturality (Y.trans α).hom,
            ← Category.assoc ((m.F i).map ((mateInv m G adjF α).app (Y.val j))),
            mateInv_counit m G adjF α (Y.val j),
            ← Category.assoc, ← Category.assoc]
          have hid : (m.commPsi α).inv.app ((G j).obj (Y.val j)) ≫
              (m.commPsi α).hom.app ((G j).obj (Y.val j)) = 𝟙 _ :=
            Iso.inv_hom_id_app (m.commPsi α) ((G j).obj (Y.val j))
          rw [hid, Category.id_comp]
      }
      naturality := fun Y₁ Y₂ f => limitHom_ext (fun i => (adjF i).counit.naturality (f.app i))
    }
    left_triangle := by
      ext X
      exact limitHom_ext (fun i => by change (m.F i).map ((adjF i).unit.app (X.val i)) ≫ 𝟙 _ ≫ (adjF i).counit.app ((m.F i).obj (X.val i)) = 𝟙 _; rw [Category.id_comp]; exact (adjF i).left_triangle_components (X.val i))
    right_triangle := by
      ext Y
      exact limitHom_ext (fun i => by change (adjF i).unit.app ((G i).obj (Y.val i)) ≫ 𝟙 _ ≫ (G i).map ((adjF i).counit.app (Y.val i)) = 𝟙 _; rw [Category.id_comp]; exact (adjF i).right_triangle_components (Y.val i))
  }

private theorem positive_part
    (m : DiagramMor C D) (hL : CompatibleWithLeftAdjoints m)
    (G : ∀ i : I, D.C i ⥤ C.C i) (adjF : ∀ i : I, m.F i ⊣ G i) :
    (∃ (Gtilde : LimitCat D ⥤ LimitCat C),
      Nonempty (limitMap m ⊣ Gtilde) ∧
      ∀ i : I, Nonempty (Gtilde ⋙ ev C i ≅ ev D i ⋙ G i)) ∧
    (∀ (insC : ∀ i : I, C.C i ⥤ LimitCat C) (insD : ∀ i : I, D.C i ⥤ LimitCat D),
      (∀ i : I, insC i ⊣ ev C i) → (∀ i : I, insD i ⊣ ev D i) →
      (∀ i : I, Nonempty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i)) ∧
      (∀ (F' : LimitCat C ⥤ LimitCat D),
        (∀ (H₁ H₂ : LimitCat C ⥤ LimitCat D),
          (∀ i : I, Nonempty (insC i ⋙ H₁ ≅ insC i ⋙ H₂)) → Nonempty (H₁ ≅ H₂)) →
        (∀ i : I, Nonempty (insC i ⋙ F' ≅ m.F i ⋙ insD i)) →
        Nonempty (F' ≅ limitMap m))) := by
  let Gtilde := limitMap (rightAdjDiagramMor m hL G adjF)
  let adjLim : limitMap m ⊣ Gtilde := limitMapAdj m hL G adjF
  refine ⟨⟨Gtilde, ⟨adjLim⟩, fun i => ⟨Iso.refl _⟩⟩, fun insC insD adjC adjD => ?_⟩
  have hComm : ∀ i : I, Nonempty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i) := fun i =>
    ⟨((adjC i).comp adjLim).leftAdjointUniq ((adjF i).comp (adjD i))⟩
  refine ⟨hComm, fun F' hUniq hF' => ?_⟩
  exact hUniq F' (limitMap m) (fun i =>
    let ⟨e1⟩ := hF' i
    let ⟨e2⟩ := hComm i
    ⟨e1 ≪≫ e2.symm⟩)

end Positive

end OMA.P_mo_423628

/-- Proof of `OMA.S_mo_423628.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_423628.main :=
  ⟨OMA.P_mo_423628.counterexample_part,
   fun _ _ _ _ m hL G adjF => OMA.P_mo_423628.positive_part m hL G adjF⟩
