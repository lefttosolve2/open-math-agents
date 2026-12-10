import OMAStatements.S_mo_171438

namespace OMA.P_mo_171438

open OMA.S_mo_171438

-- ============================================================================
-- Section 1: Part 1 — Strict Category Isomorphism Flow(M, C) ≅ Func(BM, C)
-- ============================================================================

private theorem functorToFlow_flowToFunctor (M : MonoidStruct) (C : SmallCat)
    (X : MonoidFlow M C) : functorToFlow (flowToFunctor X) = X := by
  cases X
  rfl

private theorem flowToFunctor_functorToFlow (M : MonoidStruct) (C : SmallCat)
    (F : CatFunctor (deloopingCat M) C) : flowToFunctor (functorToFlow F) = F := by
  cases F with
  | mk fobj fmap fmid fmcomp =>
    have hobj : (fun _ : (deloopingCat M).Obj => fobj PUnit.unit) = fobj := by
      funext u
      cases u
      rfl
    cases hobj
    have hmap : (fun {X Y : (deloopingCat M).Obj} (g : (deloopingCat M).Hom X Y) =>
        fmap (X := PUnit.unit) (Y := PUnit.unit) g) = @fmap := by
      funext X Y g
      cases X
      cases Y
      rfl
    cases hmap
    rfl

private theorem flowHomToNatTrans_id (M : MonoidStruct) (C : SmallCat)
    (X : MonoidFlow M C) :
    flowHomToNatTrans (FlowHom.id X) = NatTrans.id (flowToFunctor X) :=
  rfl

private theorem flowHomToNatTrans_comp (M : MonoidStruct) (C : SmallCat)
    {X Y Z : MonoidFlow M C} (φ : FlowHom X Y) (ψ : FlowHom Y Z) :
    flowHomToNatTrans (FlowHom.comp φ ψ) =
    NatTrans.vcomp (flowHomToNatTrans φ) (flowHomToNatTrans ψ) :=
  rfl

private theorem natTransToFlowHom_flowHomToNatTrans (M : MonoidStruct) (C : SmallCat)
    {X Y : MonoidFlow M C} (φ : FlowHom X Y) :
    natTransToFlowHom (flowHomToNatTrans φ) = φ := by
  cases φ
  rfl

private theorem flowHomToNatTrans_natTransToFlowHom (M : MonoidStruct) (C : SmallCat)
    {F G : CatFunctor (deloopingCat M) C} (α : NatTrans F G) :
    HEq (flowHomToNatTrans (natTransToFlowHom α)) α := by
  cases α with
  | mk app nat =>
    cases F with
    | mk fobj fmap fmid fmcomp =>
      cases G with
      | mk gobj gmap gmid gmcomp =>
        have hfobj : (fun _ : (deloopingCat M).Obj => fobj PUnit.unit) = fobj := by
          funext u; cases u; rfl
        have hgobj : (fun _ : (deloopingCat M).Obj => gobj PUnit.unit) = gobj := by
          funext u; cases u; rfl
        cases hfobj
        cases hgobj
        have hfmap : (fun {X Y : (deloopingCat M).Obj} (g : (deloopingCat M).Hom X Y) =>
            fmap (X := PUnit.unit) (Y := PUnit.unit) g) = @fmap := by
          funext X Y g; cases X; cases Y; rfl
        have hgmap : (fun {X Y : (deloopingCat M).Obj} (g : (deloopingCat M).Hom X Y) =>
            gmap (X := PUnit.unit) (Y := PUnit.unit) g) = @gmap := by
          funext X Y g; cases X; cases Y; rfl
        cases hfmap
        cases hgmap
        apply heq_of_eq
        unfold flowHomToNatTrans natTransToFlowHom
        dsimp only
        have happ : (fun _ : (deloopingCat M).Obj => app PUnit.unit) = app := by
          funext u; cases u; rfl
        cases happ
        rfl

-- ============================================================================
-- Section 2: Part 2 — Concrete Nat-Flows (Discrete Dynamical Systems in Set)
-- ============================================================================

private theorem natFlow_unique (A : Type) (step : A → A) :
    (iterFlow A step).act (1 : Nat) = step ∧
    ∀ (X : MonoidFlow natAddMonoid setCat),
      X.obj = A → HEq (X.act (1 : Nat)) step → X = iterFlow A step := by
  constructor
  · rfl
  · intro X hobj hstep
    cases X with
    | mk xobj xact xone xmul =>
      dsimp only at hobj hstep
      cases hobj
      have h1 : xact (1 : Nat) = step := eq_of_heq hstep
      have hact : xact = (iterFlow A step).act := by
        funext n
        induction n with
        | zero =>
          exact xone
        | succ n ih =>
          have hstep_n : xact (n + 1) = setCat.comp (xact n) (xact (1 : Nat)) :=
            xmul n (1 : Nat)
          rw [hstep_n, ih, h1]
          rfl
      cases hact
      rfl

-- ============================================================================
-- Section 3: Part 3 — Concrete Positive & Negative Witnesses on boolNotFlow
-- ============================================================================

private theorem boolNot_witnesses :
    (∃ φ : FlowHom boolNotFlow boolNotFlow, φ.hom = not) ∧
    (¬ ∃ φ : FlowHom boolNotFlow boolNotFlow, φ.hom = fun _ => false) := by
  constructor
  · refine ⟨⟨not, ?_⟩, rfl⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext b
      show not (not (boolNotFlow.act n b)) = not (boolNotFlow.act n (not b))
      exact congrArg not (congrFun ih b)
  · intro ⟨φ, hφ⟩
    have heq := φ.equivariant (1 : Nat)
    have hfalse := congrFun heq false
    rw [hφ] at hfalse
    exact Bool.false_ne_true hfalse

end OMA.P_mo_171438

-- ============================================================================
-- Official OMA Solution Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_171438.main :=
  ⟨fun M C =>
     ⟨OMA.P_mo_171438.functorToFlow_flowToFunctor M C,
      OMA.P_mo_171438.flowToFunctor_functorToFlow M C,
      OMA.P_mo_171438.flowHomToNatTrans_id M C,
      fun φ ψ => OMA.P_mo_171438.flowHomToNatTrans_comp M C φ ψ,
      fun φ => OMA.P_mo_171438.natTransToFlowHom_flowHomToNatTrans M C φ,
      fun α => OMA.P_mo_171438.flowHomToNatTrans_natTransToFlowHom M C α⟩,
   OMA.P_mo_171438.natFlow_unique,
   OMA.P_mo_171438.boolNot_witnesses⟩
