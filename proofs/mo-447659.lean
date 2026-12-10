import OMAStatements.S_mo_447659

namespace OMA.S_mo_447659

/-! ### Part 1: Projective Right Quillen Preservation of `F*` -/

private theorem part1_right_quillen
    (I J : SmallCat) (M : ModelCat) (F : CatFunctor I J)
    (D₁ D₂ : Diag J M) (α : DiagNat D₁ D₂) :
    (ProjFib α → ProjFib (pullbackNat F α)) ∧
    (ProjFib α ∧ ProjWE α → ProjFib (pullbackNat F α) ∧ ProjWE (pullbackNat F α)) :=
  ⟨fun hfib i => hfib (F.obj i),
   fun ⟨hfib, hwe⟩ => ⟨fun i => hfib (F.obj i), fun i => hwe (F.obj i)⟩⟩

/-! ### Part 2: Positive Consequences of `L ⊣ F` (`BI ≃ BJ`) -/

private theorem cocone_ext {I : SmallCat} {M : ModelCat} {D : Diag I M} {Z : M.C.Obj}
    {c₁ c₂ : Cocone I M D Z} (h : ∀ i : I.Obj, c₁.leg i = c₂.leg i) : c₁ = c₂ := by
  cases c₁
  cases c₂
  have hl : _ = _ := funext h
  cases hl
  rfl

private theorem part2_adj_consequences
    (I J : SmallCat) (M : ModelCat)
    (L : CatFunctor J I) (F : CatFunctor I J) (adj : CatAdjunction L F) :
    (∀ (D : Diag J M) (Z : M.C.Obj),
      (∀ c : Cocone J M D Z, coconeExtend adj D Z (coconeRestrict F D Z c) = c) ∧
      (∀ d : Cocone I M (pullback F D) Z, coconeRestrict F D Z (coconeExtend adj D Z d) = d)) ∧
    (∀ D : Diag J M, IsLocConst D → ProjWE (unitDiagNat adj D)) ∧
    (∀ E : Diag I M, IsLocConst E → ProjWE (counitDiagNat adj E)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D Z
    constructor
    · intro c
      apply cocone_ext
      intro j
      exact c.comm (adj.unit j)
    · intro d
      apply cocone_ext
      intro i
      dsimp only [coconeRestrict, coconeExtend, pullback, compFunctor]
      have hcomm := d.comm (adj.counit i)
      dsimp only [pullback, compFunctor] at hcomm
      rw [← hcomm, M.C.comp_assoc, ← D.map_comp, adj.triangle_right i, D.map_id, M.C.comp_id]
  · intro D hlc j
    exact hlc (adj.unit j)
  · intro E hlc i
    exact hlc (adj.counit i)

/-! ### Part 3: Concrete Counterexample (`1 → 2` with `p ⊣ F` on `finSetModelCat`) -/

private def oneCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def ArrowHom : Bool → Bool → Type
  | false, false => Unit
  | false, true => Unit
  | true, false => Empty
  | true, true => Unit

private def arrowId : ∀ b : Bool, ArrowHom b b
  | false => ()
  | true => ()

private def arrowComp : ∀ {a b c : Bool}, ArrowHom b c → ArrowHom a b → ArrowHom a c
  | false, false, false, _, _ => ()
  | false, false, true, _, _ => ()
  | false, true, true, _, _ => ()
  | true, true, true, _, _ => ()
  | true, false, _, _, f => Empty.elim f
  | _, true, false, g, _ => Empty.elim g

private def arrowCat : SmallCat where
  Obj := Bool
  Hom := ArrowHom
  id := arrowId
  comp := arrowComp
  id_comp {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · exact Empty.elim f
    · rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · exact Empty.elim f
    · rfl
  comp_assoc {a b c d} h g f := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

private def pToOne : CatFunctor arrowCat oneCat where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def oneToTwo : CatFunctor oneCat arrowCat where
  obj _ := true
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def termAdj : CatAdjunction pToOne oneToTwo where
  unit j := by cases j <;> exact ()
  counit _ := ()
  unit_nat {j₁ j₂} u := by
    cases j₁ <;> cases j₂
    · rfl
    · rfl
    · exact Empty.elim u
    · rfl
  counit_nat _ := rfl
  triangle_right _ := rfl
  triangle_left _ := rfl

private def finSetCat : SmallCat where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def finSetModelCat : ModelCat where
  C := finSetCat
  W f := Function.Bijective f
  Cof _ := True
  Fib _ := True
  W_id _ := Function.bijective_id
  W_comp _ _ hg hf := hg.comp hf
  Fib_id _ := trivial

private def leftKanObj (A : Diag oneCat finSetModelCat) : Bool → Nat
  | false => 0
  | true => A.obj ()

private def leftKanMap (A : Diag oneCat finSetModelCat) :
    ∀ {a b : Bool}, ArrowHom a b → (Fin (leftKanObj A a) → Fin (leftKanObj A b))
  | false, false, _ => fun x => Fin.elim0 x
  | false, true, _ => fun x => Fin.elim0 x
  | true, false, f => Empty.elim f
  | true, true, _ => fun x => x

private def leftKan (A : Diag oneCat finSetModelCat) : Diag arrowCat finSetModelCat where
  obj := leftKanObj A
  map := leftKanMap A
  map_id a := by
    cases a
    · funext x; exact Fin.elim0 x
    · rfl
  map_comp {a b c} g f := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | (funext x; exact Fin.elim0 x) | exact Empty.elim f | exact Empty.elim g

private theorem diagNat_ext {I : SmallCat} {M : ModelCat} {D₁ D₂ : Diag I M}
    {α β : DiagNat D₁ D₂} (h : ∀ i : I.Obj, α.app i = β.app i) : α = β := by
  cases α
  cases β
  have ha : _ = _ := funext h
  cases ha
  rfl

private def leftKanAdjEquiv (A : Diag oneCat finSetModelCat) (D : Diag arrowCat finSetModelCat) :
    DiagNat (leftKan A) D ≃ DiagNat A (pullback oneToTwo D) where
  toFun α := {
    app := fun u => by cases u; exact α.app true
    naturality := fun {i₁ i₂} u => by
      cases i₁; cases i₂; cases u
      have hA : A.map (oneCat.id ()) = finSetCat.id (A.obj ()) := A.map_id ()
      have hD : D.map (arrowCat.id true) = finSetCat.id (D.obj true) := D.map_id true
      dsimp only [pullback, compFunctor, oneToTwo, oneCat, arrowCat, arrowId] at hA hD ⊢
      rw [hA, hD]
      rfl
  }
  invFun β := {
    app := fun b => match b with
      | false => fun x => Fin.elim0 x
      | true => β.app ()
    naturality := fun {b₁ b₂} u => by
      cases b₁ <;> cases b₂
      · funext x; exact Fin.elim0 x
      · funext x; exact Fin.elim0 x
      · exact Empty.elim u
      · cases u
        have hD : D.map (arrowCat.id true) = finSetCat.id (D.obj true) := D.map_id true
        dsimp only [leftKan, leftKanMap, arrowCat, arrowId] at hD ⊢
        rw [hD]
        rfl
  }
  left_inv α := by
    apply diagNat_ext
    intro b
    cases b
    · funext x; exact Fin.elim0 x
    · rfl
  right_inv β := by
    apply diagNat_ext
    intro u
    cases u
    rfl

private def constOneDiag : Diag arrowCat finSetModelCat where
  obj _ := (1 : Nat)
  map _ x := x
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem part3_counterexample :
    ∃ (I J : SmallCat) (L : CatFunctor J I) (F : CatFunctor I J)
      (adj : CatAdjunction L F) (M : ModelCat)
      (F_left : Diag I M → Diag J M)
      (adjNat : ∀ (A : Diag I M) (D : Diag J M),
        DiagNat (F_left A) D ≃ DiagNat A (pullback F D))
      (D : Diag J M),
      IsLocConst D ∧
      ProjWE (unitDiagNat adj D) ∧
      ¬ ProjWE ((adjNat (pullback F D) D).symm
        { app := fun i => M.C.id ((pullback F D).obj i)
          naturality := fun u => by rw [M.C.id_comp, M.C.comp_id] }) := by
  refine ⟨oneCat, arrowCat, pToOne, oneToTwo, termAdj, finSetModelCat,
    leftKan, leftKanAdjEquiv, constOneDiag, ?_, ?_, ?_⟩
  · intro _ _ _
    exact Function.bijective_id
  · intro j
    exact Function.bijective_id
  · intro hwe
    have hfalse := hwe false
    rcases hfalse.2 (⟨0, Nat.zero_lt_one⟩ : Fin 1) with ⟨x, _⟩
    exact Fin.elim0 x

end OMA.S_mo_447659

theorem OMA.solution : type_of% @OMA.S_mo_447659.main :=
  ⟨OMA.S_mo_447659.part1_right_quillen,
   OMA.S_mo_447659.part2_adj_consequences,
   OMA.S_mo_447659.part3_counterexample⟩
