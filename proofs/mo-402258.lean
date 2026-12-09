import OMAStatements.S_mo_402258
import Mathlib.Logic.Equiv.Defs

/-!
# Proof of MathOverflow 402258 — Classification of Biclosed Monoidal Structures on `2-Cat`

Pure constructive proof (zero `Classical.choice`) of all six clauses:
1. Exact representability `Strict2Functor (Square2Cat k) C ≃ SquareData k C` for all 5 flavors;
2. Symmetry of `cartesian`, `funny`, `pseudoGray` and transpose duality `laxGray ≃ oplaxGray`;
3. Pairwise non-isomorphism of all 5 flavors under `BoundarySquareBiMap`;
4. 1-categorical collapse (`laxGray`, `oplaxGray`, `pseudoGray` ≃ `cartesian` on locally discrete 2-cats);
5. Concrete positive & negative separation witnesses (`Square2Cat .laxGray` and `Square2Cat .funny`).
-/

namespace OMA.P_mo_402258

open OMA.S_mo_402258

/-! ### 1. Helper Lemmas -/

private theorem cast2_trans (K : Strict2Cat) {A B : K.Obj}
    {u₁ u₂ u₃ v₁ v₂ v₃ : K.Hom1 A B}
    (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃)
    (γ : K.Hom2 u₁ v₁) :
    cast2 K hu₂ hv₂ (cast2 K hu₁ hv₁ γ) = cast2 K (hu₁.trans hu₂) (hv₁.trans hv₂) γ := by
  cases hu₁; cases hu₂; cases hv₁; cases hv₂; rfl

private theorem cast2_vcomp (K : Strict2Cat) {A B : K.Obj}
    {u₁ u₂ v₁ v₂ w₁ w₂ : K.Hom1 A B}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    (x : K.Hom2 v₁ w₁) (y : K.Hom2 u₁ v₁) :
    cast2 K hu hw (K.vcomp x y) = K.vcomp (cast2 K hv hw x) (cast2 K hu hv y) := by
  cases hu; cases hv; cases hw; rfl

private theorem cast2_id2 (K : Strict2Cat) {A B : K.Obj} {u v : K.Hom1 A B}
    (h : u = v) : cast2 K h h (K.id2 u) = K.id2 v := by
  cases h; rfl

private def transportHom2 (L : Strict2Cat) {X₁ X₂ Y₁ Y₂ : L.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {u v : L.Hom1 X₁ Y₁} (α : L.Hom2 u v) :
    L.Hom2 (hX ▸ hY ▸ u) (hX ▸ hY ▸ v) := by
  cases hX; cases hY; exact α

private theorem strict2Functor_ext {K L : Strict2Cat} {F G : Strict2Functor K L}
    (hObj : ∀ A, F.onObj A = G.onObj A)
    (h1 : ∀ {A B : K.Obj} (f : K.Hom1 A B),
      (hObj A) ▸ (hObj B) ▸ F.onHom1 f = G.onHom1 f)
    (h2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B} (α : K.Hom2 f g),
      cast2 L (h1 f) (h1 g) (transportHom2 L (hObj A) (hObj B) (F.onHom2 α)) =
        G.onHom2 α) :
    F = G := by
  cases F with | mk Fobj F1 F2 Fid1 Fcomp1 Fid2 Fv Fh =>
  cases G with | mk Gobj G1 G2 Gid1 Gcomp1 Gid2 Gv Gh =>
  dsimp only at hObj h1 h2
  have hObjEq : Fobj = Gobj := funext hObj
  cases hObjEq
  have h1Eq : @F1 = @G1 := by
    funext A B f
    exact h1 f
  cases h1Eq
  have h2Eq : @F2 = @G2 := by
    funext A B f g α
    exact h2 α
  cases h2Eq
  rfl

/-! ### 2. Exact Representability `Strict2Functor (Square2Cat k) C ≃ SquareData k C` -/

/-- Extract a `SquareData k C` from a strict 2-functor `Square2Cat k → C`. -/
def funToSquare (k : HomFlavor) (C : Strict2Cat)
    (F : Strict2Functor (Square2Cat k) C) : SquareData k C where
  c00 := F.onObj .v00
  c01 := F.onObj .v01
  c10 := F.onObj .v10
  c11 := F.onObj .v11
  f := F.onHom1 (A := .v00) (B := .v01) PUnit.unit
  u := F.onHom1 (A := .v00) (B := .v10) PUnit.unit
  v := F.onHom1 (A := .v01) (B := .v11) PUnit.unit
  g := F.onHom1 (A := .v10) (B := .v11) PUnit.unit
  fill :=
    let hgu : F.onHom1 ((Square2Cat k).comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit) =
        C.comp1 (F.onHom1 (A := .v10) (B := .v11) PUnit.unit)
                (F.onHom1 (A := .v00) (B := .v10) PUnit.unit) :=
      F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit
    let hvf : F.onHom1 ((Square2Cat k).comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit) =
        C.comp1 (F.onHom1 (A := .v01) (B := .v11) PUnit.unit)
                (F.onHom1 (A := .v00) (B := .v01) PUnit.unit) :=
      F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit
    match k, F, hgu, hvf with
    | .cartesian, _, hgu, hvf => ⟨hgu.symm.trans hvf⟩
    | .funny, _, _, _ => PUnit.unit
    | .laxGray, F, hgu, hvf =>
        cast2 C hgu hvf (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) ⟨Or.inl rfl⟩)
    | .oplaxGray, F, hgu, hvf =>
        cast2 C hvf hgu (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) ⟨Or.inl rfl⟩)
    | .pseudoGray, F, hgu, hvf =>
        { fwd := cast2 C hgu hvf (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) PUnit.unit)
          bwd := cast2 C hvf hgu (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) PUnit.unit)
          bwd_fwd :=
            (cast2_vcomp C hgu hvf hgu
              (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) PUnit.unit)
              (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) PUnit.unit)).symm.trans
              ((congrArg (cast2 C hgu hgu) (F.map_vcomp (A := .v00) (B := .v11)
                (f := false) (g := true) (h := false) PUnit.unit PUnit.unit).symm).trans
              ((congrArg (cast2 C hgu hgu) (F.map_id2 (A := .v00) (B := .v11) false)).trans
              (cast2_id2 C hgu)))
          fwd_bwd :=
            (cast2_vcomp C hvf hgu hvf
              (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) PUnit.unit)
              (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) PUnit.unit)).symm.trans
              ((congrArg (cast2 C hvf hvf) (F.map_vcomp (A := .v00) (B := .v11)
                (f := true) (g := false) (h := true) PUnit.unit PUnit.unit).symm).trans
              ((congrArg (cast2 C hvf hvf) (F.map_id2 (A := .v00) (B := .v11) true)).trans
              (cast2_id2 C hvf))) }

private def sqObjMap {k : HomFlavor} {C : Strict2Cat} (s : SquareData k C) : SqObj → C.Obj
  | .v00 => s.c00
  | .v01 => s.c01
  | .v10 => s.c10
  | .v11 => s.c11

private def sqHom1Map (k : HomFlavor) {C : Strict2Cat} (s : SquareData k C) :
    ∀ {a b : SqObj}, SqHom1 k a b → C.Hom1 (sqObjMap s a) (sqObjMap s b)
  | .v00, .v00, _ => C.id1 s.c00
  | .v00, .v01, _ => s.f
  | .v00, .v10, _ => s.u
  | .v00, .v11, p =>
      match k, s, p with
      | .cartesian, s, _ => C.comp1 s.g s.u
      | .funny, s, false => C.comp1 s.g s.u
      | .funny, s, true => C.comp1 s.v s.f
      | .pseudoGray, s, false => C.comp1 s.g s.u
      | .pseudoGray, s, true => C.comp1 s.v s.f
      | .laxGray, s, false => C.comp1 s.g s.u
      | .laxGray, s, true => C.comp1 s.v s.f
      | .oplaxGray, s, false => C.comp1 s.g s.u
      | .oplaxGray, s, true => C.comp1 s.v s.f
  | .v01, .v00, p => PEmpty.elim p
  | .v01, .v01, _ => C.id1 s.c01
  | .v01, .v10, p => PEmpty.elim p
  | .v01, .v11, _ => s.v
  | .v10, .v00, p => PEmpty.elim p
  | .v10, .v01, p => PEmpty.elim p
  | .v10, .v10, _ => C.id1 s.c10
  | .v10, .v11, _ => s.g
  | .v11, .v00, p => PEmpty.elim p
  | .v11, .v01, p => PEmpty.elim p
  | .v11, .v10, p => PEmpty.elim p
  | .v11, .v11, _ => C.id1 s.c11

private def sqHom2Map (k : HomFlavor) {C : Strict2Cat} (s : SquareData k C) :
    ∀ {a b : SqObj} {p q : SqHom1 k a b},
      SqHom2 k p q → C.Hom2 (sqHom1Map k s p) (sqHom1Map k s q)
  | .v00, .v00, _, _, _ => C.id2 (C.id1 s.c00)
  | .v00, .v01, _, _, _ => C.id2 s.f
  | .v00, .v10, _, _, _ => C.id2 s.u
  | .v00, .v11, p, q, α =>
      match k, s, p, q, α with
      | .cartesian, s, _, _, _ => C.id2 (C.comp1 s.g s.u)
      | .funny, s, false, false, _ => C.id2 (C.comp1 s.g s.u)
      | .funny, _, false, true, α => False.elim (Bool.noConfusion α.down)
      | .funny, _, true, false, α => False.elim (Bool.noConfusion α.down)
      | .funny, s, true, true, _ => C.id2 (C.comp1 s.v s.f)
      | .pseudoGray, s, false, false, _ => C.id2 (C.comp1 s.g s.u)
      | .pseudoGray, s, false, true, _ => s.fill.fwd
      | .pseudoGray, s, true, false, _ => s.fill.bwd
      | .pseudoGray, s, true, true, _ => C.id2 (C.comp1 s.v s.f)
      | .laxGray, s, false, false, _ => C.id2 (C.comp1 s.g s.u)
      | .laxGray, s, false, true, _ => s.fill
      | .laxGray, _, true, false, α =>
          False.elim (by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .laxGray, s, true, true, _ => C.id2 (C.comp1 s.v s.f)
      | .oplaxGray, s, false, false, _ => C.id2 (C.comp1 s.g s.u)
      | .oplaxGray, _, false, true, α =>
          False.elim (by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .oplaxGray, s, true, false, _ => s.fill
      | .oplaxGray, s, true, true, _ => C.id2 (C.comp1 s.v s.f)
  | .v01, .v00, p, _, _ => PEmpty.elim p
  | .v01, .v01, _, _, _ => C.id2 (C.id1 s.c01)
  | .v01, .v10, p, _, _ => PEmpty.elim p
  | .v01, .v11, _, _, _ => C.id2 s.v
  | .v10, .v00, p, _, _ => PEmpty.elim p
  | .v10, .v01, p, _, _ => PEmpty.elim p
  | .v10, .v10, _, _, _ => C.id2 (C.id1 s.c10)
  | .v10, .v11, _, _, _ => C.id2 s.g
  | .v11, .v00, p, _, _ => PEmpty.elim p
  | .v11, .v01, p, _, _ => PEmpty.elim p
  | .v11, .v10, p, _, _ => PEmpty.elim p
  | .v11, .v11, _, _, _ => C.id2 (C.id1 s.c11)

/-- Construct a strict 2-functor `Square2Cat k → C` from `SquareData k C`. -/
def squareToFun (k : HomFlavor) (C : Strict2Cat)
    (s : SquareData k C) : Strict2Functor (Square2Cat k) C where
  onObj := sqObjMap s
  onHom1 := sqHom1Map k s
  onHom2 := sqHom2Map k s
  map_id1 a := by cases a <;> rfl
  map_comp1 {a b c} g f := by
    cases a <;> cases b <;> (try exact PEmpty.elim f) <;>
      cases c <;> (try exact PEmpty.elim g)
    all_goals first
      | exact (C.comp1_id_left _).symm
      | exact (C.comp1_id_right _).symm
      | (cases k <;> first | rfl | exact s.fill.down)
  map_id2 {a b} f := by
    cases a <;> cases b <;> (try exact PEmpty.elim f)
    all_goals first | rfl | (cases k <;> first | rfl | (cases f <;> rfl))
  map_vcomp {a b f g h} β α := by
    cases a <;> cases b <;> (try exact PEmpty.elim f)
    all_goals first
      | exact (C.vcomp_id_left _).symm
      | (cases k
         · exact (C.vcomp_id_left _).symm
         · cases f <;> cases g <;> cases h
           all_goals first
             | exact (C.vcomp_id_left _).symm
             | exact False.elim (Bool.noConfusion α.down)
             | exact False.elim (Bool.noConfusion β.down)
         · cases f <;> cases g <;> cases h
           all_goals first
             | exact (C.vcomp_id_left _).symm
             | exact (C.vcomp_id_right _).symm
             | exact s.fill.bwd_fwd.symm
             | exact s.fill.fwd_bwd.symm
         · cases f <;> cases g <;> cases h
           all_goals first
             | exact (C.vcomp_id_left _).symm
             | exact (C.vcomp_id_right _).symm
             | (rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
             | (rcases β.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
         · cases f <;> cases g <;> cases h
           all_goals first
             | exact (C.vcomp_id_left _).symm
             | exact (C.vcomp_id_right _).symm
             | (rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
             | (rcases β.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2))
  map_hcomp {a b c f₁ f₂ g₁ g₂} β α := by
    have hL : ∀ {X Y : C.Obj} {u₁ u₂ : C.Hom1 X Y} (γ : C.Hom2 u₁ u₂),
        cast2 C (C.comp1_id_left u₁).symm (C.comp1_id_left u₂).symm γ =
          C.hcomp (C.id2 (C.id1 Y)) γ := by
      intro _ _ u₁ u₂ γ
      have h := C.hcomp_id1_left γ
      change cast2 C (C.comp1_id_left u₁) (C.comp1_id_left u₂) (C.hcomp (C.id2 (C.id1 _)) γ) = γ at h
      have h2 := congrArg (cast2 C (C.comp1_id_left u₁).symm (C.comp1_id_left u₂).symm) h.symm
      rw [cast2_trans] at h2
      exact h2
    have hR : ∀ {X Y : C.Obj} {u₁ u₂ : C.Hom1 X Y} (γ : C.Hom2 u₁ u₂),
        cast2 C (C.comp1_id_right u₁).symm (C.comp1_id_right u₂).symm γ =
          C.hcomp γ (C.id2 (C.id1 X)) := by
      intro _ _ u₁ u₂ γ
      have h := C.hcomp_id1_right γ
      change cast2 C (C.comp1_id_right u₁) (C.comp1_id_right u₂) (C.hcomp γ (C.id2 (C.id1 _))) = γ at h
      have h2 := congrArg (cast2 C (C.comp1_id_right u₁).symm (C.comp1_id_right u₂).symm) h.symm
      rw [cast2_trans] at h2
      exact h2
    cases a <;> cases b <;> (try exact PEmpty.elim f₁) <;>
      cases c <;> (try exact PEmpty.elim g₁)
    all_goals first
      | exact (hL _).trans (by rfl)
      | exact (hR _).trans (by rfl)
      | (cases k
         · change cast2 C s.fill.down s.fill.down (C.id2 (C.comp1 s.g s.u)) = C.hcomp (C.id2 s.v) (C.id2 s.f)
           rw [cast2_id2, C.hcomp_id2]
         · exact (C.hcomp_id2 _ _).symm
         · exact (C.hcomp_id2 _ _).symm
         · exact (C.hcomp_id2 _ _).symm
         · exact (C.hcomp_id2 _ _).symm)
      | (cases k <;> exact (C.hcomp_id2 _ _).symm)

/-- Representability equivalence `Strict2Functor (Square2Cat k) C ≃ SquareData k C`. -/
def repEquiv (k : HomFlavor) (C : Strict2Cat) :
    Strict2Functor (Square2Cat k) C ≃ SquareData k C where
  toFun := funToSquare k C
  invFun := squareToFun k C
  left_inv F := by
    refine strict2Functor_ext (fun a => by cases a <;> rfl) ?_ ?_
    · intro a b x
      cases a <;> cases b <;> (try exact PEmpty.elim x)
      · exact (F.map_id1 .v00).symm
      · rfl
      · rfl
      · cases k
        · exact (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm
        · cases x
          · exact (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm
          · exact (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit).symm
        · cases x
          · exact (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm
          · exact (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit).symm
        · cases x
          · exact (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm
          · exact (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit).symm
        · cases x
          · exact (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm
          · exact (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit).symm
      · exact (F.map_id1 .v01).symm
      · rfl
      · exact (F.map_id1 .v10).symm
      · rfl
      · exact (F.map_id1 .v11).symm
    · intro a b p q α
      cases a <;> cases b <;> (try exact PEmpty.elim p)
      · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v00) PUnit.unit).symm
      · exact (F.map_id2 (A := .v00) (B := .v01) PUnit.unit).symm
      · exact (F.map_id2 (A := .v00) (B := .v10) PUnit.unit).symm
      · cases k
        · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) PUnit.unit).symm
        · cases p <;> cases q
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) false).symm
          · exact False.elim (Bool.noConfusion α.down)
          · exact False.elim (Bool.noConfusion α.down)
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) true).symm
        · cases p <;> cases q
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) false).symm
          · exact cast2_trans C _ _ _ _ (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) PUnit.unit)
          · exact cast2_trans C _ _ _ _ (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) PUnit.unit)
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) true).symm
        · cases p <;> cases q
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) false).symm
          · exact cast2_trans C _ _ _ _ (F.onHom2 (A := .v00) (B := .v11) (f := false) (g := true) ⟨Or.inl rfl⟩)
          · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) true).symm
        · cases p <;> cases q
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) false).symm
          · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
          · exact cast2_trans C _ _ _ _ (F.onHom2 (A := .v00) (B := .v11) (f := true) (g := false) ⟨Or.inl rfl⟩)
          · exact (cast2_id2 C _).trans (F.map_id2 (A := .v00) (B := .v11) true).symm
      · exact (cast2_id2 C _).trans (F.map_id2 (A := .v01) (B := .v01) PUnit.unit).symm
      · exact (F.map_id2 (A := .v01) (B := .v11) PUnit.unit).symm
      · exact (cast2_id2 C _).trans (F.map_id2 (A := .v10) (B := .v10) PUnit.unit).symm
      · exact (F.map_id2 (A := .v10) (B := .v11) PUnit.unit).symm
      · exact (cast2_id2 C _).trans (F.map_id2 (A := .v11) (B := .v11) PUnit.unit).symm
  right_inv s := by
    cases k <;> cases s with | mk c00 c01 c10 c11 f u v g fill =>
    all_goals rfl

/-! ### 3. Symmetry and Lax/Oplax Transpose Duality -/

def swapSquareFun (k : HomFlavor) (C : Strict2Cat)
    (s : SquareData k C) : SquareData (swapFlavor k) C where
  c00 := s.c00
  c01 := s.c10
  c10 := s.c01
  c11 := s.c11
  f := s.u
  u := s.f
  v := s.g
  g := s.v
  fill :=
    match k, s with
    | .cartesian, s => ⟨s.fill.down.symm⟩
    | .funny, _ => PUnit.unit
    | .pseudoGray, s => ⟨s.fill.bwd, s.fill.fwd, s.fill.fwd_bwd, s.fill.bwd_fwd⟩
    | .laxGray, s => s.fill
    | .oplaxGray, s => s.fill

def swapSquareEquiv (k : HomFlavor) (C : Strict2Cat) :
    SquareData k C ≃ SquareData (swapFlavor k) C where
  toFun := swapSquareFun k C
  invFun s :=
    have hinv : swapFlavor (swapFlavor k) = k := by cases k <;> rfl
    hinv ▸ swapSquareFun (swapFlavor k) C s
  left_inv s := by cases k <;> cases s <;> rfl
  right_inv s := by cases k <;> cases s <;> rfl

/-! ### 4. Pairwise Non-Isomorphism of All Five Biclosed Structures -/

private def hasCompEq (k : HomFlavor) : Prop :=
  sqComp1 k (a := .v00) (b := .v10) (c := .v11) PUnit.unit PUnit.unit =
    sqComp1 k (a := .v00) (b := .v01) (c := .v11) PUnit.unit PUnit.unit

private def hasFwd2 (k : HomFlavor) : Prop :=
  Nonempty (SqHom2 k
    (sqComp1 k (a := .v00) (b := .v10) (c := .v11) PUnit.unit PUnit.unit)
    (sqComp1 k (a := .v00) (b := .v01) (c := .v11) PUnit.unit PUnit.unit))

private def hasBwd2 (k : HomFlavor) : Prop :=
  Nonempty (SqHom2 k
    (sqComp1 k (a := .v00) (b := .v01) (c := .v11) PUnit.unit PUnit.unit)
    (sqComp1 k (a := .v00) (b := .v10) (c := .v11) PUnit.unit PUnit.unit))

private theorem vertexFix_pres_compEq {k₁ k₂ : HomFlavor}
    (F : Strict2Functor (Square2Cat k₁) (Square2Cat k₂))
    (hObj : ∀ a, F.onObj a = a) :
    hasCompEq k₁ → hasCompEq k₂ := by
  intro hEq
  unfold hasCompEq at hEq ⊢
  have hF : sqComp1 k₂ (F.onHom1 (A := .v10) (B := .v11) PUnit.unit)
                       (F.onHom1 (A := .v00) (B := .v10) PUnit.unit) =
            sqComp1 k₂ (F.onHom1 (A := .v01) (B := .v11) PUnit.unit)
                       (F.onHom1 (A := .v00) (B := .v01) PUnit.unit) :=
    (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit).symm.trans
      ((congrArg (F.onHom1 (A := .v00) (B := .v11)) hEq).trans
      (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit))
  have htr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : SqObj}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      (g : SqHom1 k₂ b₁ d₁) (u : SqHom1 k₂ a₁ b₁)
      (v : SqHom1 k₂ c₁ d₁) (f : SqHom1 k₂ a₁ c₁),
      sqComp1 k₂ g u = sqComp1 k₂ v f →
      sqComp1 k₂ (hb ▸ hd ▸ g) (ha ▸ hb ▸ u) = sqComp1 k₂ (hc ▸ hd ▸ v) (ha ▸ hc ▸ f) := by
    intro _ _ _ _ _ _ _ _ ha hb hc hd g u v f h
    cases ha; cases hb; cases hc; cases hd; exact h
  exact htr (hObj .v00) (hObj .v10) (hObj .v01) (hObj .v11) _ _ _ _ hF

private theorem vertexFix_pres_fwd2 {k₁ k₂ : HomFlavor}
    (F : Strict2Functor (Square2Cat k₁) (Square2Cat k₂))
    (hObj : ∀ a, F.onObj a = a) :
    hasFwd2 k₁ → hasFwd2 k₂ := by
  rintro ⟨α⟩
  have β := cast2 (Square2Cat k₂)
    (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit)
    (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit)
    (F.onHom2 α)
  have htr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : SqObj}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      (g : SqHom1 k₂ b₁ d₁) (u : SqHom1 k₂ a₁ b₁)
      (v : SqHom1 k₂ c₁ d₁) (f : SqHom1 k₂ a₁ c₁),
      SqHom2 k₂ (sqComp1 k₂ g u) (sqComp1 k₂ v f) →
      SqHom2 k₂ (sqComp1 k₂ (hb ▸ hd ▸ g) (ha ▸ hb ▸ u)) (sqComp1 k₂ (hc ▸ hd ▸ v) (ha ▸ hc ▸ f)) := by
    intro _ _ _ _ _ _ _ _ ha hb hc hd g u v f γ
    cases ha; cases hb; cases hc; cases hd; exact γ
  exact ⟨htr (hObj .v00) (hObj .v10) (hObj .v01) (hObj .v11) _ _ _ _ β⟩

private theorem vertexFix_pres_bwd2 {k₁ k₂ : HomFlavor}
    (F : Strict2Functor (Square2Cat k₁) (Square2Cat k₂))
    (hObj : ∀ a, F.onObj a = a) :
    hasBwd2 k₁ → hasBwd2 k₂ := by
  rintro ⟨α⟩
  have β := cast2 (Square2Cat k₂)
    (F.map_comp1 (A := .v00) (B := .v01) (C := .v11) PUnit.unit PUnit.unit)
    (F.map_comp1 (A := .v00) (B := .v10) (C := .v11) PUnit.unit PUnit.unit)
    (F.onHom2 α)
  have htr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : SqObj}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      (g : SqHom1 k₂ b₁ d₁) (u : SqHom1 k₂ a₁ b₁)
      (v : SqHom1 k₂ c₁ d₁) (f : SqHom1 k₂ a₁ c₁),
      SqHom2 k₂ (sqComp1 k₂ v f) (sqComp1 k₂ g u) →
      SqHom2 k₂ (sqComp1 k₂ (hc ▸ hd ▸ v) (ha ▸ hc ▸ f)) (sqComp1 k₂ (hb ▸ hd ▸ g) (ha ▸ hb ▸ u)) := by
    intro _ _ _ _ _ _ _ _ ha hb hc hd g u v f γ
    cases ha; cases hb; cases hc; cases hd; exact γ
  exact ⟨htr (hObj .v00) (hObj .v10) (hObj .v01) (hObj .v11) _ _ _ _ β⟩

private theorem five_flavors_distinct (k₁ k₂ : HomFlavor)
    (hB : Nonempty (BoundarySquareBiMap k₁ k₂)) : k₁ = k₂ := by
  rcases hB with ⟨B⟩
  have hEqIff : hasCompEq k₁ ↔ hasCompEq k₂ :=
    ⟨vertexFix_pres_compEq B.toFun B.to_onObj, vertexFix_pres_compEq B.invFun B.inv_onObj⟩
  have hFwdIff : hasFwd2 k₁ ↔ hasFwd2 k₂ :=
    ⟨vertexFix_pres_fwd2 B.toFun B.to_onObj, vertexFix_pres_fwd2 B.invFun B.inv_onObj⟩
  have hBwdIff : hasBwd2 k₁ ↔ hasBwd2 k₂ :=
    ⟨vertexFix_pres_bwd2 B.toFun B.to_onObj, vertexFix_pres_bwd2 B.invFun B.inv_onObj⟩
  have hNoF : ¬ hasFwd2 .funny := by rintro ⟨α⟩; exact Bool.noConfusion α.down
  have hNoO : ¬ hasFwd2 .oplaxGray := by
    rintro ⟨α⟩; rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
  have hNoBF : ¬ hasBwd2 .funny := by rintro ⟨α⟩; exact Bool.noConfusion α.down
  have hNoBL : ¬ hasBwd2 .laxGray := by
    rintro ⟨α⟩; rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
  cases k₁ <;> cases k₂
  all_goals first
    | rfl
    | exact Bool.noConfusion (hEqIff.mp rfl)
    | exact Bool.noConfusion (hEqIff.mpr rfl)
    | exact False.elim (hNoF (hFwdIff.mp ⟨PUnit.unit⟩))
    | exact False.elim (hNoF (hFwdIff.mpr ⟨PUnit.unit⟩))
    | exact False.elim (hNoF (hFwdIff.mp ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoF (hFwdIff.mpr ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoO (hFwdIff.mp ⟨PUnit.unit⟩))
    | exact False.elim (hNoO (hFwdIff.mpr ⟨PUnit.unit⟩))
    | exact False.elim (hNoO (hFwdIff.mp ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoO (hFwdIff.mpr ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoBF (hBwdIff.mp ⟨PUnit.unit⟩))
    | exact False.elim (hNoBF (hBwdIff.mpr ⟨PUnit.unit⟩))
    | exact False.elim (hNoBF (hBwdIff.mp ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoBF (hBwdIff.mpr ⟨⟨Or.inl rfl⟩⟩))
    | exact False.elim (hNoBL (hBwdIff.mp ⟨PUnit.unit⟩))
    | exact False.elim (hNoBL (hBwdIff.mpr ⟨PUnit.unit⟩))

/-! ### 5. 1-Categorical Collapse (Foltz–Kelly–Lair Contrast) -/

private def collapseLax (C : Strict2Cat) (hD : IsLocallyDiscrete C) :
    SquareData .laxGray C ≃ SquareData .cartesian C where
  toFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill := ⟨hD.1 s.fill⟩ }
  invFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill := s.fill.down ▸ C.id2 (C.comp1 s.g s.u) }
  left_inv s := by
    cases s with | mk c00 c01 c10 c11 f u v g fill =>
    dsimp only
    congr 1
    have hEq : C.comp1 g u = C.comp1 v f := hD.1 fill
    have huniq : ∀ {p q : C.Hom1 c00 c11} (α : C.Hom2 p q) (h : p = q),
        h ▸ C.id2 p = α := by
      intro p q α h; cases h; exact (hD.2 α).symm
    exact huniq fill hEq
  right_inv s := by cases s; rfl

private def collapseOplax (C : Strict2Cat) (hD : IsLocallyDiscrete C) :
    SquareData .oplaxGray C ≃ SquareData .cartesian C where
  toFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill := ⟨(hD.1 s.fill).symm⟩ }
  invFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill := s.fill.down.symm ▸ C.id2 (C.comp1 s.v s.f) }
  left_inv s := by
    cases s with | mk c00 c01 c10 c11 f u v g fill =>
    dsimp only
    congr 1
    have hEq : C.comp1 v f = C.comp1 g u := hD.1 fill
    have huniq : ∀ {p q : C.Hom1 c00 c11} (α : C.Hom2 p q) (h : p = q),
        h ▸ C.id2 p = α := by
      intro p q α h; cases h; exact (hD.2 α).symm
    exact huniq fill hEq
  right_inv s := by cases s; rfl

private def collapsePseudo (C : Strict2Cat) (hD : IsLocallyDiscrete C) :
    SquareData .pseudoGray C ≃ SquareData .cartesian C where
  toFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill := ⟨hD.1 s.fill.fwd⟩ }
  invFun s :=
    { c00 := s.c00, c01 := s.c01, c10 := s.c10, c11 := s.c11
      f := s.f, u := s.u, v := s.v, g := s.g
      fill :=
        { fwd := cast2 C rfl s.fill.down (C.id2 (C.comp1 s.g s.u))
          bwd := cast2 C rfl s.fill.down.symm (C.id2 (C.comp1 s.v s.f))
          bwd_fwd := by
            have h : ∀ {p q : C.Hom1 s.c00 s.c11} (eq : p = q),
                C.vcomp (cast2 C rfl eq.symm (C.id2 q)) (cast2 C rfl eq (C.id2 p)) = C.id2 p := by
              intro _ _ eq; cases eq; exact C.vcomp_id_left _
            exact h s.fill.down
          fwd_bwd := by
            have h : ∀ {p q : C.Hom1 s.c00 s.c11} (eq : p = q),
                C.vcomp (cast2 C rfl eq (C.id2 p)) (cast2 C rfl eq.symm (C.id2 q)) = C.id2 q := by
              intro _ _ eq; cases eq; exact C.vcomp_id_left _
            exact h s.fill.down } }
  left_inv s := by
    cases s with | mk c00 c01 c10 c11 f u v g fill =>
    cases fill with | mk fwd bwd hbf hfb =>
    dsimp only
    congr 1
    have hEq : C.comp1 g u = C.comp1 v f := hD.1 fwd
    have huniq : ∀ {p q : C.Hom1 c00 c11} (α : C.Hom2 p q) (h : p = q),
        cast2 C rfl h (C.id2 p) = α := by
      intro p q α h; cases h; exact (hD.2 α).symm
    have h1 : cast2 C rfl hEq (C.id2 (C.comp1 g u)) = fwd := huniq fwd hEq
    have h2 : cast2 C rfl hEq.symm (C.id2 (C.comp1 v f)) = bwd := huniq bwd hEq.symm
    cases h1; cases h2; rfl
  right_inv s := by cases s; rfl

/-! ### 6. Concrete Positive & Negative Witnesses -/

private theorem lax_not_locallyDiscrete : ¬ IsLocallyDiscrete (Square2Cat .laxGray) := by
  intro hD
  have h : (false : Bool) = true :=
    hD.1 (A := .v00) (B := .v11) (f := false) (g := true) ⟨Or.inl rfl⟩
  exact Bool.noConfusion h

private theorem funny_is_locallyDiscrete : IsLocallyDiscrete (Square2Cat .funny) := by
  refine ⟨?_, ?_⟩
  · intro a b f g α
    cases a <;> cases b <;> (try exact PEmpty.elim f)
    all_goals first | rfl | exact α.down
  · intro a b f α
    cases a <;> cases b <;> (try exact PEmpty.elim f)
    all_goals rfl

/-! ### 7. Main Proof -/

private theorem proofMain :
    (∀ (k : HomFlavor) (C : Strict2Cat),
      Nonempty (Strict2Functor (Square2Cat k) C ≃ SquareData k C)) ∧
    (∀ (k : HomFlavor) (C : Strict2Cat),
      Nonempty (SquareData k C ≃ SquareData (swapFlavor k) C)) ∧
    (∀ (k₁ k₂ : HomFlavor), Nonempty (BoundarySquareBiMap k₁ k₂) → k₁ = k₂) ∧
    (∀ (C : Strict2Cat), IsLocallyDiscrete C →
      Nonempty (SquareData .laxGray C ≃ SquareData .cartesian C) ∧
      Nonempty (SquareData .oplaxGray C ≃ SquareData .cartesian C) ∧
      Nonempty (SquareData .pseudoGray C ≃ SquareData .cartesian C)) ∧
    (¬ IsLocallyDiscrete (Square2Cat .laxGray) ∧
      ∃ (s : SquareData .laxGray (Square2Cat .laxGray)),
        IsEmpty (SquareFiller .oplaxGray (Square2Cat .laxGray)
          ((Square2Cat .laxGray).comp1 s.g s.u) ((Square2Cat .laxGray).comp1 s.v s.f))) ∧
    (IsLocallyDiscrete (Square2Cat .funny) ∧
      ∃ (s : SquareData .funny (Square2Cat .funny)),
        IsEmpty (SquareFiller .cartesian (Square2Cat .funny)
          ((Square2Cat .funny).comp1 s.g s.u) ((Square2Cat .funny).comp1 s.v s.f))) := by
  refine ⟨?_, ?_, five_flavors_distinct, ?_, ?_, ?_⟩
  · intro k C; exact ⟨repEquiv k C⟩
  · intro k C; exact ⟨swapSquareEquiv k C⟩
  · intro C hD; exact ⟨⟨collapseLax C hD⟩, ⟨collapseOplax C hD⟩, ⟨collapsePseudo C hD⟩⟩
  · refine ⟨lax_not_locallyDiscrete, ?_⟩
    refine ⟨{ c00 := .v00, c01 := .v01, c10 := .v10, c11 := .v11
              f := PUnit.unit, u := PUnit.unit, v := PUnit.unit, g := PUnit.unit
              fill := ⟨Or.inl rfl⟩ }, ?_⟩
    exact ⟨fun α => by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2⟩
  · refine ⟨funny_is_locallyDiscrete, ?_⟩
    refine ⟨{ c00 := .v00, c01 := .v01, c10 := .v10, c11 := .v11
              f := PUnit.unit, u := PUnit.unit, v := PUnit.unit, g := PUnit.unit
              fill := PUnit.unit }, ?_⟩
    exact ⟨fun h => Bool.noConfusion h.down⟩

end OMA.P_mo_402258

theorem OMA.solution : type_of% @OMA.S_mo_402258.main :=
  OMA.P_mo_402258.proofMain
