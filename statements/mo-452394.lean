import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Logic.Equiv.Fin.Basic

open CategoryTheory

namespace OMA.S_mo_452394

/-!
# Lax monoidal structure on the right Kan extension of a partially monoidal `Γ`-set

Let `Fin_*` be the skeleton of the category of finite pointed sets on objects `n_+ = {0, 1, ..., n}`
with basepoint `0` (equivalently Segal's `Γᵒᵖ`), let `Fin_*^{≤ 2}` be the full subcategory spanned
by `0_+`, `1_+`, `2_+` with inclusion `i : Fin_*^{≤ 2} ↪ Fin_*`, and let `Set_*` be the category of
pointed sets (`Pointed.{0}`). Both `Fin_*` and `Set_*` carry symmetric monoidal structures given by
the smash product (`m_+ ∧ n_+ = (m * n)_+` and `(A × B) / ((a, *) ~ (*, *) ~ (*, b))`, with unit
`1_+`). On `Fin_*^{≤ 2}` the smash product defines a partial symmetric monoidal structure on all
pairs `(p_+, q_+)` with `p * q ≤ 2` (so `0_+ ∧ n_+ = 0_+` and `1_+ ∧ n_+ = n_+` for `n ≤ 2`, while
`2_+ ∧ 2_+` is undefined).

MathOverflow question 452394 asks about lax monoidal structures on the right Kan extension
`i_* X : Fin_* ⥤ Set_*` of a `2`-coskeletally lax monoidal pointed functor
`X : Fin_*^{≤ 2} ⥤ Set_*`, and proposes in its edit that Day convolution and the adjunction
`i^* ⊣ i_*` endow the right Kan extension `i_* X` of every `2`-coskeletally lax monoidal pointed
functor `X` with a lax monoidal structure.
-/

/-- Objects of the skeletal category `Fin_*` of finite pointed sets `n_+ = {0, 1, ..., n}`,
indexed by `n : ℕ`. -/
abbrev FinPt : Type := ℕ

/-- The pointed set `n_+ = Option (Fin n)` with basepoint `none` (representing `0 ∈ n_+`). -/
abbrev finPtObj (n : FinPt) : Pointed.{0} := Pointed.mk (Option (Fin n)) none

instance instCategoryFinPt : Category FinPt where
  Hom m n := finPtObj m ⟶ finPtObj n
  id m := 𝟙 (finPtObj m)
  comp f g := f ≫ g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Smash-product pairing `Option (Fin m) → Option (Fin n) → Option (Fin (m * n))` in `Fin_*`. -/
def finSmashPair {m n : FinPt} : Option (Fin m) → Option (Fin n) → Option (Fin (m * n))
  | some a, some b => some (finProdFinEquiv (a, b))
  | _, _ => none

/-- Smash product of morphisms `f : m₁ ⟶ n₁` and `g : m₂ ⟶ n₂` in `Fin_*`. -/
def finTensorHom {m₁ n₁ m₂ n₂ : FinPt} (f : m₁ ⟶ n₁) (g : m₂ ⟶ n₂) :
    (m₁ * m₂ : FinPt) ⟶ (n₁ * n₂ : FinPt) where
  toFun
    | none => none
    | some k =>
        finSmashPair (f.toFun (some (finProdFinEquiv.symm k).1))
          (g.toFun (some (finProdFinEquiv.symm k).2))
  map_point := rfl

/-- Isomorphism `m_+ ≅ n_+` in `Fin_*` induced by a bijection `Fin m ≃ Fin n`. -/
def finIsoOfEquiv {m n : FinPt} (e : Fin m ≃ Fin n) : (m : FinPt) ≅ (n : FinPt) where
  hom := ⟨Option.map e, rfl⟩
  inv := ⟨Option.map e.symm, rfl⟩
  hom_inv_id := Pointed.Hom.ext <| funext fun
    | none => rfl
    | some a => congrArg some (e.symm_apply_apply a)
  inv_hom_id := Pointed.Hom.ext <| funext fun
    | none => rfl
    | some b => congrArg some (e.apply_symm_apply b)

/-- Associator bijection `Fin ((l * m) * n) ≃ Fin (l * (m * n))`. -/
def finAssocEquiv (l m n : ℕ) : Fin (l * m * n) ≃ Fin (l * (m * n)) :=
  finProdFinEquiv.symm.trans <|
    ((Equiv.prodCongrLeft fun _ => finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _)).trans <|
      (Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv

/-- Left unitor bijection `Fin (1 * n) ≃ Fin n`. -/
def finLeftEquiv (n : ℕ) : Fin (1 * n) ≃ Fin n :=
  finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin n) (Fin 1))

/-- Right unitor bijection `Fin (m * 1) ≃ Fin m`. -/
def finRightEquiv (m : ℕ) : Fin (m * 1) ≃ Fin m :=
  finProdFinEquiv.symm.trans (Equiv.prodUnique (Fin m) (Fin 1))

/-- Symmetry braiding bijection `Fin (m * n) ≃ Fin (n * m)`. -/
def finBraidEquiv (m n : ℕ) : Fin (m * n) ≃ Fin (n * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv)

instance instMonoidalStructFinPt : MonoidalCategoryStruct FinPt where
  tensorObj m n := m * n
  whiskerLeft m _ _ g := finTensorHom (𝟙 m) g
  whiskerRight f n := finTensorHom f (𝟙 n)
  tensorHom f g := finTensorHom f g
  tensorUnit := (1 : FinPt)
  associator l m n := finIsoOfEquiv (finAssocEquiv l m n)
  leftUnitor n := finIsoOfEquiv (finLeftEquiv n)
  rightUnitor m := finIsoOfEquiv (finRightEquiv m)

instance instMonoidalFinPt : MonoidalCategory FinPt :=
  MonoidalCategory.ofTensorHom (C := FinPt)
    (id_tensorHom_id := fun _ _ => Pointed.Hom.ext <| funext fun
      | none => rfl
      | some k => congrArg some (finProdFinEquiv.apply_symm_apply k))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Pointed.Hom.ext <| funext fun
      | none => rfl
      | some k =>
          have aux : ∀ (u : Option (Fin _)) (v : Option (Fin _)),
              (finTensorHom g₁ g₂).toFun (finSmashPair u v) =
                finSmashPair (g₁.toFun u) (g₂.toFun v) := fun u v =>
            match u, v with
            | none, w => (congrArg (fun x => finSmashPair x (g₂.toFun w))
                (show g₁.toFun none = none from g₁.map_point)).symm
            | some a, none =>
                (show none = finSmashPair (g₁.toFun (some a)) none from
                  match g₁.toFun (some a) with | none => rfl | some _ => rfl).trans
                  (congrArg (finSmashPair (g₁.toFun (some a)))
                    (show g₂.toFun none = none from g₂.map_point)).symm
            | some a, some b =>
                congrArg (fun p : Fin _ × Fin _ =>
                  finSmashPair (g₁.toFun (some p.1)) (g₂.toFun (some p.2)))
                  (finProdFinEquiv.symm_apply_apply (a, b))
          aux (f₁.toFun (some (finProdFinEquiv.symm k).1))
            (f₂.toFun (some (finProdFinEquiv.symm k).2)))
    (associator_naturality := fun {l₁ m₁ n₁ l₂ m₂ n₂} f₁ f₂ f₃ => Pointed.Hom.ext <| funext fun
      | none => rfl
      | some k =>
          let pq := finProdFinEquiv.symm k
          let p := finProdFinEquiv.symm pq.1
          have hlhs : Option.map (finAssocEquiv l₂ m₂ n₂)
              ((finTensorHom (finTensorHom f₁ f₂) f₃).toFun (some k)) =
              finSmashPair (f₁.toFun (some p.1))
                (finSmashPair (f₂.toFun (some p.2)) (f₃.toFun (some pq.2))) :=
            have aux : ∀ (u : Option (Fin l₂)) (v : Option (Fin m₂)) (w : Option (Fin n₂)),
                Option.map (finAssocEquiv l₂ m₂ n₂) (finSmashPair (finSmashPair u v) w) =
                  finSmashPair u (finSmashPair v w) := fun u v w =>
              match u, v, w with
              | none, _, _ => rfl
              | some _, none, _ => rfl
              | some _, some _, none => rfl
              | some a, some b, some c =>
                  (congrArg (fun x : Fin (l₂ * m₂) × Fin n₂ =>
                    some (finProdFinEquiv ((finProdFinEquiv.symm x.1).1,
                      finProdFinEquiv ((finProdFinEquiv.symm x.1).2, x.2))))
                    (finProdFinEquiv.symm_apply_apply (finProdFinEquiv (a, b), c))).trans
                  (congrArg (fun y : Fin l₂ × Fin m₂ =>
                    some (finProdFinEquiv (y.1, finProdFinEquiv (y.2, c))))
                    (finProdFinEquiv.symm_apply_apply (a, b)))
            aux (f₁.toFun (some p.1)) (f₂.toFun (some p.2)) (f₃.toFun (some pq.2))
          have hrhs : (finTensorHom f₁ (finTensorHom f₂ f₃)).toFun
              (some (finAssocEquiv l₁ m₁ n₁ k)) =
              finSmashPair (f₁.toFun (some p.1))
                (finSmashPair (f₂.toFun (some p.2)) (f₃.toFun (some pq.2))) :=
            (congrArg (fun u : Fin l₁ × Fin (m₁ * n₁) =>
              finSmashPair (f₁.toFun (some u.1)) ((finTensorHom f₂ f₃).toFun (some u.2)))
              (finProdFinEquiv.symm_apply_apply (p.1, finProdFinEquiv (p.2, pq.2)))).trans
            (congrArg (fun v : Fin m₁ × Fin n₁ =>
              finSmashPair (f₁.toFun (some p.1))
                (finSmashPair (f₂.toFun (some v.1)) (f₃.toFun (some v.2))))
              (finProdFinEquiv.symm_apply_apply (p.2, pq.2)))
          hlhs.trans hrhs.symm)
    (leftUnitor_naturality := fun {_ n} f => Pointed.Hom.ext <| funext fun
      | none => f.map_point.symm
      | some k =>
          have aux : ∀ (u : Option (Fin n)),
              Option.map (finLeftEquiv n)
                (finSmashPair (some (finProdFinEquiv.symm k).1) u) = u
            | none => rfl
            | some b => congrArg (fun x : Fin 1 × Fin n => some x.2)
                (finProdFinEquiv.symm_apply_apply ((finProdFinEquiv.symm k).1, b))
          aux (f.toFun (some (finProdFinEquiv.symm k).2)))
    (rightUnitor_naturality := fun {_ n} f => Pointed.Hom.ext <| funext fun
      | none => f.map_point.symm
      | some k =>
          have aux : ∀ (u : Option (Fin n)),
              Option.map (finRightEquiv n)
                (finSmashPair u (some (finProdFinEquiv.symm k).2)) = u
            | none => rfl
            | some a => congrArg (fun x : Fin n × Fin 1 => some x.1)
                (finProdFinEquiv.symm_apply_apply (a, (finProdFinEquiv.symm k).2))
          aux (f.toFun (some (finProdFinEquiv.symm k).1)))
    (pentagon := fun w x y z => Pointed.Hom.ext <| funext fun
      | none => rfl
      | some t =>
          let t₁ := finProdFinEquiv.symm t
          let t₂ := finProdFinEquiv.symm t₁.1
          let t₃ := finProdFinEquiv.symm t₂.1
          have hrhs : finAssocEquiv w x (y * z) (finAssocEquiv (w * x) y z t) =
              finProdFinEquiv (t₃.1, finProdFinEquiv (t₃.2, finProdFinEquiv (t₂.2, t₁.2))) :=
            congrArg (fun u : Fin (w * x) × Fin (y * z) =>
              finProdFinEquiv ((finProdFinEquiv.symm u.1).1,
                finProdFinEquiv ((finProdFinEquiv.symm u.1).2, u.2)))
              (finProdFinEquiv.symm_apply_apply (t₂.1, finProdFinEquiv (t₂.2, t₁.2)))
          have he₃ : finAssocEquiv w (x * y) z
              (finProdFinEquiv (finAssocEquiv w x y t₁.1, t₁.2)) =
              finProdFinEquiv (t₃.1, finProdFinEquiv (finProdFinEquiv (t₃.2, t₂.2), t₁.2)) :=
            (congrArg (fun u : Fin (w * (x * y)) × Fin z =>
              finProdFinEquiv ((finProdFinEquiv.symm u.1).1,
                finProdFinEquiv ((finProdFinEquiv.symm u.1).2, u.2)))
              (finProdFinEquiv.symm_apply_apply (finAssocEquiv w x y t₁.1, t₁.2))).trans
            (congrArg (fun v : Fin w × Fin (x * y) =>
              finProdFinEquiv (v.1, finProdFinEquiv (v.2, t₁.2)))
              (finProdFinEquiv.symm_apply_apply (t₃.1, finProdFinEquiv (t₃.2, t₂.2))))
          have he₄ : finAssocEquiv x y z
              (finProdFinEquiv (finProdFinEquiv (t₃.2, t₂.2), t₁.2)) =
              finProdFinEquiv (t₃.2, finProdFinEquiv (t₂.2, t₁.2)) :=
            (congrArg (fun v : Fin (x * y) × Fin z =>
              finProdFinEquiv ((finProdFinEquiv.symm v.1).1,
                finProdFinEquiv ((finProdFinEquiv.symm v.1).2, v.2)))
              (finProdFinEquiv.symm_apply_apply (finProdFinEquiv (t₃.2, t₂.2), t₁.2))).trans
            (congrArg (fun q : Fin x × Fin y =>
              finProdFinEquiv (q.1, finProdFinEquiv (q.2, t₁.2)))
              (finProdFinEquiv.symm_apply_apply (t₃.2, t₂.2)))
          have hlhs : (finTensorHom (𝟙 w) (finIsoOfEquiv (finAssocEquiv x y z)).hom).toFun
              (some (finAssocEquiv w (x * y) z
                (finProdFinEquiv (finAssocEquiv w x y t₁.1, t₁.2)))) =
              some (finProdFinEquiv (t₃.1,
                finProdFinEquiv (t₃.2, finProdFinEquiv (t₂.2, t₁.2)))) :=
            (congrArg (fun s =>
              (finTensorHom (𝟙 w) (finIsoOfEquiv (finAssocEquiv x y z)).hom).toFun (some s))
              he₃).trans <|
            (congrArg (fun u : Fin w × Fin (x * y * z) =>
              some (finProdFinEquiv (u.1, finAssocEquiv x y z u.2)))
              (finProdFinEquiv.symm_apply_apply
                (t₃.1, finProdFinEquiv (finProdFinEquiv (t₃.2, t₂.2), t₁.2)))).trans
            (congrArg (fun r => some (finProdFinEquiv (t₃.1, r))) he₄)
          hlhs.trans (congrArg some hrhs).symm)
    (triangle := fun m n => Pointed.Hom.ext <| funext fun
      | none => rfl
      | some t =>
          let t₁ := finProdFinEquiv.symm t
          let t₂ := finProdFinEquiv.symm t₁.1
          (congrArg (fun u : Fin m × Fin (1 * n) =>
            some (finProdFinEquiv (u.1, finLeftEquiv n u.2)))
            (finProdFinEquiv.symm_apply_apply (t₂.1, finProdFinEquiv (t₂.2, t₁.2)))).trans
          (congrArg (fun v : Fin 1 × Fin n => some (finProdFinEquiv (t₂.1, v.2)))
            (finProdFinEquiv.symm_apply_apply (t₂.2, t₁.2))))

/-- Basepoint-collapsing relation on `A.X × B.X` defining the smash product `A ∧ B` in `Set_*`. -/
inductive SmashRel (A B : Pointed.{0}) : A.X × B.X → A.X × B.X → Prop
  | left_pt (b : B.X) : SmashRel A B (A.point, b) (A.point, B.point)
  | right_pt (a : A.X) : SmashRel A B (a, B.point) (A.point, B.point)

/-- Smash product `A ∧ B` of pointed sets `A, B : Pointed.{0}`. -/
def smashObj (A B : Pointed.{0}) : Pointed.{0} where
  X := Quot (SmashRel A B)
  point := Quot.mk (SmashRel A B) (A.point, B.point)

/-- Smash product `f ∧ g : A₁ ∧ B₁ ⟶ A₂ ∧ B₂` of pointed maps. -/
def smashHom {A₁ A₂ B₁ B₂ : Pointed.{0}} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    smashObj A₁ B₁ ⟶ smashObj A₂ B₂ where
  toFun := Quot.lift (fun p => Quot.mk _ (f.toFun p.1, g.toFun p.2)) fun _ _ hr =>
    match hr with
    | SmashRel.left_pt b =>
        (congrArg (fun x => Quot.mk (SmashRel A₂ B₂) (x, g.toFun b)) f.map_point).trans <|
          (Quot.sound (SmashRel.left_pt (g.toFun b))).trans
            (congrArg (Quot.mk (SmashRel A₂ B₂)) (Prod.ext f.map_point.symm g.map_point.symm))
    | SmashRel.right_pt a =>
        (congrArg (fun y => Quot.mk (SmashRel A₂ B₂) (f.toFun a, y)) g.map_point).trans <|
          (Quot.sound (SmashRel.right_pt (f.toFun a))).trans
            (congrArg (Quot.mk (SmashRel A₂ B₂)) (Prod.ext f.map_point.symm g.map_point.symm))
  map_point := congrArg (Quot.mk (SmashRel A₂ B₂)) (Prod.ext f.map_point g.map_point)

/-- Monoidal unit `1_+ = Option (Fin 1)` of `(Set_*, ∧)`. -/
def smashUnit : Pointed.{0} := finPtObj 1

/-- Curried helper `(A ∧ B) → C → A ∧ (B ∧ C)` for the smash-product associator. -/
def smashAssocStep (A B C : Pointed.{0}) :
    (smashObj A B).X → C.X → (smashObj A (smashObj B C)).X :=
  Quot.lift
    (fun (ab : A.X × B.X) (c : C.X) =>
      Quot.mk (SmashRel A (smashObj B C)) (ab.1, Quot.mk (SmashRel B C) (ab.2, c)))
    fun _ _ hr => funext fun c =>
      match hr with
      | SmashRel.left_pt _ =>
          (Quot.sound (SmashRel.left_pt _)).trans (Quot.sound (SmashRel.left_pt _)).symm
      | SmashRel.right_pt a =>
          (congrArg (fun bc => Quot.mk (SmashRel A (smashObj B C)) (a, bc))
            (Quot.sound (SmashRel.left_pt c))).trans <|
          (Quot.sound (SmashRel.right_pt (B := smashObj B C) a)).trans
            (Quot.sound (SmashRel.left_pt (A := A) (B := smashObj B C) _)).symm

/-- Forward map `(A ∧ B) ∧ C ⟶ A ∧ (B ∧ C)` of the smash-product associator. -/
def smashAssocHom (A B C : Pointed.{0}) :
    smashObj (smashObj A B) C ⟶ smashObj A (smashObj B C) where
  toFun := Quot.lift (fun p => smashAssocStep A B C p.1 p.2) fun _ _ hr =>
    match hr with
    | SmashRel.left_pt _ =>
        (Quot.sound (SmashRel.left_pt _)).trans (Quot.sound (SmashRel.left_pt _)).symm
    | SmashRel.right_pt q =>
        @Quot.ind _ _ (fun q => smashAssocStep A B C q C.point =
            smashAssocStep A B C (smashObj A B).point C.point)
          (fun ab =>
            (congrArg (fun bc => Quot.mk (SmashRel A (smashObj B C)) (ab.1, bc))
              (Quot.sound (SmashRel.right_pt ab.2))).trans
              (Quot.sound (SmashRel.right_pt (B := smashObj B C) ab.1))) q
  map_point := rfl

/-- Curried helper `(B ∧ C) → A → (A ∧ B) ∧ C` for the inverse smash-product associator. -/
def smashAssocInvStep (A B C : Pointed.{0}) :
    (smashObj B C).X → A.X → (smashObj (smashObj A B) C).X :=
  Quot.lift
    (fun (bc : B.X × C.X) (a : A.X) =>
      Quot.mk (SmashRel (smashObj A B) C) (Quot.mk (SmashRel A B) (a, bc.1), bc.2))
    fun _ _ hr => funext fun a =>
      match hr with
      | SmashRel.left_pt c =>
          (congrArg (fun ab => Quot.mk (SmashRel (smashObj A B) C) (ab, c))
            (Quot.sound (SmashRel.right_pt a))).trans <|
          (Quot.sound (SmashRel.left_pt (A := smashObj A B) c)).trans
            (Quot.sound (SmashRel.right_pt (A := smashObj A B) (B := C) _)).symm
      | SmashRel.right_pt _ =>
          (Quot.sound (SmashRel.right_pt _)).trans (Quot.sound (SmashRel.right_pt _)).symm

/-- Inverse map `A ∧ (B ∧ C) ⟶ (A ∧ B) ∧ C` of the smash-product associator. -/
def smashAssocInv (A B C : Pointed.{0}) :
    smashObj A (smashObj B C) ⟶ smashObj (smashObj A B) C where
  toFun := Quot.lift (fun p => smashAssocInvStep A B C p.2 p.1) fun _ _ hr =>
    match hr with
    | SmashRel.left_pt q =>
        @Quot.ind _ _ (fun q => smashAssocInvStep A B C q A.point =
            smashAssocInvStep A B C (smashObj B C).point A.point)
          (fun bc =>
            (congrArg (fun ab => Quot.mk (SmashRel (smashObj A B) C) (ab, bc.2))
              (Quot.sound (SmashRel.left_pt bc.1))).trans
              (Quot.sound (SmashRel.left_pt (A := smashObj A B) bc.2))) q
    | SmashRel.right_pt _ =>
        (Quot.sound (SmashRel.right_pt _)).trans (Quot.sound (SmashRel.right_pt _)).symm
  map_point := rfl

/-- Associator isomorphism `(A ∧ B) ∧ C ≅ A ∧ (B ∧ C)` in `Set_*`. -/
def smashAssocIso (A B C : Pointed.{0}) :
    smashObj (smashObj A B) C ≅ smashObj A (smashObj B C) where
  hom := smashAssocHom A B C
  inv := smashAssocInv A B C
  hom_inv_id := Pointed.Hom.ext <| funext <| Quot.ind fun p =>
    @Quot.ind _ _ (fun q => (smashAssocInv A B C).toFun ((smashAssocHom A B C).toFun
      (Quot.mk _ (q, p.2))) = Quot.mk _ (q, p.2)) (fun _ => rfl) p.1
  inv_hom_id := Pointed.Hom.ext <| funext <| Quot.ind fun p =>
    @Quot.ind _ _ (fun q => (smashAssocHom A B C).toFun ((smashAssocInv A B C).toFun
      (Quot.mk _ (p.1, q))) = Quot.mk _ (p.1, q)) (fun _ => rfl) p.2

/-- Left unitor isomorphism `1_+ ∧ A ≅ A` in `Set_*`. -/
def smashLeftUnitor (A : Pointed.{0}) : smashObj smashUnit A ≅ A where
  hom :=
    { toFun := Quot.lift (fun p => match p.1 with | none => A.point | some _ => p.2) fun _ _ hr =>
        match hr with
        | SmashRel.left_pt _ => rfl
        | SmashRel.right_pt none => rfl
        | SmashRel.right_pt (some _) => rfl
      map_point := rfl }
  inv := ⟨fun a => Quot.mk _ (some (0 : Fin 1), a),
    Quot.sound (SmashRel.right_pt (A := smashUnit) (B := A) (some (0 : Fin 1)))⟩
  hom_inv_id := Pointed.Hom.ext <| funext <| Quot.ind fun
    | (none, a) =>
        (Quot.sound (SmashRel.right_pt (A := smashUnit) (B := A) (some (0 : Fin 1)))).trans
          (Quot.sound (SmashRel.left_pt (A := smashUnit) (B := A) a)).symm
    | (some i, a) => congrArg (fun j => Quot.mk _ (some j, a)) (Subsingleton.elim 0 i)
  inv_hom_id := rfl

/-- Right unitor isomorphism `A ∧ 1_+ ≅ A` in `Set_*`. -/
def smashRightUnitor (A : Pointed.{0}) : smashObj A smashUnit ≅ A where
  hom :=
    { toFun := Quot.lift (fun p => match p.2 with | none => A.point | some _ => p.1) fun _ _ hr =>
        match hr with
        | SmashRel.left_pt none => rfl
        | SmashRel.left_pt (some _) => rfl
        | SmashRel.right_pt _ => rfl
      map_point := rfl }
  inv := ⟨fun a => Quot.mk _ (a, some (0 : Fin 1)),
    Quot.sound (SmashRel.left_pt (A := A) (B := smashUnit) (some (0 : Fin 1)))⟩
  hom_inv_id := Pointed.Hom.ext <| funext <| Quot.ind fun
    | (a, none) =>
        (Quot.sound (SmashRel.left_pt (A := A) (B := smashUnit) (some (0 : Fin 1)))).trans
          (Quot.sound (SmashRel.right_pt (A := A) (B := smashUnit) a)).symm
    | (a, some i) => congrArg (fun j => Quot.mk _ (a, some j)) (Subsingleton.elim 0 i)
  inv_hom_id := rfl

/-- Symmetry braiding `A ∧ B ⟶ B ∧ A` in `Set_*`. -/
def smashBraidHom (A B : Pointed.{0}) : smashObj A B ⟶ smashObj B A where
  toFun := Quot.lift (fun p => Quot.mk _ (p.2, p.1)) fun _ _ hr =>
    match hr with
    | SmashRel.left_pt b => Quot.sound (SmashRel.right_pt b)
    | SmashRel.right_pt a => Quot.sound (SmashRel.left_pt a)
  map_point := rfl

instance instMonoidalStructPointed : MonoidalCategoryStruct Pointed.{0} where
  tensorObj := smashObj
  whiskerLeft A _ _ g := smashHom (𝟙 A) g
  whiskerRight f B := smashHom f (𝟙 B)
  tensorHom f g := smashHom f g
  tensorUnit := smashUnit
  associator := smashAssocIso
  leftUnitor := smashLeftUnitor
  rightUnitor := smashRightUnitor

instance instMonoidalPointed : MonoidalCategory Pointed.{0} :=
  MonoidalCategory.ofTensorHom (C := Pointed.{0})
    (id_tensorHom_id := fun _ _ => Pointed.Hom.ext <| funext <| Quot.ind fun _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ =>
      Pointed.Hom.ext <| funext <| Quot.ind fun _ => rfl)
    (associator_naturality := fun f₁ f₂ f₃ => Pointed.Hom.ext <| funext <| Quot.ind fun p =>
      @Quot.ind _ _
        (fun q => (smashHom (smashHom f₁ f₂) f₃ ≫ smashAssocHom _ _ _).toFun
            (Quot.mk _ (q, p.2)) =
          (smashAssocHom _ _ _ ≫ smashHom f₁ (smashHom f₂ f₃)).toFun (Quot.mk _ (q, p.2)))
        (fun _ => rfl) p.1)
    (leftUnitor_naturality := fun f => Pointed.Hom.ext <| funext <| Quot.ind fun
      | (none, _) => f.map_point.symm
      | (some _, _) => rfl)
    (rightUnitor_naturality := fun f => Pointed.Hom.ext <| funext <| Quot.ind fun
      | (_, none) => f.map_point.symm
      | (_, some _) => rfl)
    (pentagon := fun W X Y Z => Pointed.Hom.ext <| funext <| Quot.ind fun p =>
      @Quot.ind _ _
        (fun q =>
          (smashHom (smashAssocHom W X Y) (𝟙 Z) ≫ smashAssocHom W (smashObj X Y) Z ≫
              smashHom (𝟙 W) (smashAssocHom X Y Z)).toFun (Quot.mk _ (q, p.2)) =
            (smashAssocHom (smashObj W X) Y Z ≫ smashAssocHom W X (smashObj Y Z)).toFun
              (Quot.mk _ (q, p.2)))
        (fun q => @Quot.ind _ _
          (fun r =>
            (smashHom (smashAssocHom W X Y) (𝟙 Z) ≫ smashAssocHom W (smashObj X Y) Z ≫
                smashHom (𝟙 W) (smashAssocHom X Y Z)).toFun
              (Quot.mk _ (Quot.mk _ (r, q.2), p.2)) =
            (smashAssocHom (smashObj W X) Y Z ≫ smashAssocHom W X (smashObj Y Z)).toFun
              (Quot.mk _ (Quot.mk _ (r, q.2), p.2)))
          (fun _ => rfl) q.1) p.1)
    (triangle := fun A B => Pointed.Hom.ext <| funext <| Quot.ind fun p =>
      @Quot.ind _ _
        (fun q => (smashAssocHom A smashUnit B ≫ smashHom (𝟙 A) (smashLeftUnitor B).hom).toFun
            (Quot.mk _ (q, p.2)) =
          (smashHom (smashRightUnitor A).hom (𝟙 B)).toFun (Quot.mk _ (q, p.2)))
        (fun
          | (a, none) =>
              (Quot.sound (SmashRel.right_pt (A := A) (B := B) a)).trans
                (Quot.sound (SmashRel.left_pt (A := A) (B := B) p.2)).symm
          | (_, some _) => rfl) p.1)

/-- The full subcategory `Fin_*^{≤ 2}` of `Fin_*` spanned by `0_+`, `1_+`, and `2_+`. -/
abbrev FinPtLe2 : Type := ObjectProperty.FullSubcategory (fun n : FinPt => n ≤ 2)

/-- The full subcategory inclusion `i : Fin_*^{≤ 2} ⥤ Fin_*`. -/
def incl : FinPtLe2 ⥤ FinPt := ObjectProperty.ι (fun n : FinPt => n ≤ 2)

/-- A functor `Fin_* ⥤ Set_*` is pointed (`F ∈ ΓSet = [Fin_*, Set_*]_*`) if it preserves the
zero object `0_+`. -/
def IsPointedGammaSet (F : FinPt ⥤ Pointed.{0}) : Prop :=
  Limits.IsZero (F.obj (0 : FinPt))

/-- A functor `Fin_*^{≤ 2} ⥤ Set_*` is pointed (`X ∈ Γ₂Set = [Fin_*^{≤ 2}, Set_*]_*`) if it
preserves the zero object `0_+`. -/
def IsPointedGamma2Set (X : FinPtLe2 ⥤ Pointed.{0}) : Prop :=
  Limits.IsZero (X.obj ⟨0, Nat.zero_le 2⟩)

/-- A `2`-coskeletally lax symmetric monoidal structure on `X : Fin_*^{≤ 2} ⥤ Set_*` with respect
to the partial smash product on `Fin_*^{≤ 2}` (defined on all pairs `(p, q)` with `p * q ≤ 2`,
so `0_+ ∧ n_+ = 0_+` and `1_+ ∧ n_+ = n_+` for `n ≤ 2`, with `2_+ ∧ 2_+` undefined): a unit map
`ε : 1_+ ⟶ X(1_+)` and multiplication maps `μ_{p,q} : X(p_+) ∧ X(q_+) ⟶ X((p * q)_+)` for all
`p, q ≤ 2` with `p * q ≤ 2`, satisfying naturality, associativity (whenever all intermediate and
total products are defined), left and right unitality, and symmetry. -/
structure TwoCoskeletalLaxMonoidal (X : FinPtLe2 ⥤ Pointed.{0}) where
  ε : smashUnit ⟶ X.obj ⟨1, Nat.le_succ 1⟩
  μ : ∀ (p q : FinPtLe2) (h : p.obj * q.obj ≤ 2),
    smashObj (X.obj p) (X.obj q) ⟶ X.obj ⟨p.obj * q.obj, h⟩
  μ_natural : ∀ {p p' q q' : FinPtLe2} (f : p ⟶ p') (g : q ⟶ q')
    (h : p.obj * q.obj ≤ 2) (h' : p'.obj * q'.obj ≤ 2),
    smashHom (X.map f) (X.map g) ≫ μ p' q' h' =
      μ p q h ≫ X.map (ObjectProperty.homMk (finTensorHom f.hom g.hom))
  associativity : ∀ (p q r : FinPtLe2) (hpq : p.obj * q.obj ≤ 2) (hqr : q.obj * r.obj ≤ 2)
    (hl : p.obj * q.obj * r.obj ≤ 2) (hr : p.obj * (q.obj * r.obj) ≤ 2),
    smashHom (μ p q hpq) (𝟙 (X.obj r)) ≫ μ ⟨p.obj * q.obj, hpq⟩ r hl ≫
        X.map (ObjectProperty.homMk (finIsoOfEquiv (finAssocEquiv p.obj q.obj r.obj)).hom) =
      (smashAssocIso (X.obj p) (X.obj q) (X.obj r)).hom ≫
        smashHom (𝟙 (X.obj p)) (μ q r hqr) ≫ μ p ⟨q.obj * r.obj, hqr⟩ hr
  left_unitality : ∀ (q : FinPtLe2),
    (smashLeftUnitor (X.obj q)).hom =
      smashHom ε (𝟙 (X.obj q)) ≫
        μ ⟨1, Nat.le_succ 1⟩ q ((Nat.one_mul q.obj).symm ▸ q.property) ≫
        X.map (ObjectProperty.homMk (finIsoOfEquiv (finLeftEquiv q.obj)).hom)
  right_unitality : ∀ (p : FinPtLe2),
    (smashRightUnitor (X.obj p)).hom =
      smashHom (𝟙 (X.obj p)) ε ≫
        μ p ⟨1, Nat.le_succ 1⟩ ((Nat.mul_one p.obj).symm ▸ p.property) ≫
        X.map (ObjectProperty.homMk (finIsoOfEquiv (finRightEquiv p.obj)).hom)
  symmetry : ∀ (p q : FinPtLe2) (hpq : p.obj * q.obj ≤ 2) (hqp : q.obj * p.obj ≤ 2),
    smashBraidHom (X.obj p) (X.obj q) ≫ μ q p hqp =
      μ p q hpq ≫ X.map (ObjectProperty.homMk (finIsoOfEquiv (finBraidEquiv p.obj q.obj)).hom)

/-- Does the right Kan extension `i_* X : Fin_* ⥤ Set_*` of every `2`-coskeletally lax symmetric
monoidal pointed functor `X : Fin_*^{≤ 2} ⥤ Set_*` along `i : Fin_*^{≤ 2} ↪ Fin_*` admit a lax
monoidal structure with respect to the smash product on `Fin_*` and `Set_*`? -/
theorem main :
    ∀ (X : FinPtLe2 ⥤ Pointed.{0}),
      IsPointedGamma2Set X →
      Nonempty (TwoCoskeletalLaxMonoidal X) →
      ∃ (F : FinPt ⥤ Pointed.{0}) (α : incl ⋙ F ⟶ X),
        IsPointedGammaSet F ∧ F.IsRightKanExtension α ∧ Nonempty F.LaxMonoidal := by
  sorry

end OMA.S_mo_452394
