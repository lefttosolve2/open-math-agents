import OMAStatements.S_mo_203703
import Mathlib

namespace OMA.S_mo_203703.Proof

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

private inductive VObj : Type
  | zero | one | two
  deriving DecidableEq

private def VLe : VObj → VObj → Prop
  | .zero, .zero => True
  | .one, .one => True
  | _, .two => True
  | _, _ => False

private instance : Preorder VObj where
  le := VLe
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [VLe]

private abbrev EmptyCat : Cat.{0, 0} := Cat.of (Discrete PEmpty)
private abbrev UnitCat : Cat.{0, 0} := Cat.of (Discrete PUnit)
private abbrev VCat : Cat.{0, 0} := Cat.of VObj

private def emptyFun (B : Cat.{0, 0}) : EmptyCat ⟶ B :=
  ({ obj := fun x => PEmpty.elim x.as
     map := fun {x} _ => PEmpty.elim x.as } : Discrete PEmpty ⥤ B).toCatHom

private def toUnitFun (B : Cat.{0, 0}) : B ⟶ UnitCat :=
  ({ obj := fun _ => ⟨PUnit.unit⟩
     map := fun _ => 𝟙 _ } : B ⥤ Discrete PUnit).toCatHom

private def emptyNat {B : Cat.{0, 0}} (F G : EmptyCat ⟶ B) : F ⟶ G :=
  ({ app := fun x => PEmpty.elim x.as
     naturality := fun {x} _ _ => PEmpty.elim x.as } : F.toFunctor ⟶ G.toFunctor).toCatHom₂

private lemma catHom_from_empty_eq {B : Cat.{0, 0}} (F G : EmptyCat ⟶ B) : F = G := by
  apply Cat.Hom.ext
  exact CategoryTheory.Functor.ext (fun x => PEmpty.elim x.as) (fun {x} _ _ => PEmpty.elim x.as)

private lemma catHom_to_unit_eq {B : Cat.{0, 0}} (F G : B ⟶ UnitCat) : F = G := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => by
    rcases F.toFunctor.obj x with ⟨⟨⟩⟩
    rcases G.toFunctor.obj x with ⟨⟨⟩⟩
    rfl) (fun {x y} f => ?_)
  exact ULift.ext _ _ (Subsingleton.elim _ _)

private lemma catHom₂_from_empty_eq {B : Cat.{0, 0}} {F G : EmptyCat ⟶ B} (α β : F ⟶ G) :
    α = β := by
  apply Cat.Hom₂.ext
  ext x
  exact PEmpty.elim x.as

private lemma catHom₂_to_unit_eq {B : Cat.{0, 0}} {F G : B ⟶ UnitCat} (α β : F ⟶ G) :
    α = β := by
  apply Cat.Hom₂.ext
  ext x
  exact ULift.ext _ _ (Subsingleton.elim _ _)

private def emptyObj (B : Cat.{0, 0}) : LaxArrow Cat.{0, 0} :=
  ⟨EmptyCat, B, emptyFun B⟩

private def XObj : LaxArrow Cat.{0, 0} := emptyObj UnitCat
private def YObj : LaxArrow Cat.{0, 0} := emptyObj VCat
private def TObj : LaxArrow Cat.{0, 0} := ⟨UnitCat, UnitCat, 𝟙 UnitCat⟩

private def emptyToObj {B : Cat.{0, 0}} {Z : LaxArrow Cat.{0, 0}} (g : B ⟶ Z.cod) :
    emptyObj B ⟶ Z :=
  { f₀ := emptyFun Z.dom
    f₁ := g
    nat := emptyNat _ _ }

private def emptyMap {B₁ B₂ : Cat.{0, 0}} (u : B₁ ⟶ B₂) : emptyObj B₁ ⟶ emptyObj B₂ :=
  emptyToObj u

private def ιHom : XObj ⟶ TObj :=
  emptyToObj (𝟙 UnitCat)

private lemma emptyObj_hom_ext {B : Cat.{0, 0}} {Z : LaxArrow Cat.{0, 0}}
    {α β : emptyObj B ⟶ Z} (h : α.f₁ = β.f₁) : α = β := by
  rcases α with ⟨f₀, f₁, nat⟩
  rcases β with ⟨g₀, g₁, nat'⟩
  dsimp only at h
  have h0 : f₀ = g₀ := catHom_from_empty_eq f₀ g₀
  subst h0; subst h
  congr 1
  exact catHom₂_from_empty_eq _ _

private lemma toX_unique {W : LaxArrow Cat.{0, 0}} (α β : W ⟶ XObj) : α = β := by
  rcases α with ⟨f₀, f₁, nat⟩
  rcases β with ⟨g₀, g₁, nat'⟩
  have hempty : ∀ w : W.dom, False := fun w => PEmpty.elim (f₀.toFunctor.obj w).as
  have h0 : f₀ = g₀ := by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun w => (hempty w).elim) (fun {w} _ _ => (hempty w).elim)
  have h1 : f₁ = g₁ := catHom_to_unit_eq f₁ g₁
  subst h0; subst h1
  congr 1
  apply Cat.Hom₂.ext
  ext w
  exact (hempty w).elim

private lemma toT_unique {W : LaxArrow Cat.{0, 0}} (α β : W ⟶ TObj) : α = β := by
  rcases α with ⟨f₀, f₁, nat⟩
  rcases β with ⟨g₀, g₁, nat'⟩
  have h0 : f₀ = g₀ := catHom_to_unit_eq f₀ g₀
  have h1 : f₁ = g₁ := catHom_to_unit_eq f₁ g₁
  subst h0; subst h1
  congr 1
  exact catHom₂_to_unit_eq _ _

private def constFun {B : Cat.{0, 0}} (b : B) : UnitCat ⟶ B :=
  ({ obj := fun _ => b
     map := fun _ => 𝟙 b } : Discrete PUnit ⥤ B).toCatHom

private def mkTHom {E : LaxArrow Cat.{0, 0}} (p₀ : E.dom) (p₁ : E.cod)
    (α : E.arrow.toFunctor.obj p₀ ⟶ p₁) : TObj ⟶ E :=
  { f₀ := constFun p₀
    f₁ := constFun p₁
    nat := ({ app := fun _ => α
              naturality := fun {x y} f => by
                rcases x with ⟨⟨⟩⟩
                rcases y with ⟨⟨⟩⟩
                change E.arrow.toFunctor.map (𝟙 p₀) ≫ α = α ≫ 𝟙 p₁
                simp } :
      (constFun p₀ ≫ E.arrow).toFunctor ⟶ ((𝟙 UnitCat) ≫ constFun p₁).toFunctor).toCatHom₂ }

private lemma main_false :
    ∀ [CartesianMonoidalCategory (LaxArrow Cat.{0, 0})] [MonoidalClosed (LaxArrow Cat.{0, 0})],
      False := by
  intro _ _
  let E : LaxArrow Cat.{0, 0} := (ihom XObj).obj YObj
  let prodIso (B : Cat.{0, 0}) : XObj ⊗ emptyObj B ≅ emptyObj B :=
    { hom := snd XObj (emptyObj B)
      inv := lift (emptyToObj (toUnitFun B)) (𝟙 (emptyObj B))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact toX_unique _ _
        · simp
      inv_hom_id := by simp }
  let Φ (B : Cat.{0, 0}) (g : B ⟶ E.cod) : B ⟶ VCat :=
    ((prodIso B).inv ≫ MonoidalClosed.uncurry (emptyToObj g)).f₁
  let Ψ (B : Cat.{0, 0}) (h : B ⟶ VCat) : B ⟶ E.cod :=
    (MonoidalClosed.curry (snd XObj (emptyObj B) ≫ emptyToObj h)).f₁
  have hΦ_nat : ∀ {B₁ B₂ : Cat.{0, 0}} (u : B₁ ⟶ B₂) (g : B₂ ⟶ E.cod),
      Φ B₁ (u ≫ g) = u ≫ Φ B₂ g := by
    intro B₁ B₂ u g
    have hu : emptyToObj (u ≫ g) = emptyMap u ≫ emptyToObj g :=
      emptyObj_hom_ext rfl
    have hprod : (prodIso B₁).inv ≫ (XObj ◁ emptyMap u) = emptyMap u ≫ (prodIso B₂).inv := by
      apply CartesianMonoidalCategory.hom_ext
      · exact toX_unique _ _
      · simp [prodIso]
    have h1 : (prodIso B₁).inv ≫ MonoidalClosed.uncurry (emptyToObj (u ≫ g)) =
        emptyMap u ≫ ((prodIso B₂).inv ≫ MonoidalClosed.uncurry (emptyToObj g)) := by
      rw [hu, MonoidalClosed.uncurry_natural_left, ← Category.assoc, hprod, Category.assoc]
    exact congrArg LaxArrowHom.f₁ h1
  have hΦΨ : ∀ (B : Cat.{0, 0}) (h : B ⟶ VCat), Φ B (Ψ B h) = h := by
    intro B h
    have heq : emptyToObj (Z := E) (Ψ B h) =
        MonoidalClosed.curry (snd XObj (emptyObj B) ≫ emptyToObj (Z := YObj) h) :=
      emptyObj_hom_ext rfl
    have h1 : (prodIso B).inv ≫ MonoidalClosed.uncurry (emptyToObj (Z := E) (Ψ B h)) =
        emptyToObj (Z := YObj) h := by
      rw [heq, MonoidalClosed.uncurry_curry, ← Category.assoc]
      change (prodIso B).inv ≫ (prodIso B).hom ≫ emptyToObj (Z := YObj) h =
        emptyToObj (Z := YObj) h
      rw [← Category.assoc, (prodIso B).inv_hom_id, Category.id_comp]
    exact congrArg LaxArrowHom.f₁ h1
  let ψ : E.cod ⟶ VCat := Φ E.cod (𝟙 E.cod)
  let φ : VCat ⟶ E.cod := Ψ VCat (𝟙 VCat)
  have hφψ : φ ≫ ψ = 𝟙 VCat := by
    calc φ ≫ ψ = Φ VCat (φ ≫ 𝟙 E.cod) := (hΦ_nat φ (𝟙 E.cod)).symm
      _ = Φ VCat (Ψ VCat (𝟙 VCat)) := by rw [Category.comp_id]
      _ = 𝟙 VCat := hΦΨ VCat (𝟙 VCat)
  let ιProdIso : XObj ⊗ XObj ≅ XObj ⊗ TObj :=
    { hom := XObj ◁ ιHom
      inv := lift (fst XObj TObj) (fst XObj TObj)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact toX_unique _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact toT_unique _ _ }
  have h_surj : ∀ (q : XObj ⟶ E), ∃ (m : TObj ⟶ E), ιHom ≫ m = q := by
    intro q
    refine ⟨MonoidalClosed.curry (ιProdIso.inv ≫ MonoidalClosed.uncurry q), ?_⟩
    rw [← MonoidalClosed.curry_natural_left]
    change MonoidalClosed.curry (ιProdIso.hom ≫ ιProdIso.inv ≫ MonoidalClosed.uncurry q) = q
    rw [← Category.assoc, ιProdIso.hom_inv_id, Category.id_comp, MonoidalClosed.curry_uncurry]
  have h_inj : ∀ {m₁ m₂ : TObj ⟶ E}, ιHom ≫ m₁ = ιHom ≫ m₂ → m₁ = m₂ := by
    intro m₁ m₂ hm
    have h1 : ιProdIso.hom ≫ MonoidalClosed.uncurry m₁ =
        ιProdIso.hom ≫ MonoidalClosed.uncurry m₂ := by
      change (XObj ◁ ιHom) ≫ MonoidalClosed.uncurry m₁ =
        (XObj ◁ ιHom) ≫ MonoidalClosed.uncurry m₂
      rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, hm]
    have h2 : MonoidalClosed.uncurry m₁ = MonoidalClosed.uncurry m₂ := by
      have := congrArg (ιProdIso.inv ≫ ·) h1
      simpa [← Category.assoc, ιProdIso.inv_hom_id] using this
    simpa using congrArg MonoidalClosed.curry h2
  let v₀ : E.cod := φ.toFunctor.obj .zero
  let v₁ : E.cod := φ.toFunctor.obj .one
  let v₂ : E.cod := φ.toFunctor.obj .two
  have hψ_obj : ∀ x : VObj, ψ.toFunctor.obj (φ.toFunctor.obj x) = x := by
    intro x
    change (φ.toFunctor ⋙ ψ.toFunctor).obj x = (𝟭 VObj).obj x
    exact congrArg (fun F : VCat ⟶ VCat => F.toFunctor.obj x) hφψ
  obtain ⟨m₀, hm₀⟩ := h_surj (emptyToObj (constFun v₀))
  obtain ⟨m₁, hm₁⟩ := h_surj (emptyToObj (constFun v₁))
  let p₀ : E.dom := m₀.f₀.toFunctor.obj ⟨PUnit.unit⟩
  let p₁ : E.dom := m₁.f₀.toFunctor.obj ⟨PUnit.unit⟩
  have hm₀_f1 : m₀.f₁.toFunctor.obj ⟨PUnit.unit⟩ = v₀ :=
    congrArg (fun F : UnitCat ⟶ E.cod => F.toFunctor.obj ⟨PUnit.unit⟩)
      (congrArg LaxArrowHom.f₁ hm₀)
  have hm₁_f1 : m₁.f₁.toFunctor.obj ⟨PUnit.unit⟩ = v₁ :=
    congrArg (fun F : UnitCat ⟶ E.cod => F.toFunctor.obj ⟨PUnit.unit⟩)
      (congrArg LaxArrowHom.f₁ hm₁)
  let α₀ : E.arrow.toFunctor.obj p₀ ⟶ v₀ :=
    m₀.nat.toNatTrans.app ⟨PUnit.unit⟩ ≫ eqToHom hm₀_f1
  let α₁ : E.arrow.toFunctor.obj p₁ ⟶ v₁ :=
    m₁.nat.toNatTrans.app ⟨PUnit.unit⟩ ≫ eqToHom hm₁_f1
  have hp₀_eq : ψ.toFunctor.obj (E.arrow.toFunctor.obj p₀) = .zero := by
    have hhom : (ψ.toFunctor.obj (E.arrow.toFunctor.obj p₀) : VObj) ⟶ (VObj.zero : VObj) :=
      ψ.toFunctor.map α₀ ≫ eqToHom (hψ_obj .zero)
    have hle : VLe (ψ.toFunctor.obj (E.arrow.toFunctor.obj p₀)) .zero := leOfHom (X := VObj) hhom
    cases h : ψ.toFunctor.obj (E.arrow.toFunctor.obj p₀) <;> simp [h, VLe] at hle ⊢
  have hp₁_eq : ψ.toFunctor.obj (E.arrow.toFunctor.obj p₁) = .one := by
    have hhom : (ψ.toFunctor.obj (E.arrow.toFunctor.obj p₁) : VObj) ⟶ (VObj.one : VObj) :=
      ψ.toFunctor.map α₁ ≫ eqToHom (hψ_obj .one)
    have hle : VLe (ψ.toFunctor.obj (E.arrow.toFunctor.obj p₁)) .one := leOfHom (X := VObj) hhom
    cases h : ψ.toFunctor.obj (E.arrow.toFunctor.obj p₁) <;> simp [h, VLe] at hle ⊢
  have hp_ne : p₀ ≠ p₁ := by
    intro heq
    rw [heq] at hp₀_eq
    rw [hp₀_eq] at hp₁_eq
    exact VObj.noConfusion hp₁_eq
  let g₀ : v₀ ⟶ v₂ := φ.toFunctor.map (homOfLE (X := VObj) (by trivial : VObj.zero ≤ VObj.two))
  let g₁ : v₁ ⟶ v₂ := φ.toFunctor.map (homOfLE (X := VObj) (by trivial : VObj.one ≤ VObj.two))
  let t₀ : TObj ⟶ E := mkTHom p₀ v₂ (α₀ ≫ g₀)
  let t₁ : TObj ⟶ E := mkTHom p₁ v₂ (α₁ ≫ g₁)
  have ht_eq : ιHom ≫ t₀ = ιHom ≫ t₁ := by
    apply emptyObj_hom_ext
    rfl
  have ht_eq' : t₀ = t₁ := h_inj ht_eq
  have hp_eq : p₀ = p₁ := by
    have := congrArg (fun k : TObj ⟶ E => k.f₀.toFunctor.obj ⟨PUnit.unit⟩) ht_eq'
    simpa [t₀, t₁, mkTHom, constFun] using this
  exact hp_ne hp_eq

end OMA.S_mo_203703.Proof

theorem OMA.solution : type_of% @OMA.S_mo_203703.main := by
  intro h
  rcases h (CategoryTheory.Cat.{0, 0}) with ⟨instCart, ⟨instClosed⟩⟩
  exact @OMA.S_mo_203703.Proof.main_false instCart instClosed
