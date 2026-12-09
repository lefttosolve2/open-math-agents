import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Yoneda

/-!
# MathOverflow 379742: Moduli stacks of relative morphisms

Source: https://mathoverflow.net/questions/379742

Let `S` be a scheme, let `X` and `Y` be schemes of finite presentation over `S`,
and assume `X` is flat and proper over `S` while `Y` is separated over `S`.
For the category fibered in groupoids `Mor_S(X, Y)` over `(Sch/S)_fppf` whose
objects over `T -> S` are `T`-morphisms `X ×_S T -> Y ×_S T` (with only
isomorphisms as morphisms), the question asks whether its fppf stackification
is always an algebraic stack without assuming `X` and `Y` are projective or
quasi-projective over `S` (or `S` is a field).
-/

namespace OMA.S_mo_379742

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

def IsOfFinitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f

def fppfOverTopology (S : Scheme.{u}) : GrothendieckTopology (Over S) :=
  Scheme.fppfTopology.over S

structure FppfCovering {S : Scheme.{u}} (T : Over S) where
  Idx : Type u
  obj : Idx → Over S
  map : ∀ i : Idx, obj i ⟶ T
  flat : ∀ i : Idx, Flat (map i).left
  locallyOfFinitePresentation : ∀ i : Idx, LocallyOfFinitePresentation (map i).left
  jointlySurjective : ∀ x : T.left, ∃ (i : Idx) (y : (obj i).left), (map i).left y = x

structure MorCFG {S X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) where
  base : Over S
  hom : pullback fX base.hom ⟶ pullback fY base.hom
  over_base : hom ≫ pullback.snd fY base.hom = pullback.snd fX base.hom

structure MorCFGHom {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (a b : MorCFG fX fY) where
  baseHom : a.base ⟶ b.base
  mapX : pullback fX a.base.hom ⟶ pullback fX b.base.hom
  mapY : pullback fY a.base.hom ⟶ pullback fY b.base.hom
  isPullbackX :
    IsPullback mapX (pullback.snd fX a.base.hom) (pullback.snd fX b.base.hom) baseHom.left
  isPullbackY :
    IsPullback mapY (pullback.snd fY a.base.hom) (pullback.snd fY b.base.hom) baseHom.left
  comm : a.hom ≫ mapY = mapX ≫ b.hom

noncomputable def MorCFGHom.id {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    (a : MorCFG fX fY) : MorCFGHom a a where
  baseHom := 𝟙 a.base
  mapX := 𝟙 (pullback fX a.base.hom)
  mapY := 𝟙 (pullback fY a.base.hom)
  isPullbackX := IsPullback.of_id_fst
  isPullbackY := IsPullback.of_id_fst
  comm := (Category.comp_id a.hom).trans (Category.id_comp a.hom).symm

noncomputable def MorCFGHom.comp {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    {a b c : MorCFG fX fY} (φ : MorCFGHom a b) (ψ : MorCFGHom b c) : MorCFGHom a c where
  baseHom := φ.baseHom ≫ ψ.baseHom
  mapX := φ.mapX ≫ ψ.mapX
  mapY := φ.mapY ≫ ψ.mapY
  isPullbackX := φ.isPullbackX.paste_horiz ψ.isPullbackX
  isPullbackY := φ.isPullbackY.paste_horiz ψ.isPullbackY
  comm :=
    (Category.assoc a.hom φ.mapY ψ.mapY).symm.trans
      ((congrArg (· ≫ ψ.mapY) φ.comm).trans
        ((Category.assoc φ.mapX b.hom ψ.mapY).trans
          ((congrArg (φ.mapX ≫ ·) ψ.comm).trans
            (Category.assoc φ.mapX ψ.mapX c.hom).symm)))

noncomputable instance instCategoryMorCFG {S X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) :
    Category.{u} (MorCFG fX fY) where
  Hom := MorCFGHom
  id := MorCFGHom.id
  comp := MorCFGHom.comp
  id_comp φ :=
    (fun {a b : MorCFG fX fY} (u v : MorCFGHom a b)
        (eb : u.baseHom = v.baseHom) (em : u.mapX = v.mapX) (en : u.mapY = v.mapY) =>
      match u, v, eb, em, en with
      | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl => rfl)
      (MorCFGHom.comp (MorCFGHom.id _) φ) φ
      (Category.id_comp φ.baseHom) (Category.id_comp φ.mapX) (Category.id_comp φ.mapY)
  comp_id φ :=
    (fun {a b : MorCFG fX fY} (u v : MorCFGHom a b)
        (eb : u.baseHom = v.baseHom) (em : u.mapX = v.mapX) (en : u.mapY = v.mapY) =>
      match u, v, eb, em, en with
      | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl => rfl)
      (MorCFGHom.comp φ (MorCFGHom.id _)) φ
      (Category.comp_id φ.baseHom) (Category.comp_id φ.mapX) (Category.comp_id φ.mapY)
  assoc φ ψ χ :=
    (fun {a b : MorCFG fX fY} (u v : MorCFGHom a b)
        (eb : u.baseHom = v.baseHom) (em : u.mapX = v.mapX) (en : u.mapY = v.mapY) =>
      match u, v, eb, em, en with
      | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl, rfl, rfl => rfl)
      (MorCFGHom.comp (MorCFGHom.comp φ ψ) χ) (MorCFGHom.comp φ (MorCFGHom.comp ψ χ))
      (Category.assoc φ.baseHom ψ.baseHom χ.baseHom)
      (Category.assoc φ.mapX ψ.mapX χ.mapX)
      (Category.assoc φ.mapY ψ.mapY χ.mapY)

def morProj {S X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S) :
    MorCFG fX fY ⥤ Over S where
  obj a := a.base
  map φ := MorCFGHom.baseHom φ

structure IsFiberedInGroupoids {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    (p : M ⥤ Over S) : Prop where
  exists_pullback :
    ∀ (b : M) (T : Over S) (g : T ⟶ p.obj b),
      ∃ (a : M) (ha : p.obj a = T) (φ : a ⟶ b), p.map φ = eqToHom ha ≫ g
  isStronglyCartesian :
    ∀ {a b c : M} (φ : a ⟶ b) (ψ : c ⟶ b) (h : p.obj c ⟶ p.obj a),
      p.map ψ = h ≫ p.map φ → ∃! χ : c ⟶ a, p.map χ = h ∧ χ ≫ φ = ψ

noncomputable def pbObj {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (b : M) {T : Over S}
    (g : T ⟶ p.obj b) : M :=
  (hp.exists_pullback b T g).choose

noncomputable def pbHom {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (b : M) {T : Over S}
    (g : T ⟶ p.obj b) : pbObj hp b g ⟶ b :=
  (hp.exists_pullback b T g).choose_spec.choose_spec.choose

def pbBaseHom {S : Scheme.{u}} {T₁ T₂ A B : Over S}
    (h₁ : A = T₁) (h₂ : B = T₂) (k : T₁ ⟶ T₂) : A ⟶ B :=
  eqToHom h₁ ≫ k ≫ eqToHom h₂.symm

def pbPullUnique {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (b : M) {T₁ T₂ : Over S}
    (g₁ : T₁ ⟶ p.obj b) (g₂ : T₂ ⟶ p.obj b) (k : T₁ ⟶ T₂) (hk : g₁ = k ≫ g₂) :
    PLift (∃! χ : pbObj hp b g₁ ⟶ pbObj hp b g₂,
      p.map χ =
        pbBaseHom (hp.exists_pullback b T₁ g₁).choose_spec.choose
          (hp.exists_pullback b T₂ g₂).choose_spec.choose k ∧
      χ ≫ pbHom hp b g₂ = pbHom hp b g₁) :=
  PLift.up <|
  have haux :
      ∀ {_P₁ _P₂ Q₁ Q₂ : Over S} (e₁ : _P₁ = Q₁) (e₂ : _P₂ = Q₂)
        (q₁ : Q₁ ⟶ p.obj b) (q₂ : Q₂ ⟶ p.obj b) (l : Q₁ ⟶ Q₂),
        q₁ = l ≫ q₂ →
        ∀ (_m₁ : _P₁ ⟶ p.obj b) (m₂ : _P₂ ⟶ p.obj b),
          _m₁ = eqToHom e₁ ≫ q₁ → m₂ = eqToHom e₂ ≫ q₂ →
          _m₁ = pbBaseHom e₁ e₂ l ≫ m₂ :=
    fun {_ _ Q₁ Q₂} e₁ e₂ q₁ q₂ l hl _ m₂ em₁ em₂ =>
      match Q₁, e₁, Q₂, e₂ with
      | _, rfl, _, rfl =>
        em₁.trans ((Category.id_comp q₁).trans
          (hl.trans ((congrArg (l ≫ ·) (em₂.trans (Category.id_comp q₂)).symm).trans
            (congrArg (· ≫ m₂)
              ((Category.id_comp (l ≫ 𝟙 _)).trans (Category.comp_id l)).symm))))
  hp.isStronglyCartesian (pbHom hp b g₂) (pbHom hp b g₁) _
    (haux _ _ g₁ g₂ k hk _ _
      (hp.exists_pullback b T₁ g₁).choose_spec.choose_spec.choose_spec
      (hp.exists_pullback b T₂ g₂).choose_spec.choose_spec.choose_spec)

noncomputable def pbPull {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (b : M) {T₁ T₂ : Over S}
    (g₁ : T₁ ⟶ p.obj b) (g₂ : T₂ ⟶ p.obj b) (k : T₁ ⟶ T₂) (hk : g₁ = k ≫ g₂) :
    pbObj hp b g₁ ⟶ pbObj hp b g₂ :=
  (pbPullUnique hp b g₁ g₂ k hk).down.choose

def IsomAt {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (x y : M) {T : Over S}
    (g₁ : T ⟶ p.obj x) (g₂ : T ⟶ p.obj y) : Type u :=
  { ψ : pbObj hp x g₁ ⟶ y //
    p.map ψ = eqToHom (hp.exists_pullback x T g₁).choose_spec.choose ≫ g₂ }

noncomputable def isomAtPull {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (x y : M) {T₁ T₂ : Over S}
    {g₁ : T₁ ⟶ p.obj x} {g₂ : T₂ ⟶ p.obj x} {r₁ : T₁ ⟶ p.obj y} {r₂ : T₂ ⟶ p.obj y}
    (k : T₁ ⟶ T₂) (hg : g₁ = k ≫ g₂) (hr : r₁ = k ≫ r₂)
    (s : IsomAt hp x y g₂ r₂) : IsomAt hp x y g₁ r₁ :=
  let h₁ : p.obj (pbObj hp x g₁) = T₁ := (hp.exists_pullback x T₁ g₁).choose_spec.choose
  let h₂ : p.obj (pbObj hp x g₂) = T₂ := (hp.exists_pullback x T₂ g₂).choose_spec.choose
  let u := pbPull hp x g₁ g₂ k hg
  have hu : p.map u = pbBaseHom h₁ h₂ k := (pbPullUnique hp x g₁ g₂ k hg).down.choose_spec.1.1
  have haux :
      ∀ {_P₁ _P₂ Q₁ Q₂ : Over S} (e₁ : _P₁ = Q₁) (e₂ : _P₂ = Q₂)
        (l : Q₁ ⟶ Q₂) (v₁ : Q₁ ⟶ p.obj y) (v₂ : Q₂ ⟶ p.obj y),
        v₁ = l ≫ v₂ → pbBaseHom e₁ e₂ l ≫ eqToHom e₂ ≫ v₂ = eqToHom e₁ ≫ v₁ :=
    fun {_ _ Q₁ Q₂} e₁ e₂ l v₁ v₂ hv =>
      match Q₁, e₁, Q₂, e₂ with
      | _, rfl, _, rfl =>
        (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id l))
          (Category.id_comp v₂)).trans (hv.symm.trans (Category.id_comp v₁).symm)
  ⟨u ≫ s.1, (p.map_comp u s.1).trans ((congrArg₂ (· ≫ ·) hu s.2).trans (haux h₁ h₂ k r₁ r₂ hr))⟩

noncomputable def isomPresheaf {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (T : Over S) (x y : M)
    (hx : p.obj x = T) (hy : p.obj y = T) : (Over T)ᵒᵖ ⥤ Type u where
  obj f := IsomAt hp x y ((unop f).hom ≫ eqToHom hx.symm) ((unop f).hom ≫ eqToHom hy.symm)
  map k := TypeCat.ofHom fun s =>
    isomAtPull hp x y k.unop.left
      ((congrArg (· ≫ eqToHom hx.symm) (Over.w k.unop).symm).trans (Category.assoc _ _ _))
      ((congrArg (· ≫ eqToHom hy.symm) (Over.w k.unop).symm).trans (Category.assoc _ _ _)) s
  map_id f := TypeCat.homEquiv.injective (funext fun s => Subtype.ext
    (let g := (unop f).hom ≫ eqToHom hx.symm
     let h₁ := (hp.exists_pullback x (unop f).left g).choose_spec.choose
     have hbase : ∀ {_P Q : Over S} (e : _P = Q), pbBaseHom e e (𝟙 Q) = 𝟙 _P :=
       fun e => match e with | rfl => (Category.id_comp _).trans (Category.id_comp _)
     let hg : g = (𝟙 f).unop.left ≫ g :=
       (congrArg (· ≫ eqToHom hx.symm) (Over.w (𝟙 f).unop).symm).trans (Category.assoc _ _ _)
     have hid : pbPull hp x g g (𝟙 f).unop.left hg = 𝟙 _ :=
       ((pbPullUnique hp x g g (𝟙 f).unop.left hg).down.choose_spec.2 (𝟙 _)
         ⟨(p.map_id _).trans (hbase h₁).symm, Category.id_comp _⟩).symm
     (congrArg (· ≫ s.1) hid).trans (Category.id_comp s.1)))
  map_comp {f₁ f₂ f₃} k₁ k₂ := TypeCat.homEquiv.injective (funext fun s => Subtype.ext
    (let g₁ := (unop f₁).hom ≫ eqToHom hx.symm
     let g₂ := (unop f₂).hom ≫ eqToHom hx.symm
     let g₃ := (unop f₃).hom ≫ eqToHom hx.symm
     let h₁ := (hp.exists_pullback x (unop f₁).left g₁).choose_spec.choose
     let h₂ := (hp.exists_pullback x (unop f₂).left g₂).choose_spec.choose
     let h₃ := (hp.exists_pullback x (unop f₃).left g₃).choose_spec.choose
     have hbase :
         ∀ {_P₁ _P₂ _P₃ Q₁ Q₂ Q₃ : Over S} (e₁ : _P₁ = Q₁) (e₂ : _P₂ = Q₂) (e₃ : _P₃ = Q₃)
           (a : Q₃ ⟶ Q₂) (b : Q₂ ⟶ Q₁),
           pbBaseHom e₃ e₂ a ≫ pbBaseHom e₂ e₁ b = pbBaseHom e₃ e₁ (a ≫ b) :=
       fun {_ _ _ Q₁ Q₂ Q₃} e₁ e₂ e₃ a b =>
         match Q₁, e₁, Q₂, e₂, Q₃, e₃ with
         | _, rfl, _, rfl, _, rfl =>
           (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id a))
             ((Category.id_comp _).trans (Category.comp_id b))).trans
             ((Category.id_comp _).trans (Category.comp_id (a ≫ b))).symm
     let hg₁ : g₂ = k₁.unop.left ≫ g₁ :=
       (congrArg (· ≫ eqToHom hx.symm) (Over.w k₁.unop).symm).trans (Category.assoc _ _ _)
     let hg₂ : g₃ = k₂.unop.left ≫ g₂ :=
       (congrArg (· ≫ eqToHom hx.symm) (Over.w k₂.unop).symm).trans (Category.assoc _ _ _)
     let hg₁₂ : g₃ = (k₁ ≫ k₂).unop.left ≫ g₁ :=
       (congrArg (· ≫ eqToHom hx.symm) (Over.w (k₁ ≫ k₂).unop).symm).trans (Category.assoc _ _ _)
     let u₁ := pbPull hp x g₂ g₁ k₁.unop.left hg₁
     let u₂ := pbPull hp x g₃ g₂ k₂.unop.left hg₂
     let sp₁ := (pbPullUnique hp x g₂ g₁ k₁.unop.left hg₁).down.choose_spec.1
     let sp₂ := (pbPullUnique hp x g₃ g₂ k₂.unop.left hg₂).down.choose_spec.1
     have hu : pbPull hp x g₃ g₁ (k₁ ≫ k₂).unop.left hg₁₂ = u₂ ≫ u₁ :=
       ((pbPullUnique hp x g₃ g₁ (k₁ ≫ k₂).unop.left hg₁₂).down.choose_spec.2 (u₂ ≫ u₁)
         ⟨(p.map_comp u₂ u₁).trans
            ((congrArg₂ (· ≫ ·) sp₂.1 sp₁.1).trans
              (hbase h₁ h₂ h₃ k₂.unop.left k₁.unop.left)),
          (Category.assoc u₂ u₁ _).trans
            ((congrArg (u₂ ≫ ·) sp₁.2).trans sp₂.2)⟩).symm
     (congrArg (· ≫ s.1) hu).trans (Category.assoc u₂ u₁ s.1)))

structure DescentDatum {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) {T : Over S} (𝒰 : FppfCovering T) where
  obj : 𝒰.Idx → M
  proj : ∀ i : 𝒰.Idx, p.obj (obj i) = 𝒰.obj i
  glue :
    ∀ i j : 𝒰.Idx,
      IsomAt hp (obj i) (obj j)
        (pullback.fst (𝒰.map i) (𝒰.map j) ≫ eqToHom (proj i).symm)
        (pullback.snd (𝒰.map i) (𝒰.map j) ≫ eqToHom (proj j).symm)
  cocycle :
    ∀ (i j k : 𝒰.Idx) (W : Over S) (a : W ⟶ 𝒰.obj i) (b : W ⟶ 𝒰.obj j) (c : W ⟶ 𝒰.obj k)
      (hab : a ≫ 𝒰.map i = b ≫ 𝒰.map j) (hbc : b ≫ 𝒰.map j = c ≫ 𝒰.map k)
      (w : M) (hw : p.obj w = W)
      (ξi : w ⟶ obj i) (ξj : w ⟶ obj j) (ξk : w ⟶ obj k)
      (θij : w ⟶ pbObj hp (obj i) (pullback.fst (𝒰.map i) (𝒰.map j) ≫ eqToHom (proj i).symm))
      (θjk : w ⟶ pbObj hp (obj j) (pullback.fst (𝒰.map j) (𝒰.map k) ≫ eqToHom (proj j).symm))
      (θik : w ⟶ pbObj hp (obj i) (pullback.fst (𝒰.map i) (𝒰.map k) ≫ eqToHom (proj i).symm)),
      p.map ξi = eqToHom hw ≫ a ≫ eqToHom (proj i).symm →
      p.map ξj = eqToHom hw ≫ b ≫ eqToHom (proj j).symm →
      p.map ξk = eqToHom hw ≫ c ≫ eqToHom (proj k).symm →
      p.map θij =
        pbBaseHom hw (hp.exists_pullback _ _ _).choose_spec.choose (pullback.lift a b hab) →
      θij ≫ pbHom hp (obj i) _ = ξi →
      θij ≫ (glue i j).1 = ξj →
      p.map θjk =
        pbBaseHom hw (hp.exists_pullback _ _ _).choose_spec.choose (pullback.lift b c hbc) →
      θjk ≫ pbHom hp (obj j) _ = ξj →
      θjk ≫ (glue j k).1 = ξk →
      p.map θik =
        pbBaseHom hw (hp.exists_pullback _ _ _).choose_spec.choose
          (pullback.lift a c (hab.trans hbc)) →
      θik ≫ pbHom hp (obj i) _ = ξi →
      θik ≫ (glue i k).1 = ξk

def DescentDatum.Effective {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} {hp : IsFiberedInGroupoids p} {T : Over S} {𝒰 : FppfCovering T}
    (D : DescentDatum hp 𝒰) : Prop :=
  ∃ (x : M) (hx : p.obj x = T) (φ : ∀ i : 𝒰.Idx, D.obj i ⟶ x),
    (∀ i : 𝒰.Idx, p.map (φ i) = eqToHom (D.proj i) ≫ 𝒰.map i ≫ eqToHom hx.symm) ∧
    ∀ i j : 𝒰.Idx,
      (D.glue i j).1 ≫ φ j =
        pbHom hp (D.obj i) (pullback.fst (𝒰.map i) (𝒰.map j) ≫ eqToHom (D.proj i).symm) ≫ φ i

structure IsStackInGroupoids (S : Scheme.{u}) {M : Type (u + 1)} [Category.{u} M]
    (p : M ⥤ Over S) : Prop where
  fibered : IsFiberedInGroupoids p
  isom_isSheaf :
    ∀ (T : Over S) (x y : M) (hx : p.obj x = T) (hy : p.obj y = T),
      Presieve.IsSheaf ((fppfOverTopology S).over T) (isomPresheaf fibered T x y hx hy)
  descent_effective :
    ∀ (T : Over S) (𝒰 : FppfCovering T) (D : DescentDatum fibered 𝒰), D.Effective

def fiberProdPresheaf {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    (T₁ T₂ : Over S) (s₁ : F.obj (op T₁)) (s₂ : F.obj (op T₂)) : (Over S)ᵒᵖ ⥤ Type u where
  obj W := { fg : (unop W ⟶ T₁) × (unop W ⟶ T₂) // F.map fg.1.op s₁ = F.map fg.2.op s₂ }
  map k := TypeCat.ofHom fun x =>
    ⟨(k.unop ≫ x.1.1, k.unop ≫ x.1.2),
      (F.map_comp_apply x.1.1.op k s₁).trans
        ((congrArg (F.map k) x.2).trans (F.map_comp_apply x.1.2.op k s₂).symm)⟩
  map_id _ := TypeCat.homEquiv.injective (funext fun _ =>
    Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _)))
  map_comp _ _ := TypeCat.homEquiv.injective (funext fun _ =>
    Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _)))

def isEtaleSurjectiveSection {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
    (U : Over S) (s : F.obj (op U)) : Prop :=
  ∀ (T : Over S) (t : F.obj (op T)),
    ∃ (W : Over S) (e : yoneda.obj W ≅ fiberProdPresheaf F U T s t),
      Etale ((e.hom.app (op W) (𝟙 W)).1.2).left ∧
      Surjective ((e.hom.app (op W) (𝟙 W)).1.2).left

structure IsAlgebraicSpace (S : Scheme.{u}) (F : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  isSheaf : Presieve.IsSheaf (fppfOverTopology S) F
  diag_representable :
    ∀ (T₁ T₂ : Over S) (s₁ : F.obj (op T₁)) (s₂ : F.obj (op T₂)),
      (fiberProdPresheaf F T₁ T₂ s₁ s₂).IsRepresentable
  exists_etale_cover :
    ∃ (U : Over S) (s : F.obj (op U)), isEtaleSurjectiveSection F U s

noncomputable def twoFiberPresheaf {S : Scheme.{u}} {M : Type (u + 1)} [Category.{u} M]
    {p : M ⥤ Over S} (hp : IsFiberedInGroupoids p) (x y : M) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Σ (g₁ : unop T ⟶ p.obj x) (g₂ : unop T ⟶ p.obj y), IsomAt hp x y g₁ g₂
  map k := TypeCat.ofHom fun s =>
    ⟨k.unop ≫ s.1, k.unop ≫ s.2.1, isomAtPull hp x y k.unop rfl rfl s.2.2⟩
  map_id T := TypeCat.homEquiv.injective (funext fun s =>
    match s with
    | ⟨g₁, g₂, q⟩ =>
      have hbase : ∀ {_P Q : Over S} (e : _P = Q), pbBaseHom e e (𝟙 Q) = 𝟙 _P :=
        fun e => match e with | rfl => (Category.id_comp _).trans (Category.id_comp _)
      have haux :
          ∀ (a₁ a₂ : unop T ⟶ p.obj x) (_ : a₁ = a₂)
            (b₁ b₂ : unop T ⟶ p.obj y) (_ : b₁ = b₂)
            (q₁ : IsomAt hp x y a₁ b₁) (q₂ : IsomAt hp x y a₂ b₂),
            (∀ hg : a₁ = 𝟙 (unop T) ≫ a₂, q₁.1 = pbPull hp x a₁ a₂ (𝟙 (unop T)) hg ≫ q₂.1) →
            (⟨a₁, b₁, q₁⟩ :
              Σ (a : unop T ⟶ p.obj x) (b : unop T ⟶ p.obj y), IsomAt hp x y a b) =
              ⟨a₂, b₂, q₂⟩ :=
        fun a₁ a₂ ea b₁ b₂ eb _q₁ q₂ hq =>
          match a₂, ea, b₂, eb with
          | _, rfl, _, rfl =>
            let h₁ := (hp.exists_pullback x (unop T) a₁).choose_spec.choose
            let hg : a₁ = 𝟙 (unop T) ≫ a₁ := (Category.id_comp a₁).symm
            have hid : pbPull hp x a₁ a₁ (𝟙 (unop T)) hg = 𝟙 _ :=
              ((pbPullUnique hp x a₁ a₁ (𝟙 (unop T)) hg).down.choose_spec.2 (𝟙 _)
                ⟨(p.map_id _).trans (hbase h₁).symm, Category.id_comp _⟩).symm
            congrArg (fun r => (⟨a₁, b₁, r⟩ :
                Σ (a : unop T ⟶ p.obj x) (b : unop T ⟶ p.obj y), IsomAt hp x y a b))
              (Subtype.ext ((hq hg).trans ((congrArg (· ≫ q₂.1) hid).trans
                (Category.id_comp q₂.1))))
      haux (𝟙 (unop T) ≫ g₁) g₁ (Category.id_comp g₁) (𝟙 (unop T) ≫ g₂) g₂ (Category.id_comp g₂)
        (isomAtPull hp x y (𝟙 (unop T)) rfl rfl q) q (fun _ => rfl))
  map_comp {T₁ T₂ T₃} k₁ k₂ := TypeCat.homEquiv.injective (funext fun s =>
    match s with
    | ⟨g₁, g₂, q⟩ =>
      let u₁ := pbPull hp x (k₁.unop ≫ g₁) g₁ k₁.unop rfl
      let u₂ := pbPull hp x (k₂.unop ≫ k₁.unop ≫ g₁) (k₁.unop ≫ g₁) k₂.unop rfl
      let h₁ := (hp.exists_pullback x (unop T₁) g₁).choose_spec.choose
      let h₂ := (hp.exists_pullback x (unop T₂) (k₁.unop ≫ g₁)).choose_spec.choose
      let h₃ := (hp.exists_pullback x (unop T₃) (k₂.unop ≫ k₁.unop ≫ g₁)).choose_spec.choose
      have hbase :
          ∀ {_P₁ _P₂ _P₃ Q₁ Q₂ Q₃ : Over S} (e₁ : _P₁ = Q₁) (e₂ : _P₂ = Q₂) (e₃ : _P₃ = Q₃)
            (a : Q₃ ⟶ Q₂) (b : Q₂ ⟶ Q₁),
            pbBaseHom e₃ e₂ a ≫ pbBaseHom e₂ e₁ b = pbBaseHom e₃ e₁ (a ≫ b) :=
        fun {_ _ _ Q₁ Q₂ Q₃} e₁ e₂ e₃ a b =>
          match Q₁, e₁, Q₂, e₂, Q₃, e₃ with
          | _, rfl, _, rfl, _, rfl =>
            (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id a))
              ((Category.id_comp _).trans (Category.comp_id b))).trans
              ((Category.id_comp _).trans (Category.comp_id (a ≫ b))).symm
      let sp₁ := (pbPullUnique hp x (k₁.unop ≫ g₁) g₁ k₁.unop rfl).down.choose_spec.1
      let sp₂ :=
        (pbPullUnique hp x (k₂.unop ≫ k₁.unop ≫ g₁)
          (k₁.unop ≫ g₁) k₂.unop rfl).down.choose_spec.1
      have hu : ∀ hg : k₂.unop ≫ k₁.unop ≫ g₁ = (k₂.unop ≫ k₁.unop) ≫ g₁,
          pbPull hp x (k₂.unop ≫ k₁.unop ≫ g₁) g₁ (k₂.unop ≫ k₁.unop) hg = u₂ ≫ u₁ :=
        fun hg =>
          ((pbPullUnique hp x (k₂.unop ≫ k₁.unop ≫ g₁) g₁
              (k₂.unop ≫ k₁.unop) hg).down.choose_spec.2
            (u₂ ≫ u₁)
            ⟨(p.map_comp u₂ u₁).trans
               ((congrArg₂ (· ≫ ·) sp₂.1 sp₁.1).trans (hbase h₁ h₂ h₃ k₂.unop k₁.unop)),
             (Category.assoc u₂ u₁ _).trans
               ((congrArg (u₂ ≫ ·) sp₁.2).trans sp₂.2)⟩).symm
      have haux :
          ∀ (a₁ a₂ : unop T₃ ⟶ p.obj x) (_ : a₂ = a₁)
            (b₁ b₂ : unop T₃ ⟶ p.obj y) (_ : b₂ = b₁)
            (q₁ : IsomAt hp x y a₂ b₂) (q₂ : IsomAt hp x y a₁ b₁)
            (hg₂ : a₂ = (k₂.unop ≫ k₁.unop) ≫ g₁),
            q₁.1 = pbPull hp x a₂ g₁ (k₂.unop ≫ k₁.unop) hg₂ ≫ q.1 →
            (∀ hg : a₁ = (k₂.unop ≫ k₁.unop) ≫ g₁,
              pbPull hp x a₁ g₁ (k₂.unop ≫ k₁.unop) hg ≫ q.1 = q₂.1) →
            (⟨a₂, b₂, q₁⟩ :
              Σ (a : unop T₃ ⟶ p.obj x) (b : unop T₃ ⟶ p.obj y), IsomAt hp x y a b) =
              ⟨a₁, b₁, q₂⟩ :=
        fun a₁ a₂ ea b₁ b₂ eb _q₁ _q₂ hg₂ hq₁ hq₂ =>
          match a₁, ea, b₁, eb with
          | _, rfl, _, rfl =>
            let a₁ := a₂; let b₁ := b₂
            congrArg (fun r => (⟨a₁, b₁, r⟩ :
                Σ (a : unop T₃ ⟶ p.obj x) (b : unop T₃ ⟶ p.obj y), IsomAt hp x y a b))
              (Subtype.ext (hq₁.trans (hq₂ hg₂)))
      haux (k₂.unop ≫ k₁.unop ≫ g₁) ((k₂.unop ≫ k₁.unop) ≫ g₁)
        (Category.assoc k₂.unop k₁.unop g₁)
        (k₂.unop ≫ k₁.unop ≫ g₂) ((k₂.unop ≫ k₁.unop) ≫ g₂)
        (Category.assoc k₂.unop k₁.unop g₂)
        (isomAtPull hp x y (k₁ ≫ k₂).unop rfl rfl q)
        (isomAtPull hp x y k₂.unop rfl rfl (isomAtPull hp x y k₁.unop rfl rfl q))
        rfl rfl
        (fun hg => (congrArg (· ≫ q.1) (hu hg)).trans (Category.assoc u₂ u₁ q.1)))

structure IsAlgebraicStack (S : Scheme.{u}) {M : Type (u + 1)} [Category.{u} M]
    (p : M ⥤ Over S) : Prop where
  stack : IsStackInGroupoids S p
  diag_representable :
    ∀ x y : M, IsAlgebraicSpace S (twoFiberPresheaf stack.fibered x y)
  exists_smooth_atlas :
    ∃ u : M, ∀ y : M,
      ∃ (P : Over S) (s : (twoFiberPresheaf stack.fibered u y).obj (op P)),
        isEtaleSurjectiveSection (twoFiberPresheaf stack.fibered u y) P s ∧
        Smooth s.2.1.left ∧
        Surjective s.2.1.left

structure IsFppfStackification (S : Scheme.{u})
    {C M : Type (u + 1)} [Category.{u} C] [Category.{u} M]
    (pC : C ⥤ Over S) (pM : M ⥤ Over S) : Prop where
  stack : IsStackInGroupoids S pM
  exists_functor :
    ∃ (F : C ⥤ M) (α : F ⋙ pM ≅ pC),
      (∀ m : M, ∃ 𝒰 : FppfCovering (pM.obj m), ∀ i : 𝒰.Idx,
        ∃ (c : C) (hc : pC.obj c = 𝒰.obj i) (φ : F.obj c ⟶ m),
          pM.map φ = α.hom.app c ≫ eqToHom hc ≫ 𝒰.map i) ∧
      (∀ (c₁ c₂ : C) (g : pC.obj c₁ ⟶ pC.obj c₂) (ψ : F.obj c₁ ⟶ F.obj c₂),
        pM.map ψ ≫ α.hom.app c₂ = α.hom.app c₁ ≫ g →
        ∃ 𝒰 : FppfCovering (pC.obj c₁), ∀ i : 𝒰.Idx,
          ∃ (c : C) (hc : pC.obj c = 𝒰.obj i) (u : c ⟶ c₁) (w : c ⟶ c₂),
            pC.map u = eqToHom hc ≫ 𝒰.map i ∧
            pC.map w = eqToHom hc ≫ 𝒰.map i ≫ g ∧
            F.map u ≫ ψ = F.map w) ∧
      (∀ (c₁ c₂ : C) (φ₁ φ₂ : c₁ ⟶ c₂),
        pC.map φ₁ = pC.map φ₂ → F.map φ₁ = F.map φ₂ →
        ∃ 𝒰 : FppfCovering (pC.obj c₁), ∀ i : 𝒰.Idx,
          ∃ (c : C) (hc : pC.obj c = 𝒰.obj i) (u : c ⟶ c₁),
            pC.map u = eqToHom hc ≫ 𝒰.map i ∧ u ≫ φ₁ = u ≫ φ₂)

theorem main :
    ∀ (S X Y : Scheme.{u}) (fX : X ⟶ S) (fY : Y ⟶ S),
      IsOfFinitePresentation fX → Flat fX → IsProper fX →
      IsOfFinitePresentation fY → IsSeparated fY →
      ∃ (M : Type (u + 1)) (inst : Category.{u} M) (pM : M ⥤ Over S),
        IsFppfStackification S (morProj fX fY) pM ∧ IsAlgebraicStack S pM := by
  sorry

end OMA.S_mo_379742
