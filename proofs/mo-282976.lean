import OMAStatements.S_mo_282976
import Mathlib.Algebra.DirectSum.Module
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Disproof of MathOverflow 282976 (Question 1, case 2)

For every universe `u`, we construct the pointed complete and cocomplete Quillen model category
`QChain.{u}` of unbounded `ℤ`-graded cochain complexes of `ℚ`-vector spaces in `Type u` (with
weak equivalences the quasi-isomorphisms, fibrations the degreewise surjections, and cofibrations
the degreewise injections), equip `SimplicialObject QChain.{u}` with the projective Quillen model
structure (levelwise weak equivalences and levelwise fibrations, constructed directly with a
countable small-object factorization), and exhibit a weak equivalence `simF : simX ⟶ simY` between
fibrant simplicial objects whose induced morphism `piZeroMap simF` on `π₀(X) = coeq(d₁, d₀)` fails
to be a weak equivalence because `H⁻¹(π₀(simX))` is nontrivial whereas `π₀(simY)` is zero.
-/

namespace MO282976

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite OMA.S_mo_282976
open scoped Classical

universe u

/-! ### Section 1: Unbounded cochain complexes of `ℚ`-vector spaces in universe `u` -/

structure QChain : Type (u + 1) where
  V : ℤ → Type u
  grp : ∀ k : ℤ, AddCommGroup (V k)
  mod : ∀ k : ℤ, @Module ℚ (V k) _ (grp k).toAddCommMonoid
  d : ∀ k : ℤ, @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V k) (V (k + 1))
    (grp k).toAddCommMonoid (grp (k + 1)).toAddCommMonoid (mod k) (mod (k + 1))
  dd : ∀ (k : ℤ) (x : V k), d (k + 1) (d k x) = 0

local instance instQChainGrp (X : QChain.{u}) (k : ℤ) : AddCommGroup (X.V k) := X.grp k
local instance instQChainMod (X : QChain.{u}) (k : ℤ) : Module ℚ (X.V k) := X.mod k

def vCast (X : QChain.{u}) {m n : ℤ} (h : m = n) : X.V m →ₗ[ℚ] X.V n where
  toFun x := Equiv.cast (congrArg X.V h) x
  map_add' a b := by subst h; rfl
  map_smul' c a := by subst h; rfl

lemma vCast_vCast (X : QChain.{u}) {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : X.V a) :
    vCast X h2 (vCast X h1 x) = vCast X (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma vCast_rfl (X : QChain.{u}) {a : ℤ} (x : X.V a) : vCast X rfl x = x := rfl

lemma d_vCast (X : QChain.{u}) {m n : ℤ} (h : m = n) (x : X.V m) :
    X.d n (vCast X h x) = vCast X (congrArg (· + 1) h) (X.d m x) := by
  subst h; rfl

structure QChainHom (X Y : QChain.{u}) : Type u where
  f : ∀ k : ℤ, X.V k →ₗ[ℚ] Y.V k
  comm : ∀ (k : ℤ) (x : X.V k), f (k + 1) (X.d k x) = Y.d k (f k x)

lemma f_vCast {X Y : QChain.{u}} (φ : QChainHom X Y) {m n : ℤ} (h : m = n) (x : X.V m) :
    φ.f n (vCast X h x) = vCast Y h (φ.f m x) := by
  subst h; rfl

lemma QChainHom.ext {X Y : QChain.{u}} {φ ψ : QChainHom X Y}
    (h : ∀ (k : ℤ) (x : X.V k), φ.f k x = ψ.f k x) : φ = ψ := by
  cases φ; cases ψ; congr; funext k; exact LinearMap.ext (h k)

instance instCategoryQChain : Category.{u} QChain.{u} where
  Hom := QChainHom
  id _ := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp φ ψ :=
    { f := fun k => (ψ.f k).comp (φ.f k)
      comm := fun k x => by
        change ψ.f (k + 1) (φ.f (k + 1) _) = _
        rw [φ.comm k x, ψ.comm k (φ.f k x)]; rfl }
  id_comp _ := QChainHom.ext fun _ _ => rfl
  comp_id _ := QChainHom.ext fun _ _ => rfl
  assoc _ _ _ := QChainHom.ext fun _ _ => rfl

/-! ### Section 2: Zero object, limits, and colimits in `QChain.{u}` -/

def zeroChain : QChain.{u} where
  V _ := PUnit.{u + 1}
  grp _ := inferInstance
  mod _ := inferInstance
  d _ := 0
  dd _ _ := rfl

def zeroHom (X Y : QChain.{u}) : X ⟶ Y where
  f _ := 0
  comm _ _ := (map_zero _).symm

lemma isZero_zeroChain : IsZero zeroChain.{u} where
  unique_to X := ⟨⟨zeroHom zeroChain X⟩, fun φ => QChainHom.ext fun k x => by
    have hx : x = (0 : zeroChain.{u}.V k) := rfl
    rw [hx, map_zero]; rfl⟩
  unique_from X := ⟨⟨zeroHom X zeroChain⟩, fun _ => QChainHom.ext fun _ _ => rfl⟩

instance instHasZeroObjectQChain : HasZeroObject QChain.{u} :=
  ⟨⟨zeroChain.{u}, isZero_zeroChain.unique_to, isZero_zeroChain.unique_from⟩⟩

def prodChain {J : Type u} (F : J → QChain.{u}) : QChain.{u} where
  V k := ∀ j : J, (F j).V k
  grp _ := inferInstance
  mod _ := inferInstance
  d k :=
    { toFun := fun v j => (F j).d k (v j)
      map_add' := fun u v => funext fun j => map_add ((F j).d k) (u j) (v j)
      map_smul' := fun c v => funext fun j => map_smul ((F j).d k) c (v j) }
  dd k v := funext fun j => (F j).dd k (v j)

instance instHasProductsQChain : HasProducts.{u} QChain.{u} := fun J =>
  ⟨fun F => ⟨⟨{
    pt := prodChain (fun j => F.obj ⟨j⟩)
    π :=
      { app := fun ⟨j⟩ => ⟨fun _ => LinearMap.proj j, fun _ _ => rfl⟩
        naturality := fun ⟨j₁⟩ ⟨j₂⟩ h => by
          cases Discrete.eq_of_hom h
          have hh : h = 𝟙 (Discrete.mk j₁) := Subsingleton.elim _ _
          rw [hh, F.map_id]
          exact QChainHom.ext fun _ _ => rfl } }, {
    lift := fun s =>
      { f := fun k => LinearMap.pi fun j => (s.π.app ⟨j⟩).f k
        comm := fun k x => funext fun j => (s.π.app ⟨j⟩).comm k x }
    fac := fun _ ⟨_⟩ => QChainHom.ext fun _ _ => rfl
    uniq := fun _ _ hm => QChainHom.ext fun k x => funext fun j =>
      congrArg (fun φ => φ.f k x) (hm ⟨j⟩) }⟩⟩⟩

def eqChain {X Y : QChain.{u}} (φ ψ : X ⟶ Y) : QChain.{u} where
  V k := ↥(LinearMap.ker (φ.f k - ψ.f k))
  grp _ := inferInstance
  mod _ := inferInstance
  d k :=
    { toFun := fun x => ⟨X.d k x.1, by
        have hx : φ.f k x.1 - ψ.f k x.1 = 0 := x.2
        change φ.f (k + 1) (X.d k x.1) - ψ.f (k + 1) (X.d k x.1) = 0
        rw [φ.comm k x.1, ψ.comm k x.1, ← map_sub, hx, map_zero]⟩
      map_add' := fun u v => Subtype.ext (map_add (X.d k) u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul (X.d k) c v.1) }
  dd k x := Subtype.ext (X.dd k x.1)

instance instHasEqualizersQChain : HasEqualizers QChain.{u} :=
  @hasEqualizers_of_hasLimit_parallelPair QChain.{u} _ fun {_ _} φ ψ =>
    let ι : eqChain φ ψ ⟶ _ := ⟨fun k => (LinearMap.ker (φ.f k - ψ.f k)).subtype, fun _ _ => rfl⟩
    ⟨⟨Fork.ofι ι (QChainHom.ext fun _ x => sub_eq_zero.mp x.2),
      Fork.IsLimit.mk _
        (fun s =>
          { f := fun k => LinearMap.codRestrict _ (s.ι.f k) fun z =>
              sub_eq_zero.mpr (congrArg (fun h => h.f k z) s.condition)
            comm := fun k z => Subtype.ext (s.ι.comm k z) })
        (fun _ => QChainHom.ext fun _ _ => rfl)
        (fun _ _ hm => QChainHom.ext fun k z =>
          Subtype.ext (congrArg (fun h => h.f k z) hm))⟩⟩

instance instHasLimitsQChain : HasLimits QChain.{u} :=
  has_limits_of_hasEqualizers_and_products

lemma ds_eq {J : Type u} {M : J → Type u} [∀ j, AddCommGroup (M j)] [∀ j, Module ℚ (M j)]
    {N : Type u} [AddCommGroup N] [Module ℚ N] [DecidableEq J]
    (l₁ l₂ : DirectSum J M →ₗ[ℚ] N)
    (h : ∀ (j : J) (v : M j), l₁ (DirectSum.lof ℚ J M j v) = l₂ (DirectSum.lof ℚ J M j v))
    (x : DirectSum J M) : l₁ x = l₂ x :=
  DirectSum.induction_on x (by rw [map_zero, map_zero]) h fun _ _ ha hb => by
    rw [map_add, map_add, ha, hb]

lemma dsTo_lof {J : Type u} {M : J → Type u} [∀ j, AddCommGroup (M j)]
    [∀ j, Module ℚ (M j)] {N : Type u} [AddCommGroup N] [Module ℚ N] [DecidableEq J]
    (φ : ∀ j, M j →ₗ[ℚ] N) (j : J) (v : M j) :
    DirectSum.toModule ℚ J N φ (DirectSum.lof ℚ J M j v) = φ j v :=
  DirectSum.toModule_lof ℚ (M := M) (N := N) (φ := φ) j v

noncomputable def coprodDiff {J : Type u} (F : J → QChain.{u}) (k : ℤ) :
    (DirectSum J fun j => (F j).V k) →ₗ[ℚ] DirectSum J fun j => (F j).V (k + 1) :=
  DirectSum.toModule ℚ J (DirectSum J fun j => (F j).V (k + 1)) fun j =>
    (DirectSum.lof ℚ J (fun i => (F i).V (k + 1)) j).comp ((F j).d k)

lemma coprodDiff_lof {J : Type u} (F : J → QChain.{u}) (k : ℤ) (j : J) (v : (F j).V k) :
    coprodDiff F k (DirectSum.lof ℚ J (fun i => (F i).V k) j v) =
      DirectSum.lof ℚ J (fun i => (F i).V (k + 1)) j ((F j).d k v) :=
  dsTo_lof (fun l => (DirectSum.lof ℚ J (fun i => (F i).V (k + 1)) l).comp ((F l).d k)) j v

noncomputable def coprodChain {J : Type u} (F : J → QChain.{u}) : QChain.{u} where
  V k := DirectSum J fun j => (F j).V k
  grp _ := inferInstance
  mod _ := inferInstance
  d k := coprodDiff F k
  dd k x := ds_eq ((coprodDiff F (k + 1)).comp (coprodDiff F k)) 0 (fun j v => by
    rw [LinearMap.comp_apply, coprodDiff_lof, coprodDiff_lof, (F j).dd k v, map_zero]
    rfl) x

lemma coprodChain_d_lof {J : Type u} (F : J → QChain.{u}) (k : ℤ) (j : J) (v : (F j).V k) :
    (coprodChain F).d k (DirectSum.lof ℚ J (fun i => (F i).V k) j v) =
      DirectSum.lof ℚ J (fun i => (F i).V (k + 1)) j ((F j).d k v) :=
  coprodDiff_lof F k j v

noncomputable def coprodIn {J : Type u} (F : J → QChain.{u}) (j : J) : F j ⟶ coprodChain F where
  f k := DirectSum.lof ℚ J (fun i => (F i).V k) j
  comm k v := (coprodChain_d_lof F k j v).symm

noncomputable def coprodDescHom {J : Type u} {F : J → QChain.{u}} {W : QChain.{u}}
    (g : ∀ j, F j ⟶ W) : coprodChain F ⟶ W where
  f k := DirectSum.toModule ℚ J (W.V k) fun j => (g j).f k
  comm k x := ds_eq
    ((DirectSum.toModule ℚ J (W.V (k + 1)) fun j => (g j).f (k + 1)).comp ((coprodChain F).d k))
    ((W.d k).comp (DirectSum.toModule ℚ J (W.V k) fun j => (g j).f k))
    (fun j v => by
      change DirectSum.toModule ℚ J (W.V (k + 1)) (fun i => (g i).f (k + 1))
          ((coprodChain F).d k (DirectSum.lof ℚ J (fun i => (F i).V k) j v)) =
        W.d k (DirectSum.toModule ℚ J (W.V k) (fun i => (g i).f k)
          (DirectSum.lof ℚ J (fun i => (F i).V k) j v))
      rw [coprodChain_d_lof, dsTo_lof (fun i => (g i).f (k + 1)) j,
        dsTo_lof (fun i => (g i).f k) j]
      exact (g j).comm k v) x

lemma coprodDescHom_lof {J : Type u} {F : J → QChain.{u}} {W : QChain.{u}}
    (g : ∀ j, F j ⟶ W) (j : J) (k : ℤ) (v : (F j).V k) :
    (coprodDescHom g).f k (DirectSum.lof ℚ J (fun i => (F i).V k) j v) = (g j).f k v :=
  dsTo_lof (fun i => (g i).f k) j v

instance instHasCoproductsQChain : HasCoproducts.{u} QChain.{u} := fun J =>
  ⟨fun F => ⟨⟨{
    pt := coprodChain (fun j => F.obj ⟨j⟩)
    ι :=
      { app := fun ⟨j⟩ => coprodIn (fun i => F.obj ⟨i⟩) j
        naturality := fun ⟨j₁⟩ ⟨j₂⟩ h => by
          cases Discrete.eq_of_hom h
          have hh : h = 𝟙 (Discrete.mk j₁) := Subsingleton.elim _ _
          rw [hh, F.map_id]
          exact QChainHom.ext fun _ _ => rfl } }, {
    desc := fun s => coprodDescHom (F := fun i => F.obj ⟨i⟩) (fun j => s.ι.app ⟨j⟩)
    fac := fun s ⟨j⟩ => QChainHom.ext fun k v =>
      coprodDescHom_lof (F := fun i => F.obj ⟨i⟩) (fun i => s.ι.app ⟨i⟩) j k v
    uniq := fun s m hm => QChainHom.ext fun k x =>
      ds_eq (m.f k) ((coprodDescHom (F := fun i => F.obj ⟨i⟩) (fun i => s.ι.app ⟨i⟩)).f k)
        (fun j v => (congrArg (fun h => h.f k v) (hm ⟨j⟩)).trans
          (coprodDescHom_lof (F := fun i => F.obj ⟨i⟩) (fun i => s.ι.app ⟨i⟩) j k v).symm)
        x }⟩⟩⟩

def coeqSub {X Y : QChain.{u}} (φ ψ : X ⟶ Y) (k : ℤ) : Submodule ℚ (Y.V k) :=
  LinearMap.range (φ.f k - ψ.f k)

lemma coeqSub_le {X Y : QChain.{u}} (φ ψ : X ⟶ Y) (k : ℤ) :
    coeqSub φ ψ k ≤ (coeqSub φ ψ (k + 1)).comap (Y.d k) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨X.d k x, by simp [φ.comm k x, ψ.comm k x]⟩

def coeqChain {X Y : QChain.{u}} (φ ψ : X ⟶ Y) : QChain.{u} where
  V k := Y.V k ⧸ coeqSub φ ψ k
  grp _ := inferInstance
  mod _ := inferInstance
  d k := Submodule.mapQ _ _ (Y.d k) (coeqSub_le φ ψ k)
  dd k q := Submodule.Quotient.induction_on _ q fun y => by
    change Submodule.Quotient.mk (Y.d (k + 1) (Y.d k y)) = 0
    rw [Y.dd k y, Submodule.Quotient.mk_zero]

def coeqPi {X Y : QChain.{u}} (φ ψ : X ⟶ Y) : Y ⟶ coeqChain φ ψ where
  f k := (coeqSub φ ψ k).mkQ
  comm _ _ := rfl

lemma coeqPi_cond {X Y : QChain.{u}} (φ ψ : X ⟶ Y) : φ ≫ coeqPi φ ψ = ψ ≫ coeqPi φ ψ :=
  QChainHom.ext fun k x => (Submodule.Quotient.eq (coeqSub φ ψ k)).mpr ⟨x, rfl⟩

def coeqIsColimit {X Y : QChain.{u}} (φ ψ : X ⟶ Y) :
    IsColimit (Cofork.ofπ (coeqPi φ ψ) (coeqPi_cond φ ψ)) :=
  Cofork.IsColimit.mk _
    (fun s =>
      { f := fun k => (coeqSub φ ψ k).liftQ (s.π.f k) (by
          rintro _ ⟨x, rfl⟩
          change s.π.f k (φ.f k x - ψ.f k x) = 0
          rw [map_sub, sub_eq_zero]
          exact congrArg (fun h => h.f k x) s.condition)
        comm := fun k q => Submodule.Quotient.induction_on _ q fun y => s.π.comm k y })
    (fun _ => QChainHom.ext fun _ _ => rfl)
    (fun _ _ hm => QChainHom.ext fun k q => Submodule.Quotient.induction_on _ q fun y =>
      congrArg (fun h => h.f k y) hm)

instance instHasCoequalizersQChain : HasCoequalizers QChain.{u} :=
  @hasCoequalizers_of_hasColimit_parallelPair QChain.{u} _ fun {_ _} φ ψ =>
    ⟨⟨Cofork.ofπ (coeqPi φ ψ) (coeqPi_cond φ ψ), coeqIsColimit φ ψ⟩⟩

instance instHasColimitsQChain : HasColimits QChain.{u} :=
  has_colimits_of_hasCoequalizers_and_coproducts

def biprodChain (X Y : QChain.{u}) : QChain.{u} where
  V k := X.V k × Y.V k
  grp _ := inferInstance
  mod _ := inferInstance
  d k := (X.d k).prodMap (Y.d k)
  dd k p := Prod.ext (X.dd k p.1) (Y.dd k p.2)

def biprodInl (X Y : QChain.{u}) : X ⟶ biprodChain X Y where
  f k := LinearMap.inl ℚ (X.V k) (Y.V k)
  comm k _ := Prod.ext rfl (map_zero (Y.d k)).symm

def biprodInr (X Y : QChain.{u}) : Y ⟶ biprodChain X Y where
  f k := LinearMap.inr ℚ (X.V k) (Y.V k)
  comm k _ := Prod.ext (map_zero (X.d k)).symm rfl

def biprodFst (X Y : QChain.{u}) : biprodChain X Y ⟶ X where
  f k := LinearMap.fst ℚ (X.V k) (Y.V k)
  comm _ _ := rfl

def biprodDesc {X Y Z : QChain.{u}} (φ : X ⟶ Z) (ψ : Y ⟶ Z) : biprodChain X Y ⟶ Z where
  f k := (φ.f k).coprod (ψ.f k)
  comm k p := by
    change φ.f (k + 1) (X.d k p.1) + ψ.f (k + 1) (Y.d k p.2) = Z.d k (φ.f k p.1 + ψ.f k p.2)
    rw [φ.comm k p.1, ψ.comm k p.2, map_add]

def biprodLift {W X Y : QChain.{u}} (φ : W ⟶ X) (ψ : W ⟶ Y) : W ⟶ biprodChain X Y where
  f k := (φ.f k).prod (ψ.f k)
  comm k w := Prod.ext (φ.comm k w) (ψ.comm k w)

/-! ### Section 3: Quillen model structure on `QChain.{u}` -/

def isBound (X : QChain.{u}) (k : ℤ) (x : X.V k) : Prop :=
  ∃ x' : X.V (k - 1), vCast X (sub_add_cancel k 1) (X.d (k - 1) x') = x

lemma isBound_zero (X : QChain.{u}) (k : ℤ) : isBound X k 0 :=
  ⟨0, by rw [map_zero, map_zero]⟩

lemma isBound_add {X : QChain.{u}} {k : ℤ} {a b : X.V k}
    (ha : isBound X k a) (hb : isBound X k b) : isBound X k (a + b) := by
  obtain ⟨a', ha'⟩ := ha; obtain ⟨b', hb'⟩ := hb
  exact ⟨a' + b', by rw [map_add, map_add, ha', hb']⟩

lemma isBound_neg {X : QChain.{u}} {k : ℤ} {a : X.V k} (ha : isBound X k a) :
    isBound X k (-a) := by
  obtain ⟨a', ha'⟩ := ha
  exact ⟨-a', by rw [map_neg, map_neg, ha']⟩

lemma isBound_sub {X : QChain.{u}} {k : ℤ} {a b : X.V k}
    (ha : isBound X k a) (hb : isBound X k b) : isBound X k (a - b) := by
  rw [sub_eq_add_neg]; exact isBound_add ha (isBound_neg hb)

lemma isBound_map {X Y : QChain.{u}} (φ : X ⟶ Y) {k : ℤ} {x : X.V k}
    (hx : isBound X k x) : isBound Y k (φ.f k x) := by
  obtain ⟨x', rfl⟩ := hx
  exact ⟨φ.f (k - 1) x', by rw [← φ.comm (k - 1) x', ← f_vCast]⟩

lemma d_eq_zero_of_isBound {X : QChain.{u}} {k : ℤ} {x : X.V k} (hx : isBound X k x) :
    X.d k x = 0 := by
  obtain ⟨x', rfl⟩ := hx
  rw [d_vCast, X.dd (k - 1) x', map_zero]

lemma isBound_d (X : QChain.{u}) (k : ℤ) (x : X.V k) : isBound X (k + 1) (X.d k x) :=
  ⟨vCast X (add_sub_cancel_right k 1).symm x, by
    rw [d_vCast, vCast_vCast, vCast_rfl]⟩

def qWeq : MorphismProperty QChain.{u} := fun X Y φ =>
  ∀ k : ℤ,
    (∀ x : X.V k, X.d k x = 0 → isBound Y k (φ.f k x) → isBound X k x) ∧
    (∀ y : Y.V k, Y.d k y = 0 → ∃ x : X.V k, X.d k x = 0 ∧ isBound Y k (y - φ.f k x))

def qFib : MorphismProperty QChain.{u} := fun _ _ φ =>
  ∀ k : ℤ, Function.Surjective (φ.f k)

def qCof : MorphismProperty QChain.{u} := fun _ _ φ =>
  ∀ k : ℤ, Function.Injective (φ.f k)

def IsAcyclic (Z : QChain.{u}) : Prop :=
  ∀ (k : ℤ) (z : Z.V k), Z.d k z = 0 → isBound Z k z

lemma qWeq_id (X : QChain.{u}) : qWeq (𝟙 X) := fun k =>
  ⟨fun _ _ h => h, fun y hy =>
    ⟨y, hy, by change isBound X k (y - y); rw [sub_self]; exact isBound_zero X k⟩⟩

lemma qWeq_of_iso {X Y : QChain.{u}} (e : X ≅ Y) : qWeq e.hom := fun k =>
  ⟨fun x _ hb => by
    have hx : e.inv.f k (e.hom.f k x) = x := congrArg (fun h => h.f k x) e.hom_inv_id
    rw [← hx]; exact isBound_map e.inv hb,
   fun y hy => ⟨e.inv.f k y, by rw [← e.inv.comm k y, hy, map_zero], by
    have hy' : e.hom.f k (e.inv.f k y) = y := congrArg (fun h => h.f k y) e.inv_hom_id
    change isBound Y k (y - e.hom.f k (e.inv.f k y))
    rw [hy', sub_self]; exact isBound_zero Y k⟩⟩

lemma qWeq_twoOutOfThree : qWeq.{u}.HasTwoOutOfThreeProperty where
  comp_mem {X Y Z} f g hf hg k :=
    ⟨fun x hdx hb => (hf k).1 x hdx ((hg k).1 (f.f k x) (by rw [← f.comm, hdx, map_zero]) hb),
     fun z hdz => by
      obtain ⟨y, hdy, hzy⟩ := (hg k).2 z hdz
      obtain ⟨x, hdx, hyx⟩ := (hf k).2 y hdy
      refine ⟨x, hdx, ?_⟩
      have heq : z - g.f k (f.f k x) = (z - g.f k y) + g.f k (y - f.f k x) := by
        rw [map_sub]; abel
      change isBound Z k (z - g.f k (f.f k x))
      rw [heq]; exact isBound_add hzy (isBound_map g hyx)⟩
  of_postcomp {X Y Z} f g hg hfg k :=
    ⟨fun x hdx hb => (hfg k).1 x hdx (isBound_map g hb),
     fun y hdy => by
      have hdg : Z.d k (g.f k y) = 0 := by rw [← g.comm, hdy, map_zero]
      obtain ⟨x, hdx, hgx⟩ := (hfg k).2 (g.f k y) hdg
      have hdiff : Y.d k (y - f.f k x) = 0 := by
        rw [map_sub, hdy, ← f.comm, hdx, map_zero, sub_zero]
      refine ⟨x, hdx, (hg k).1 (y - f.f k x) hdiff ?_⟩
      rw [map_sub]; exact hgx⟩
  of_precomp {X Y Z} f g hf hfg k :=
    ⟨fun y hdy hgy => by
      obtain ⟨x, hdx, hyx⟩ := (hf k).2 y hdy
      have hgx : isBound Z k (g.f k (f.f k x)) := by
        have heq : g.f k (f.f k x) = g.f k y - g.f k (y - f.f k x) := by rw [map_sub]; abel
        rw [heq]; exact isBound_sub hgy (isBound_map g hyx)
      have hxb : isBound X k x := (hfg k).1 x hdx hgx
      have heq : y = (y - f.f k x) + f.f k x := by abel
      rw [heq]; exact isBound_add hyx (isBound_map f hxb),
     fun z hdz => by
      obtain ⟨x, hdx, hzx⟩ := (hfg k).2 z hdz
      exact ⟨f.f k x, by rw [← f.comm, hdx, map_zero], hzx⟩⟩

lemma qWeq_retract : qWeq.{u}.IsStableUnderRetracts where
  of_retract {A B X Y} {f g} h hg k := by
    let iL : A ⟶ X := h.i.left
    let iR : B ⟶ Y := h.i.right
    let rL : X ⟶ A := h.r.left
    let rR : Y ⟶ B := h.r.right
    have hretL : iL ≫ rL = 𝟙 A := congrArg CommaMorphism.left h.retract
    have hretR : iR ≫ rR = 𝟙 B := congrArg CommaMorphism.right h.retract
    have hiw0 : iL ≫ g = f ≫ iR := h.i.w
    have hrw0 : rL ≫ f = g ≫ rR := h.r.w
    have hL : ∀ a, rL.f k (iL.f k a) = a := fun a => congrArg (fun m : A ⟶ A => m.f k a) hretL
    have hR : ∀ b, rR.f k (iR.f k b) = b := fun b => congrArg (fun m : B ⟶ B => m.f k b) hretR
    have hiw : ∀ a, g.f k (iL.f k a) = iR.f k (f.f k a) :=
      fun a => congrArg (fun m : A ⟶ Y => m.f k a) hiw0
    have hrw : ∀ x, f.f k (rL.f k x) = rR.f k (g.f k x) :=
      fun x => congrArg (fun m : X ⟶ B => m.f k x) hrw0
    refine ⟨fun a hda hb => ?_, fun b hdb => ?_⟩
    · have h1 : isBound X k (iL.f k a) :=
        (hg k).1 (iL.f k a) (by rw [← iL.comm, hda, map_zero])
          (by rw [hiw]; exact isBound_map iR hb)
      rw [← hL a]; exact isBound_map rL h1
    · obtain ⟨x, hdx, hyx⟩ := (hg k).2 (iR.f k b) (by rw [← iR.comm, hdb, map_zero])
      refine ⟨rL.f k x, by rw [← rL.comm, hdx, map_zero], ?_⟩
      have hb' := isBound_map rR hyx
      rw [map_sub, hR b, ← hrw x] at hb'
      exact hb'

lemma qFib_retract : qFib.{u}.IsStableUnderRetracts where
  of_retract {A B X Y} {f g} h hg k b := by
    obtain ⟨x, hx⟩ := hg k (h.i.right.f k b)
    refine ⟨h.r.left.f k x, ?_⟩
    have hrw0 : (h.r.left : X ⟶ A) ≫ f = g ≫ (h.r.right : Y ⟶ B) := h.r.w
    have hretR : (h.i.right : B ⟶ Y) ≫ h.r.right = 𝟙 B :=
      congrArg CommaMorphism.right h.retract
    have hrw : f.f k (h.r.left.f k x) = h.r.right.f k (g.f k x) :=
      congrArg (fun m : X ⟶ B => m.f k x) hrw0
    have hR : h.r.right.f k (h.i.right.f k b) = b :=
      congrArg (fun m : B ⟶ B => m.f k b) hretR
    rw [hrw, hx, hR]

lemma qCof_retract : qCof.{u}.IsStableUnderRetracts where
  of_retract {A B X Y} {f g} h hg k a₁ a₂ ha := by
    have hretL : (h.i.left : A ⟶ X) ≫ h.r.left = 𝟙 A :=
      congrArg CommaMorphism.left h.retract
    have hiw0 : (h.i.left : A ⟶ X) ≫ g = f ≫ (h.i.right : B ⟶ Y) := h.i.w
    have hL : ∀ a, h.r.left.f k (h.i.left.f k a) = a :=
      fun a => congrArg (fun m : A ⟶ A => m.f k a) hretL
    have hiw : ∀ a, g.f k (h.i.left.f k a) = h.i.right.f k (f.f k a) :=
      fun a => congrArg (fun m : A ⟶ Y => m.f k a) hiw0
    have heq : h.i.left.f k a₁ = h.i.left.f k a₂ :=
      hg k (by rw [hiw a₁, hiw a₂, ha])
    rw [← hL a₁, ← hL a₂, heq]

lemma vCast_biprod (X Z : QChain.{u}) {m n : ℤ} (hmn : m = n) (p : X.V m × Z.V m) :
    vCast (biprodChain X Z) hmn p = (vCast X hmn p.1, vCast Z hmn p.2) := by
  cases hmn; rfl

lemma qWeq_inl_of_acyclic (X Z : QChain.{u}) (hZ : IsAcyclic Z) : qWeq (biprodInl X Z) := by
  intro k
  refine ⟨fun x _ ⟨⟨x', z'⟩, h⟩ => ⟨x', ?_⟩, fun ⟨x, z⟩ hxz => ?_⟩
  · change vCast (biprodChain X Z) (sub_add_cancel k 1) (X.d (k - 1) x', Z.d (k - 1) z') =
      (x, 0) at h
    rw [vCast_biprod] at h
    exact congrArg Prod.fst h
  have hdx : X.d k x = 0 := congrArg Prod.fst hxz
  have hdz : Z.d k z = 0 := congrArg Prod.snd hxz
  obtain ⟨z', hz'⟩ := hZ k z hdz
  refine ⟨x, hdx, ⟨((0 : X.V (k - 1)), z'), ?_⟩⟩
  have hcast := @vCast_biprod X Z
  change vCast (biprodChain X Z) (sub_add_cancel k 1) (X.d (k - 1) 0, Z.d (k - 1) z') =
    (x - x, z - 0)
  rw [hcast, map_zero, map_zero, sub_self, sub_zero, hz']

lemma qWeq_fst_of_acyclic (Y Z : QChain.{u}) (hZ : IsAcyclic Z) : qWeq (biprodFst Y Z) := by
  intro k
  refine ⟨fun ⟨y, z⟩ hyz ⟨y', hy'⟩ => ?_, fun y hdy => ?_⟩
  · obtain ⟨z', hz'⟩ := hZ k z (congrArg Prod.snd hyz)
    refine ⟨(y', z'), ?_⟩
    change vCast (biprodChain Y Z) _ (Y.d (k - 1) y', Z.d (k - 1) z') = (y, z)
    rw [vCast_biprod, hz']
    exact Prod.ext hy' rfl
  · refine ⟨(y, 0), Prod.ext hdy (map_zero (Z.d k)), ?_⟩
    change isBound Y k (y - y)
    rw [sub_self]; exact isBound_zero Y k

lemma vCast_coprod_lof {J : Type u} (F : J → QChain.{u}) {m n : ℤ} (hmn : m = n)
    (j : J) (y : (F j).V m) :
    vCast (coprodChain F) hmn (DirectSum.lof ℚ J (fun i => (F i).V m) j y) =
      DirectSum.lof ℚ J (fun i => (F i).V n) j (vCast (F j) hmn y) := by
  cases hmn; rfl

lemma isAcyclic_coprod {J : Type u} {F : J → QChain.{u}} (hF : ∀ j, IsAcyclic (F j)) :
    IsAcyclic (coprodChain F) := by
  intro k x hdx
  let compAt (r : ℤ) (j : J) : (DirectSum J fun i => (F i).V r) →ₗ[ℚ] (F j).V r :=
    DirectSum.component ℚ J (fun i => (F i).V r) j
  have hcomp_d : ∀ (j : J) (u : (coprodChain F).V k),
      compAt (k + 1) j ((coprodChain F).d k u) = (F j).d k (compAt k j u) := fun j u =>
    ds_eq ((compAt (k + 1) j).comp ((coprodChain F).d k)) (((F j).d k).comp (compAt k j))
      (fun i v => by
        change compAt (k + 1) j
            ((coprodChain F).d k (DirectSum.lof ℚ J (fun l => (F l).V k) i v)) =
          (F j).d k (compAt k j (DirectSum.lof ℚ J (fun l => (F l).V k) i v))
        rw [coprodChain_d_lof]
        by_cases hij : i = j
        · subst hij
          simp only [compAt, DirectSum.component.lof_self]
        · have h1 : compAt (k + 1) j (DirectSum.lof ℚ J (fun l => (F l).V (k + 1)) i
              ((F i).d k v)) = 0 := DirectSum.of_eq_of_ne i j _ (fun h => hij h.symm)
          have h2 : compAt k j (DirectSum.lof ℚ J (fun l => (F l).V k) i v) = 0 :=
            DirectSum.of_eq_of_ne i j _ (fun h => hij h.symm)
          rw [h1, h2, map_zero]) u
  have hpre : ∀ j : J, ∃ w : (F j).V (k - 1),
      vCast (F j) (sub_add_cancel k 1) ((F j).d (k - 1) w) = compAt k j x := fun j =>
    hF j k (compAt k j x) (by rw [← hcomp_d, hdx]; exact map_zero (compAt (k + 1) j))
  choose pre hpre using hpre
  let x0 : DirectSum J (fun i => (F i).V k) := x
  refine ⟨Finset.sum (DFinsupp.support x0)
      (fun j => DirectSum.lof ℚ J (fun i => (F i).V (k - 1)) j (pre j)), ?_⟩
  let gL : (DirectSum J fun i => (F i).V (k - 1)) →ₗ[ℚ] (coprodChain F).V k :=
    (vCast (coprodChain F) (sub_add_cancel k 1)).comp (coprodDiff F (k - 1))
  change gL (Finset.sum (DFinsupp.support x0)
    fun j => DirectSum.lof ℚ J (fun i => (F i).V (k - 1)) j (pre j)) = x0
  rw [map_sum gL]
  have hterm : ∀ j ∈ DFinsupp.support x0,
      gL (DirectSum.lof ℚ J (fun i => (F i).V (k - 1)) j (pre j)) =
        DirectSum.lof ℚ J (fun i => (F i).V k) j (x0 j) := fun j _ => by
    change vCast (coprodChain F) (sub_add_cancel k 1)
      ((coprodChain F).d (k - 1) (DirectSum.lof ℚ J (fun i => (F i).V (k - 1)) j (pre j))) = _
    rw [coprodChain_d_lof, vCast_coprod_lof, hpre j]; rfl
  change Finset.sum (DFinsupp.support x0)
    (fun j => gL (DirectSum.lof ℚ J (fun i => (F i).V (k - 1)) j (pre j))) = x0
  rw [Finset.sum_congr rfl hterm]
  refine DFinsupp.ext fun i => ?_
  change (Finset.sum (DFinsupp.support x0)
    (fun j => DirectSum.lof ℚ J (fun l => (F l).V k) j (x0 j)) :
      DirectSum J fun l => (F l).V k) i = x0 i
  rw [DFinsupp.finsetSum_apply]
  by_cases hi : i ∈ DFinsupp.support x0
  · refine (Finset.sum_eq_single i
      (fun j _ hji => DirectSum.of_eq_of_ne (β := fun l => (F l).V k) j i (x0 j)
        (fun h => hji h.symm))
      (fun hni => absurd hi hni)).trans ?_
    exact DirectSum.of_eq_same (β := fun l => (F l).V k) i (x0 i)
  · refine (Finset.sum_eq_zero fun j hj =>
      DirectSum.of_eq_of_ne (β := fun l => (F l).V k) j i (x0 j)
        (fun hji => hi (hji.symm ▸ hj))).trans ?_
    exact (DFinsupp.notMem_support_iff.mp hi).symm

def discChain (Y : QChain.{u}) : QChain.{u} where
  V k := Y.V k × Y.V (k - 1)
  grp _ := inferInstance
  mod _ := inferInstance
  d k :=
    { toFun := fun p => (0, vCast Y (add_sub_cancel_right k 1).symm p.1)
      map_add' := fun a b => Prod.ext (add_zero 0).symm (map_add _ a.1 b.1)
      map_smul' := fun c a => Prod.ext (smul_zero c).symm (map_smul _ c a.1) }
  dd _ _ := Prod.ext rfl (map_zero _)

lemma isAcyclic_discChain (Y : QChain.{u}) : IsAcyclic (discChain Y) := by
  intro k ⟨a, b⟩ h
  have ha0 : vCast Y (add_sub_cancel_right k 1).symm a = 0 := congrArg Prod.snd h
  have ha : a = 0 := by
    have := congrArg (vCast Y (add_sub_cancel_right k 1)) ha0
    rwa [vCast_vCast, vCast_rfl, map_zero] at this
  refine ⟨(b, 0), ?_⟩
  have hcast : ∀ {m n : ℤ} (hmn : m = n) (p : Y.V m × Y.V (m - 1)),
      vCast (discChain Y) hmn p = (vCast Y hmn p.1, vCast Y (congrArg (· - 1) hmn) p.2) := by
    rintro m _ rfl ⟨_, _⟩; rfl
  change vCast (discChain Y) (sub_add_cancel k 1)
    (0, vCast Y (add_sub_cancel_right (k - 1) 1).symm b) = (a, b)
  rw [hcast, map_zero, vCast_vCast, vCast_rfl, ha]

def discLift {Y Z : QChain.{u}} (φ : ∀ k : ℤ, Y.V k →ₗ[ℚ] Z.V k) : discChain Y ⟶ Z where
  f k :=
    { toFun := fun p => φ k p.1 + vCast Z (sub_add_cancel k 1) (Z.d (k - 1) (φ (k - 1) p.2))
      map_add' := fun a b => by
        change φ k (a.1 + b.1) + vCast Z _ (Z.d (k - 1) (φ (k - 1) (a.2 + b.2))) = _
        simp only [map_add]; abel
      map_smul' := fun c a => by
        change φ k (c • a.1) + vCast Z _ (Z.d (k - 1) (φ (k - 1) (c • a.2))) = _
        simp only [map_smul]; exact (smul_add c _ _).symm }
  comm k p := by
    change φ (k + 1) 0 +
      vCast Z (sub_add_cancel (k + 1) 1)
        (Z.d (k + 1 - 1) (φ (k + 1 - 1) (vCast Y (add_sub_cancel_right k 1).symm p.1))) =
      Z.d k (φ k p.1 + vCast Z (sub_add_cancel k 1) (Z.d (k - 1) (φ (k - 1) p.2)))
    rw [map_zero, zero_add, map_add, d_vCast, Z.dd (k - 1), map_zero, add_zero]
    have hstep : ∀ {m n : ℤ} (h : m = n) (y : Y.V n),
        vCast Z (congrArg (· + 1) h) (Z.d m (φ m (vCast Y h.symm y))) = Z.d n (φ n y) := by
      rintro m _ rfl y; rfl
    exact hstep (add_sub_cancel_right k 1) p.1

def discProj (Y : QChain.{u}) : discChain Y ⟶ Y :=
  discLift fun _ => LinearMap.id

lemma discProj_surj (Y : QChain.{u}) : qFib (discProj Y) := fun k y =>
  ⟨(y, 0), by change y + vCast Y _ (Y.d (k - 1) 0) = y; rw [map_zero, map_zero, add_zero]⟩

def coDiscChain (X : QChain.{u}) : QChain.{u} where
  V k := X.V k × X.V (k + 1)
  grp _ := inferInstance
  mod _ := inferInstance
  d _ :=
    { toFun := fun p => (p.2, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun c _ => Prod.ext rfl (smul_zero c).symm }
  dd _ _ := rfl

lemma isAcyclic_coDiscChain (X : QChain.{u}) : IsAcyclic (coDiscChain X) := by
  intro k ⟨a, b⟩ h
  have hb : b = 0 := congrArg Prod.fst h
  refine ⟨(0, vCast X (sub_add_cancel k 1).symm a), ?_⟩
  have hcast : ∀ {m n : ℤ} (hmn : m = n) (p : X.V m × X.V (m + 1)),
      vCast (coDiscChain X) hmn p = (vCast X hmn p.1, vCast X (congrArg (· + 1) hmn) p.2) := by
    rintro m _ rfl ⟨_, _⟩; rfl
  change vCast (coDiscChain X) (sub_add_cancel k 1) (vCast X (sub_add_cancel k 1).symm a, 0) =
    (a, b)
  rw [hcast, vCast_vCast, vCast_rfl, map_zero, hb]

def coDiscIncl (X : QChain.{u}) : X ⟶ coDiscChain X where
  f k := (LinearMap.id : X.V k →ₗ[ℚ] X.V k).prod (X.d k)
  comm k x := Prod.ext rfl (X.dd k x)

lemma exists_linear_retraction {A B : Type u} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (i : A →ₗ[ℚ] B) (hi : Function.Injective i) :
    ∃ r : B →ₗ[ℚ] A, ∀ a, r (i a) = a := by
  obtain ⟨g, hg⟩ := Submodule.exists_isCompl (LinearMap.range i)
  have hbij : Function.Bijective
      ((LinearMap.range i).subtype.coprod g.subtype : ↥(LinearMap.range i) × ↥g →ₗ[ℚ] B) := by
    refine ⟨fun p q hpq => ?_, fun b => ?_⟩
    · have heq : (p.1 - q.1).1 = (q.2 - p.2).1 := by
        have h1 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := hpq
        calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - q.1.1 - p.2.1 := by abel
          _ = (q.1.1 + q.2.1) - q.1.1 - p.2.1 := by rw [h1]
          _ = q.2.1 - p.2.1 := by abel
      have h10 : (p.1 - q.1).1 ∈ LinearMap.range i ⊓ g :=
        ⟨(p.1 - q.1).2, heq.symm ▸ (q.2 - p.2).2⟩
      rw [hg.inf_eq_bot] at h10
      have hp1 : p.1 = q.1 := sub_eq_zero.mp (Subtype.ext h10)
      have hp2 : p.2 = q.2 := by
        have h1 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := hpq
        rw [hp1] at h1
        exact Subtype.ext (add_left_cancel h1)
      exact Prod.ext hp1 hp2
    · have htop : b ∈ LinearMap.range i ⊔ g := by rw [hg.sup_eq_top]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
  let e := LinearEquiv.ofBijective ((LinearMap.range i).subtype.coprod g.subtype) hbij
  let proj : B →ₗ[ℚ] ↥(LinearMap.range i) := (LinearMap.fst ℚ _ _).comp e.symm.toLinearMap
  let inv : ↥(LinearMap.range i) →ₗ[ℚ] A := (LinearEquiv.ofInjective i hi).symm.toLinearMap
  refine ⟨inv.comp proj, fun a => ?_⟩
  have he : e (⟨i a, ⟨a, rfl⟩⟩, 0) = i a := add_zero (i a)
  have hp : proj (i a) = ⟨i a, ⟨a, rfl⟩⟩ :=
    congrArg Prod.fst (e.injective ((e.apply_symm_apply (i a)).trans he.symm))
  exact (congrArg inv hp).trans ((LinearEquiv.ofInjective i hi).symm_apply_apply a)

lemma exists_linear_section {A B : Type u} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (p : A →ₗ[ℚ] B) (hp : Function.Surjective p) :
    ∃ σ : B →ₗ[ℚ] A, ∀ b, p (σ b) = b := by
  obtain ⟨g, hg⟩ := Submodule.exists_isCompl (LinearMap.ker p)
  have hinj : Function.Injective (p.comp g.subtype) := fun u v huv => by
    have hmem : (u - v : ↥g).1 ∈ LinearMap.ker p := by
      change p (u.1 - v.1) = 0; rw [map_sub, sub_eq_zero]; exact huv
    have h0 : (u - v).1 ∈ LinearMap.ker p ⊓ g := ⟨hmem, (u - v).2⟩
    rw [hg.inf_eq_bot] at h0
    exact sub_eq_zero.mp (Subtype.ext h0)
  have hsurj : Function.Surjective (p.comp g.subtype) := fun b => by
    obtain ⟨a, rfl⟩ := hp b
    have htop : a ∈ LinearMap.ker p ⊔ g := by rw [hg.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [← huv]
    change p v = p (u + v)
    have hpu : p u = 0 := hu
    rw [map_add, hpu, zero_add]
  let e : ↥g ≃ₗ[ℚ] B := LinearEquiv.ofBijective (p.comp g.subtype) ⟨hinj, hsurj⟩
  exact ⟨g.subtype.comp e.symm.toLinearMap, fun b => e.apply_symm_apply b⟩

lemma disc_lift_fib {D X Y : QChain.{u}} (p : X ⟶ Y) (hp : qFib p) (b : discChain D ⟶ Y) :
    ∃ l : discChain D ⟶ X, l ≫ p = b := by
  choose σ hσ using fun k => exists_linear_section (p.f k) (hp k)
  let φ : ∀ k : ℤ, D.V k →ₗ[ℚ] X.V k := fun k =>
    (σ k).comp ((b.f k).comp (LinearMap.inl ℚ (D.V k) (D.V (k - 1))))
  refine ⟨discLift φ, QChainHom.ext fun k ⟨u, v⟩ => ?_⟩
  have h1 : p.f k (φ k u) = b.f k (u, 0) := hσ k (b.f k (u, 0))
  have h2 : p.f k (vCast X (sub_add_cancel k 1) (X.d (k - 1) (φ (k - 1) v))) =
      b.f k (0, v) := by
    have hφv : p.f (k - 1) (φ (k - 1) v) = b.f (k - 1) (v, 0) := hσ (k - 1) _
    rw [f_vCast, p.comm (k - 1), hφv, ← b.comm (k - 1) (v, 0)]
    have heq : vCast Y (sub_add_cancel k 1) (b.f (k - 1 + 1) ((discChain D).d (k - 1) (v, 0))) =
        b.f k (vCast (discChain D) (sub_add_cancel k 1) ((discChain D).d (k - 1) (v, 0))) :=
      (f_vCast b (sub_add_cancel k 1) _).symm
    rw [heq]
    congr 1
    have hcast : ∀ {m n : ℤ} (hmn : m = n) (q : D.V m × D.V (m - 1)),
        vCast (discChain D) hmn q = (vCast D hmn q.1, vCast D (congrArg (· - 1) hmn) q.2) := by
      rintro m _ rfl ⟨_, _⟩; rfl
    change vCast (discChain D) (sub_add_cancel k 1)
      (0, vCast D (add_sub_cancel_right (k - 1) 1).symm v) = (0, v)
    rw [hcast, map_zero, vCast_vCast, vCast_rfl]
  change p.f k (φ k u + vCast X (sub_add_cancel k 1) (X.d (k - 1) (φ (k - 1) v))) = b.f k (u, v)
  have hsplit : b.f k (u, v) = b.f k (u, 0) + b.f k (0, v) := by
    exact (congrArg (b.f k) (Prod.ext (add_zero u).symm (zero_add v).symm)).trans
      (map_add (b.f k) (u, 0) (0, v))
  rw [map_add, h1, h2, hsplit]

lemma inl_disc_lift_fib {A D X Y : QChain.{u}} (p : X ⟶ Y) (hp : qFib p) :
    HasLiftingProperty (biprodInl A (discChain D)) p := by
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨lD, hlD⟩ := disc_lift_fib p hp (biprodInr A (discChain D) ≫ b)
  refine ⟨⟨biprodDesc t lD, QChainHom.ext fun k a => ?_, QChainHom.ext fun k ⟨a, w⟩ => ?_⟩⟩
  · change t.f k a + lD.f k 0 = t.f k a
    rw [map_zero, add_zero]
  · have h1 : p.f k (t.f k a) = b.f k (a, 0) := congrArg (fun m => m.f k a) sq.w
    have h2 : p.f k (lD.f k w) = b.f k (0, w) := congrArg (fun m => m.f k w) hlD
    change p.f k (t.f k a + lD.f k w) = b.f k (a, w)
    have hsplit : b.f k (a, w) = b.f k (a, 0) + b.f k (0, w) := by
      exact (congrArg (b.f k) (Prod.ext (add_zero a).symm (zero_add w).symm)).trans
        (map_add (b.f k) (a, 0) (0, w))
    rw [map_add, h1, h2, hsplit]

lemma contractible_of_isAcyclic {Z : QChain.{u}} (hZ : IsAcyclic Z) :
    ∃ s : ∀ k : ℤ, Z.V (k + 1) →ₗ[ℚ] Z.V k,
      ∀ (k : ℤ) (z : Z.V k), s k (Z.d k z) + vCast Z (sub_add_cancel k 1) (Z.d (k - 1)
        (s (k - 1) (vCast Z (sub_add_cancel k 1).symm z))) = z := by
  have hsec : ∀ k : ℤ, ∃ σ : ↥(LinearMap.ker (Z.d (k + 1))) →ₗ[ℚ] Z.V k,
      ∀ u : ↥(LinearMap.ker (Z.d (k + 1))), Z.d k (σ u) = u.1 := by
    intro k
    let p : Z.V k →ₗ[ℚ] ↥(LinearMap.ker (Z.d (k + 1))) :=
      LinearMap.codRestrict _ (Z.d k) (Z.dd k)
    have hp : Function.Surjective p := fun ⟨z, hz⟩ => by
      obtain ⟨z', hz'⟩ := hZ (k + 1) z hz
      refine ⟨vCast Z (add_sub_cancel_right k 1) z', Subtype.ext ?_⟩
      change Z.d k (vCast Z (add_sub_cancel_right k 1) z') = z
      have hd := d_vCast Z (add_sub_cancel_right k 1) z'
      rw [hd, ← hz']
    obtain ⟨σ, hσ⟩ := exists_linear_section p hp
    exact ⟨σ, fun u => congrArg Subtype.val (hσ u)⟩
  choose σ hσ using hsec
  let uMap : ∀ k : ℤ, Z.V (k + 1) →ₗ[ℚ] ↥(LinearMap.ker (Z.d (k + 1 + 1))) := fun k =>
    LinearMap.codRestrict _ (Z.d (k + 1)) (Z.dd (k + 1))
  let wMap : ∀ k : ℤ, Z.V (k + 1) →ₗ[ℚ] ↥(LinearMap.ker (Z.d (k + 1))) := fun k =>
    LinearMap.codRestrict _ (LinearMap.id - (σ (k + 1)).comp (uMap k)) fun z => by
      change Z.d (k + 1) (z - σ (k + 1) ⟨Z.d (k + 1) z, Z.dd (k + 1) z⟩) = 0
      rw [map_sub, hσ (k + 1), sub_self]
  let s : ∀ k : ℤ, Z.V (k + 1) →ₗ[ℚ] Z.V k := fun k => (σ k).comp (wMap k)
  refine ⟨s, fun k z => ?_⟩
  have h1 : wMap k (Z.d k z) = ⟨Z.d k z, Z.dd k z⟩ := by
    apply Subtype.ext
    change Z.d k z - σ (k + 1) ⟨Z.d (k + 1) (Z.d k z), _⟩ = Z.d k z
    have h0 : (⟨Z.d (k + 1) (Z.d k z), Z.dd (k + 1) (Z.d k z)⟩ :
        ↥(LinearMap.ker (Z.d (k + 1 + 1)))) = 0 := Subtype.ext (Z.dd k z)
    rw [h0, map_zero, sub_zero]
  have h2 : vCast Z (sub_add_cancel k 1)
      (Z.d (k - 1) (s (k - 1) (vCast Z (sub_add_cancel k 1).symm z))) =
      z - σ k ⟨Z.d k z, Z.dd k z⟩ := by
    have hstep : ∀ {m n : ℤ} (hmn : m + 1 = n) (y : Z.V n),
        vCast Z hmn (Z.d m (s m (vCast Z hmn.symm y))) = y - σ n ⟨Z.d n y, Z.dd n y⟩ := by
      rintro m _ rfl y
      change Z.d m (σ m (wMap m y)) = _
      exact hσ m (wMap m y)
    exact hstep (sub_add_cancel k 1) z
  change σ k (wMap k (Z.d k z)) + _ = z
  rw [h1, h2, add_sub_cancel]

lemma isAcyclic_ker_of_trivFib {X Y : QChain.{u}} (p : X ⟶ Y) (hfib : qFib p) (hweq : qWeq p) :
    IsAcyclic (eqChain p (zeroHom X Y)) := by
  intro k ⟨x, hx⟩ hdx
  have hpx : p.f k x = 0 := by change p.f k x - 0 = 0 at hx; rwa [sub_zero] at hx
  have hdx' : X.d k x = 0 := congrArg Subtype.val hdx
  obtain ⟨x₁, hx₁⟩ := (hweq k).1 x hdx' (by rw [hpx]; exact isBound_zero Y k)
  have hdy : Y.d (k - 1) (p.f (k - 1) x₁) = 0 := by
    rw [← p.comm (k - 1) x₁]
    have h0 : p.f k (vCast X (sub_add_cancel k 1) (X.d (k - 1) x₁)) = 0 := by rw [hx₁, hpx]
    rw [f_vCast] at h0
    have := congrArg (vCast Y (sub_add_cancel k 1).symm) h0
    rwa [vCast_vCast, vCast_rfl, map_zero] at this
  obtain ⟨x₂, hx₂d, y₂, hy₂⟩ := (hweq (k - 1)).2 (p.f (k - 1) x₁) hdy
  obtain ⟨x₃, hx₃⟩ := hfib (k - 1 - 1) y₂
  let w : X.V (k - 1) :=
    x₁ - x₂ - vCast X (sub_add_cancel (k - 1) 1) (X.d (k - 1 - 1) x₃)
  have hpw : p.f (k - 1) w - 0 = 0 := by
    rw [sub_zero]
    simp only [w, map_sub, f_vCast, p.comm (k - 1 - 1), hx₃, hy₂]
    abel
  refine ⟨⟨w, hpw⟩, Subtype.ext ?_⟩
  have hcast : ∀ {m n : ℤ} (hmn : m = n) (u : (eqChain p (zeroHom X Y)).V m),
      (vCast (eqChain p (zeroHom X Y)) hmn u).1 = vCast X hmn u.1 := by
    rintro m _ rfl _; rfl
  rw [hcast]
  change vCast X (sub_add_cancel k 1) (X.d (k - 1) w) = x
  simp only [w, map_sub, d_vCast, X.dd (k - 1 - 1), hx₂d, map_zero, sub_zero, hx₁]

lemma qChain_lift_cof_trivFib {A B X Y : QChain.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hcof : qCof i) (hfib : qFib p) (hweq : qWeq p) : HasLiftingProperty i p := by
  refine ⟨fun {t b} sq => ?_⟩
  choose r hr using fun k => exists_linear_retraction (i.f k) (hcof k)
  choose q hq using fun k => exists_linear_section (p.f k) (hfib k)
  let l₀ : ∀ k : ℤ, B.V k →ₗ[ℚ] X.V k := fun k =>
    (t.f k).comp (r k) + (q k).comp ((b.f k).comp (LinearMap.id - (i.f k).comp (r k)))
  have hl₀_i : ∀ (k : ℤ) (a : A.V k), l₀ k (i.f k a) = t.f k a := fun k a => by
    simp [l₀, hr k a]
  have hl₀_p : ∀ (k : ℤ) (v : B.V k), p.f k (l₀ k v) = b.f k v := fun k v => by
    have hsq : ∀ a, p.f k (t.f k a) = b.f k (i.f k a) :=
      fun a => congrArg (fun m => m.f k a) sq.w
    simp [l₀, hq k, hsq]
  let K := eqChain p (zeroHom X Y)
  obtain ⟨sK, hsK⟩ := contractible_of_isAcyclic (isAcyclic_ker_of_trivFib p hfib hweq)
  let δ : ∀ k : ℤ, B.V k →ₗ[ℚ] K.V (k + 1) := fun k =>
    LinearMap.codRestrict _ ((X.d k).comp (l₀ k) - (l₀ (k + 1)).comp (B.d k)) fun v => by
      change p.f (k + 1) (X.d k (l₀ k v) - l₀ (k + 1) (B.d k v)) - 0 = 0
      rw [sub_zero, map_sub, p.comm k, hl₀_p k, hl₀_p (k + 1), ← b.comm k, sub_self]
  have hδ_i : ∀ (k : ℤ) (a : A.V k), δ k (i.f k a) = 0 := fun k a => Subtype.ext (by
    change X.d k (l₀ k (i.f k a)) - l₀ (k + 1) (B.d k (i.f k a)) = 0
    rw [hl₀_i k, ← i.comm k, hl₀_i (k + 1), t.comm k, sub_self])
  have hδ_d : ∀ (k : ℤ) (v : B.V k), K.d (k + 1) (δ k v) = -δ (k + 1) (B.d k v) :=
    fun k v => Subtype.ext (by
      change X.d (k + 1) (X.d k (l₀ k v) - l₀ (k + 1) (B.d k v)) =
        -(X.d (k + 1) (l₀ (k + 1) (B.d k v)) - l₀ (k + 1 + 1) (B.d (k + 1) (B.d k v)))
      rw [map_sub, X.dd k, B.dd k, map_zero]; abel)
  let subK : ∀ k : ℤ, K.V k →ₗ[ℚ] X.V k := fun k => (LinearMap.ker (p.f k - 0)).subtype
  let lHom : B ⟶ X :=
    { f := fun k => l₀ k - (subK k).comp ((sK k).comp (δ k))
      comm := fun k v => by
        have hstep := congrArg Subtype.val (hsK (k + 1) (δ k v))
        have hcastK : ∀ {m n : ℤ} (hmn : m = n) (u : K.V m),
            (vCast K hmn u).1 = vCast X hmn u.1 := by
          rintro m _ rfl _; rfl
        have h2 : (vCast K (sub_add_cancel (k + 1) 1)
            (K.d (k + 1 - 1) (sK (k + 1 - 1)
              (vCast K (sub_add_cancel (k + 1) 1).symm (δ k v))))).1 =
            X.d k (sK k (δ k v)).1 := by
          have hgen : ∀ {m n : ℤ} (hmn : m = n) (u : K.V (n + 1)),
              (vCast K (congrArg (· + 1) hmn)
                (K.d m (sK m (vCast K (congrArg (· + 1) hmn).symm u)))).1 =
                X.d n (sK n u).1 := by
            rintro m _ rfl _; rfl
          exact hgen (add_sub_cancel_right k 1) (δ k v)
        change (sK (k + 1) (K.d (k + 1) (δ k v))).1 + _ =
          X.d k (l₀ k v) - l₀ (k + 1) (B.d k v) at hstep
        rw [h2, hδ_d k v, map_neg] at hstep
        have hneg : -(sK (k + 1) (δ (k + 1) (B.d k v))).1 + X.d k (sK k (δ k v)).1 =
            X.d k (l₀ k v) - l₀ (k + 1) (B.d k v) := hstep
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
        change l₀ (k + 1) (B.d k v) - (sK (k + 1) (δ (k + 1) (B.d k v))).1 =
          X.d k (l₀ k v) - X.d k (sK k (δ k v)).1
        calc l₀ (k + 1) (B.d k v) - (sK (k + 1) (δ (k + 1) (B.d k v))).1
            = l₀ (k + 1) (B.d k v) + (-(sK (k + 1) (δ (k + 1) (B.d k v))).1 +
                X.d k (sK k (δ k v)).1) - X.d k (sK k (δ k v)).1 := by abel
          _ = l₀ (k + 1) (B.d k v) + (X.d k (l₀ k v) - l₀ (k + 1) (B.d k v)) -
                X.d k (sK k (δ k v)).1 := by rw [hneg]
          _ = X.d k (l₀ k v) - X.d k (sK k (δ k v)).1 := by abel }
  refine ⟨⟨lHom, QChainHom.ext fun k a => ?_, QChainHom.ext fun k v => ?_⟩⟩
  · change l₀ k (i.f k a) - (sK k (δ k (i.f k a))).1 = t.f k a
    rw [hδ_i k a, map_zero, hl₀_i k a]; exact sub_zero _
  · have hk0 : p.f k (sK k (δ k v)).1 = 0 := by
      have h2 := (sK k (δ k v)).2
      change p.f k (sK k (δ k v)).1 - 0 = 0 at h2
      rwa [sub_zero] at h2
    change p.f k (l₀ k v - (sK k (δ k v)).1) = b.f k v
    rw [map_sub, hl₀_p k v, hk0, sub_zero]

lemma qChain_fac_trivCof_fib {X Y : QChain.{u}} (f : X ⟶ Y) :
    ∃ (Z : QChain.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      (qCof i ∧ qWeq i) ∧ qFib p ∧ i ≫ p = f ∧
        ∀ {E B : QChain.{u}} (q : E ⟶ B), qFib q → HasLiftingProperty i q :=
  ⟨biprodChain X (discChain Y), biprodInl X (discChain Y), biprodDesc f (discProj Y),
    ⟨fun _ _ _ h => congrArg Prod.fst h,
      qWeq_inl_of_acyclic X (discChain Y) (isAcyclic_discChain Y)⟩,
    fun k y => ⟨(0, (y, 0)), by
      change f.f k 0 + (discProj Y).f k (y, 0) = y
      rw [map_zero, zero_add]
      change y + vCast Y _ (Y.d (k - 1) 0) = y
      rw [map_zero, map_zero, add_zero]⟩,
    QChainHom.ext fun k x => by
      change f.f k x + (discProj Y).f k 0 = f.f k x
      rw [map_zero, add_zero],
    fun q hq => inl_disc_lift_fib q hq⟩

lemma qChain_lift_trivCof_fib {A B X Y : QChain.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hcof : qCof i) (hweq : qWeq i) (hfib : qFib p) : HasLiftingProperty i p := by
  obtain ⟨Z, j, r, ⟨_, hjw⟩, hrf, hjr, hjlift⟩ := qChain_fac_trivCof_fib i
  have hrw : qWeq r := qWeq_twoOutOfThree.of_precomp j r hjw (by rwa [hjr])
  have : HasLiftingProperty i r := qChain_lift_cof_trivFib i r hcof hrf hrw
  have sq : CommSq j i r (𝟙 B) := ⟨by rw [hjr, Category.comp_id]⟩
  let s : B ⟶ Z := sq.lift
  have hs1 : i ≫ s = j := sq.fac_left
  have hs2 : s ≫ r = 𝟙 B := sq.fac_right
  have : HasLiftingProperty j p := hjlift p hfib
  refine ⟨fun {t b} sq2 => ?_⟩
  have sq3 : CommSq t j p (r ≫ b) := ⟨by rw [← Category.assoc, hjr, sq2.w]⟩
  refine ⟨⟨s ≫ sq3.lift, ?_, ?_⟩⟩
  · rw [← Category.assoc, hs1, sq3.fac_left]
  · rw [Category.assoc, sq3.fac_right, ← Category.assoc, hs2, Category.id_comp]

lemma qChain_cycle_lift {X Y : QChain.{u}} (p : X ⟶ Y) (hfib : qFib p) (hweq : qWeq p)
    (k : ℤ) (z : X.V (k + 1)) (hz : X.d (k + 1) z = 0) (y : Y.V k) (hy : Y.d k y = p.f (k + 1) z) :
    ∃ x : X.V k, X.d k x = z ∧ p.f k x = y := by
  obtain ⟨x₀, hx₀⟩ := hfib k y
  have hmem : z - X.d k x₀ ∈ LinearMap.ker (p.f (k + 1) - 0) := by
    change p.f (k + 1) (z - X.d k x₀) - 0 = 0
    rw [sub_zero, map_sub, p.comm k x₀, hx₀, hy, sub_self]
  have hd : (eqChain p (zeroHom X Y)).d (k + 1) ⟨z - X.d k x₀, hmem⟩ = 0 :=
    Subtype.ext (by change X.d (k + 1) (z - X.d k x₀) = 0; rw [map_sub, hz, X.dd k, sub_zero])
  obtain ⟨⟨w, hw⟩, hdw⟩ := isAcyclic_ker_of_trivFib p hfib hweq (k + 1) ⟨z - X.d k x₀, hmem⟩ hd
  let w' : X.V k := vCast X (add_sub_cancel_right k 1) w
  have hpw' : p.f k w' = 0 := by
    have hpw : p.f (k + 1 - 1) w = 0 := by
      change p.f (k + 1 - 1) w - 0 = 0 at hw; rwa [sub_zero] at hw
    rw [show p.f k w' = vCast Y (add_sub_cancel_right k 1) (p.f (k + 1 - 1) w) from
      f_vCast p _ w, hpw, map_zero]
  have hdw' : X.d k w' = z - X.d k x₀ := by
    have h1 := congrArg Subtype.val hdw
    have hcast : ∀ {m n : ℤ} (hmn : m = n) (u : (eqChain p (zeroHom X Y)).V m),
        (vCast (eqChain p (zeroHom X Y)) hmn u).1 = vCast X hmn u.1 := by
      rintro m _ rfl _; rfl
    rw [hcast] at h1
    rw [show X.d k w' = vCast X (congrArg (· + 1) (add_sub_cancel_right k 1))
      (X.d (k + 1 - 1) w) from d_vCast X _ w]
    have heq : congrArg (· + 1) (add_sub_cancel_right k 1) = sub_add_cancel (k + 1) 1 :=
      Subsingleton.elim _ _
    rw [heq]; exact h1
  refine ⟨x₀ + w', ?_, ?_⟩
  · rw [map_add, hdw', add_sub_cancel]
  · rw [map_add, hx₀, hpw', add_zero]

local instance instCatFibQChain : CategoryWithFibrations QChain.{u} where
  fibrations := qFib
local instance instCatCofQChain : CategoryWithCofibrations QChain.{u} where
  cofibrations := qCof
local instance instCatWeqQChain : CategoryWithWeakEquivalences QChain.{u} where
  weakEquivalences := qWeq

local instance instModelCategoryQChain : ModelCategory QChain.{u} where
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := by change qWeq.{u}.HasTwoOutOfThreeProperty; exact qWeq_twoOutOfThree
  cm3a := by change qWeq.{u}.IsStableUnderRetracts; exact qWeq_retract
  cm3b := by change qFib.{u}.IsStableUnderRetracts; exact qFib_retract
  cm3c := by change qCof.{u}.IsStableUnderRetracts; exact qCof_retract
  cm4a i p hci hwi hfp :=
    qChain_lift_trivCof_fib i p ((cofibration_iff i).mp hci)
      ((weakEquivalence_iff i).mp hwi) ((fibration_iff p).mp hfp)
  cm4b i p hci hfp hwp :=
    qChain_lift_cof_trivFib i p ((cofibration_iff i).mp hci)
      ((fibration_iff p).mp hfp) ((weakEquivalence_iff p).mp hwp)
  cm5a := ⟨fun f => by
    obtain ⟨Z, i, p, hi, hp, hfac, _⟩ := qChain_fac_trivCof_fib f
    exact ⟨{
      Z := Z
      i := i
      p := p
      fac := hfac
      hi := (mem_trivialCofibrations_iff i).mpr
        ⟨(cofibration_iff i).mpr hi.1, (weakEquivalence_iff i).mpr hi.2⟩
      hp := (show fibrations QChain.{u} p from hp) }⟩⟩
  cm5b := ⟨fun {X Y} f =>
    ⟨{ Z := biprodChain Y (coDiscChain X)
       i := biprodLift f (coDiscIncl X)
       p := biprodFst Y (coDiscChain X)
       fac := QChainHom.ext fun _ _ => rfl
       hi := (show cofibrations QChain.{u} (biprodLift f (coDiscIncl X)) from
         fun _ _ _ h => congrArg Prod.fst (congrArg Prod.snd h))
       hp := (mem_trivialFibrations_iff _).mpr
         ⟨(fibration_iff (biprodFst Y (coDiscChain X))).mpr
             (show qFib (biprodFst Y (coDiscChain X)) from fun _ y => ⟨(y, 0), rfl⟩),
           (weakEquivalence_iff (biprodFst Y (coDiscChain X))).mpr
             (show qWeq (biprodFst Y (coDiscChain X)) from
               qWeq_fst_of_acyclic Y (coDiscChain X) (isAcyclic_coDiscChain X))⟩ }⟩⟩

/-! ### Section 4: Projective Quillen model structure on `SimplicialObject QChain.{u}` -/

abbrev SQChain : Type (u + 1) := SimplicialObject QChain.{u}

def sWeq : MorphismProperty SQChain.{u} := fun _ _ f =>
  ∀ n : SimplexCategoryᵒᵖ, qWeq (f.app n)

def sFib : MorphismProperty SQChain.{u} := fun _ _ f =>
  ∀ n : SimplexCategoryᵒᵖ, qFib (f.app n)

def sTrivFib : MorphismProperty SQChain.{u} := fun _ _ f =>
  sFib f ∧ sWeq f

def sCof : MorphismProperty SQChain.{u} := sTrivFib.{u}.llp

lemma sWeq_twoOutOfThree : sWeq.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg n := qWeq_twoOutOfThree.comp_mem (f.app n) (g.app n) (hf n) (hg n)
  of_postcomp f g hg hfg n := qWeq_twoOutOfThree.of_postcomp (f.app n) (g.app n) (hg n) (hfg n)
  of_precomp f g hf hfg n := qWeq_twoOutOfThree.of_precomp (f.app n) (g.app n) (hf n) (hfg n)

def evalRetract (n : SimplexCategoryᵒᵖ) {A B X Y : SQChain.{u}} {f : A ⟶ B} {g : X ⟶ Y}
    (h : RetractArrow f g) : RetractArrow (f.app n) (g.app n) where
  i := Arrow.homMk (h.i.left.app n) (h.i.right.app n) (congrArg (fun m => m.app n) h.i.w)
  r := Arrow.homMk (h.r.left.app n) (h.r.right.app n) (congrArg (fun m => m.app n) h.r.w)
  retract := Arrow.hom_ext _ _
    (congrArg (fun m => m.app n) (congrArg CommaMorphism.left h.retract))
    (congrArg (fun m => m.app n) (congrArg CommaMorphism.right h.retract))

lemma sWeq_retract : sWeq.{u}.IsStableUnderRetracts where
  of_retract h hg n := qWeq_retract.of_retract (evalRetract n h) (hg n)

lemma sFib_retract : sFib.{u}.IsStableUnderRetracts where
  of_retract h hg n := qFib_retract.of_retract (evalRetract n h) (hg n)

lemma sCof_retract : sCof.{u}.IsStableUnderRetracts where
  of_retract {A B X Y} {f g} h hg _ _ p hp := ⟨fun {t b} sq => by
    have : HasLiftingProperty g p := hg p hp
    have hrw : (h.r.left : X ⟶ A) ≫ f = g ≫ (h.r.right : Y ⟶ B) := h.r.w
    have hiw : f ≫ (h.i.right : B ⟶ Y) = (h.i.left : A ⟶ X) ≫ g := h.i.w.symm
    have hretL : (h.i.left : A ⟶ X) ≫ h.r.left = 𝟙 A := congrArg CommaMorphism.left h.retract
    have hretR : (h.i.right : B ⟶ Y) ≫ h.r.right = 𝟙 B := congrArg CommaMorphism.right h.retract
    have sq' : CommSq (h.r.left ≫ t) g p (h.r.right ≫ b) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hrw, Category.assoc]⟩
    refine ⟨⟨h.i.right ≫ sq'.lift, ?_, ?_⟩⟩
    · rw [← Category.assoc, hiw, Category.assoc, sq'.fac_left, ← Category.assoc,
        hretL, Category.id_comp]
    · rw [Category.assoc, sq'.fac_right, ← Category.assoc, hretR, Category.id_comp]⟩

/-! #### Factorization CM5a in `SQChain.{u}` via free simplicial projective disks -/

def FreeIdx (m : SimplexCategoryᵒᵖ) : Type u :=
  ULift.{u} (Σ n : ℕ, unop m ⟶ SimplexCategory.mk n)

abbrev FreeMod (Y : SQChain.{u}) (m : SimplexCategoryᵒᵖ) (k : ℤ) (idx : FreeIdx.{u} m) : Type u :=
  (discChain (Y.obj (op (SimplexCategory.mk idx.down.1)))).V k

noncomputable def freeFam (Y : SQChain.{u}) (m : SimplexCategoryᵒᵖ) (idx : FreeIdx.{u} m) :
    QChain.{u} :=
  discChain (Y.obj (op (SimplexCategory.mk idx.down.1)))

noncomputable def freeMapHom (Y : SQChain.{u}) {m₁ m₂ : SimplexCategoryᵒᵖ} (β : m₁ ⟶ m₂) :
    coprodChain (freeFam Y m₁) ⟶ coprodChain (freeFam Y m₂) :=
  coprodDescHom fun idx =>
    coprodIn (freeFam Y m₂) (⟨⟨idx.down.1, β.unop ≫ idx.down.2⟩⟩ : FreeIdx.{u} m₂)

lemma freeMapHom_lof (Y : SQChain.{u}) {m₁ m₂ : SimplexCategoryᵒᵖ} (β : m₁ ⟶ m₂)
    (k : ℤ) (idx : FreeIdx.{u} m₁) (v : (freeFam Y m₁ idx).V k) :
    (freeMapHom Y β).f k (DirectSum.lof ℚ (FreeIdx.{u} m₁) (fun i => (freeFam Y m₁ i).V k) idx v) =
      DirectSum.lof ℚ (FreeIdx.{u} m₂) (fun i => (freeFam Y m₂ i).V k)
        ⟨⟨idx.down.1, β.unop ≫ idx.down.2⟩⟩ v :=
  coprodDescHom_lof _ idx k v

noncomputable def freeProjObj (Y : SQChain.{u}) : SQChain.{u} where
  obj m := coprodChain (freeFam Y m)
  map β := freeMapHom Y β
  map_id m := QChainHom.ext fun k x =>
    ds_eq ((freeMapHom Y (𝟙 m)).f k) LinearMap.id (fun idx v => by
      cases idx with | up p =>
        rcases p with ⟨n, α⟩
        have hl := freeMapHom_lof Y (𝟙 m) k ⟨⟨n, α⟩⟩ v
        have hα : (𝟙 m : m ⟶ m).unop ≫ α = α := Category.id_comp α
        dsimp only at hl ⊢
        rwa [hα] at hl) x
  map_comp {m₁ m₂ m₃} β₁ β₂ := QChainHom.ext fun k x =>
    ds_eq ((freeMapHom Y (β₁ ≫ β₂)).f k) (((freeMapHom Y β₂).f k).comp ((freeMapHom Y β₁).f k))
      (fun idx v => by
        have h1 := freeMapHom_lof Y (β₁ ≫ β₂) k idx v
        have h2 := freeMapHom_lof Y β₁ k idx v
        have h3 := freeMapHom_lof Y β₂ k ⟨⟨idx.down.1, β₁.unop ≫ idx.down.2⟩⟩ v
        have h4 : (β₁ ≫ β₂).unop ≫ idx.down.2 = β₂.unop ≫ β₁.unop ≫ idx.down.2 :=
          Category.assoc _ _ _
        refine h1.trans (Eq.trans ?_ (h3.symm.trans (congrArg ((freeMapHom Y β₂).f k) h2.symm)))
        dsimp only; rw [h4]) x

noncomputable def freeProjCounit (Y : SQChain.{u}) : freeProjObj Y ⟶ Y where
  app m := coprodDescHom (F := freeFam Y m) fun idx =>
    discProj (Y.obj (op (SimplexCategory.mk idx.down.1))) ≫ Y.map idx.down.2.op
  naturality {m₁ m₂} β := QChainHom.ext fun k x => by
    let c1 := coprodDescHom (F := freeFam Y m₁) fun idx =>
      discProj (Y.obj (op (SimplexCategory.mk idx.down.1))) ≫ Y.map idx.down.2.op
    let c2 := coprodDescHom (F := freeFam Y m₂) fun idx =>
      discProj (Y.obj (op (SimplexCategory.mk idx.down.1))) ≫ Y.map idx.down.2.op
    exact ds_eq ((c2.f k).comp ((freeMapHom Y β).f k)) (((Y.map β).f k).comp (c1.f k))
      (fun idx v => by
        have h1 := freeMapHom_lof Y β k idx v
        have h2 := coprodDescHom_lof (F := freeFam Y m₂)
          (fun i => discProj (Y.obj (op (SimplexCategory.mk i.down.1))) ≫ Y.map i.down.2.op)
          ⟨⟨idx.down.1, β.unop ≫ idx.down.2⟩⟩ k v
        have h3 := coprodDescHom_lof (F := freeFam Y m₁)
          (fun i => discProj (Y.obj (op (SimplexCategory.mk i.down.1))) ≫ Y.map i.down.2.op)
          idx k v
        refine (congrArg (c2.f k) h1).trans
          (h2.trans (Eq.trans ?_ (congrArg ((Y.map β).f k) h3.symm)))
        simp only [op_comp, Y.map_comp]; rfl) x

noncomputable def sBiprod (X Z : SQChain.{u}) : SQChain.{u} where
  obj m := biprodChain (X.obj m) (Z.obj m)
  map β :=
    { f := fun k => ((X.map β).f k).prodMap ((Z.map β).f k)
      comm := fun k p => Prod.ext ((X.map β).comm k p.1) ((Z.map β).comm k p.2) }
  map_id m := QChainHom.ext fun k p => Prod.ext
    (congrArg (fun h => h.f k p.1) (X.map_id m)) (congrArg (fun h => h.f k p.2) (Z.map_id m))
  map_comp β₁ β₂ := QChainHom.ext fun k p => Prod.ext
    (congrArg (fun h => h.f k p.1) (X.map_comp β₁ β₂))
    (congrArg (fun h => h.f k p.2) (Z.map_comp β₁ β₂))

def sBiprodInl (X Z : SQChain.{u}) : X ⟶ sBiprod X Z where
  app m := biprodInl (X.obj m) (Z.obj m)
  naturality _ _ β := QChainHom.ext fun k _ => Prod.ext rfl (map_zero ((Z.map β).f k)).symm

def sBiprodInr (X Z : SQChain.{u}) : Z ⟶ sBiprod X Z where
  app m := biprodInr (X.obj m) (Z.obj m)
  naturality _ _ β := QChainHom.ext fun k _ => Prod.ext (map_zero ((X.map β).f k)).symm rfl

def sBiprodDesc {X Z W : SQChain.{u}} (φ : X ⟶ W) (ψ : Z ⟶ W) : sBiprod X Z ⟶ W where
  app m := biprodDesc (φ.app m) (ψ.app m)
  naturality _ _ β := QChainHom.ext fun k p => by
    change (φ.app _).f k ((X.map β).f k p.1) + (ψ.app _).f k ((Z.map β).f k p.2) =
      (W.map β).f k ((φ.app _).f k p.1 + (ψ.app _).f k p.2)
    have h1 : (φ.app _).f k ((X.map β).f k p.1) = (W.map β).f k ((φ.app _).f k p.1) :=
      congrArg (fun h => h.f k p.1) (φ.naturality β)
    have h2 : (ψ.app _).f k ((Z.map β).f k p.2) = (W.map β).f k ((ψ.app _).f k p.2) :=
      congrArg (fun h => h.f k p.2) (ψ.naturality β)
    rw [map_add, h1, h2]

lemma sFac_trivCof_fib {X Y : SQChain.{u}} (f : X ⟶ Y) :
    ∃ (Z : SQChain.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      sWeq i ∧ sFib p ∧ i ≫ p = f ∧
        ∀ {E B : SQChain.{u}} (q : E ⟶ B), sFib q → HasLiftingProperty i q := by
  let Z := sBiprod X (freeProjObj Y)
  let i : X ⟶ Z := sBiprodInl X (freeProjObj Y)
  let p : Z ⟶ Y := sBiprodDesc f (freeProjCounit Y)
  have hiw : sWeq i := fun m =>
    qWeq_inl_of_acyclic (X.obj m) ((freeProjObj Y).obj m)
      (isAcyclic_coprod fun idx => isAcyclic_discChain _)
  have hpf : sFib p := fun m k y => by
    let n : ℕ := (unop m).len
    have hmk : op (SimplexCategory.mk n) = m := by
      cases m with | op a => cases a; rfl
    let y' : (Y.obj (op (SimplexCategory.mk n))).V k :=
      Equiv.cast (congrArg (fun r => (Y.obj r).V k) hmk.symm) y
    obtain ⟨w, hw⟩ := discProj_surj (Y.obj (op (SimplexCategory.mk n))) k y'
    let α : unop m ⟶ SimplexCategory.mk n :=
      Equiv.cast (congrArg (fun r => unop m ⟶ unop r) hmk.symm) (𝟙 (unop m))
    let idx : FreeIdx.{u} m := ⟨⟨n, α⟩⟩
    refine ⟨(0, DirectSum.lof ℚ (FreeIdx.{u} m) _ idx w), ?_⟩
    change (f.app m).f k 0 +
      ((freeProjCounit Y).app m).f k
        (DirectSum.lof ℚ (FreeIdx.{u} m) (fun i => (freeFam Y m i).V k) idx w) = y
    rw [map_zero, zero_add, show ((freeProjCounit Y).app m).f k
      (DirectSum.lof ℚ (FreeIdx.{u} m) (fun i => (freeFam Y m i).V k) idx w) =
      (discProj (Y.obj (op (SimplexCategory.mk n))) ≫ Y.map α.op).f k w from
      coprodDescHom_lof (F := freeFam Y m)
        (fun i => discProj (Y.obj (op (SimplexCategory.mk i.down.1))) ≫ Y.map i.down.2.op)
        idx k w]
    change (Y.map α.op).f k ((discProj _).f k w) = y
    rw [hw]
    clear hw w idx
    cases m with | op a =>
      cases a
      change (Y.map (𝟙 _)).f k y = y
      rw [Y.map_id]; rfl
  have hfac : i ≫ p = f := NatTrans.ext (funext fun m => QChainHom.ext fun k x => by
    change (f.app m).f k x + ((freeProjCounit Y).app m).f k 0 = (f.app m).f k x
    rw [map_zero, add_zero])
  refine ⟨Z, i, p, hiw, hpf, hfac, fun {E B} q hq => ⟨fun {t b} sq => ?_⟩⟩
  let bR : freeProjObj Y ⟶ B := sBiprodInr X (freeProjObj Y) ≫ b
  have hliftN : ∀ n : ℕ,
      ∃ g : discChain (Y.obj (op (SimplexCategory.mk n))) ⟶ E.obj (op (SimplexCategory.mk n)),
        g ≫ q.app (op (SimplexCategory.mk n)) =
          coprodIn (freeFam Y (op (SimplexCategory.mk n))) ⟨⟨n, 𝟙 (SimplexCategory.mk n)⟩⟩ ≫
            bR.app (op (SimplexCategory.mk n)) :=
    fun n => disc_lift_fib (q.app _) (hq _) _
  choose gN hgN using hliftN
  let lR : freeProjObj Y ⟶ E :=
    { app := fun m => coprodDescHom (F := freeFam Y m) fun idx =>
        gN idx.down.1 ≫ E.map idx.down.2.op
      naturality := fun {m₁ m₂} β => QChainHom.ext fun k x =>
        ds_eq (((coprodDescHom (F := freeFam Y m₂) fun idx =>
            gN idx.down.1 ≫ E.map idx.down.2.op).f k).comp ((freeMapHom Y β).f k))
          (((E.map β).f k).comp ((coprodDescHom (F := freeFam Y m₁) fun idx =>
            gN idx.down.1 ≫ E.map idx.down.2.op).f k))
          (fun idx w => by
            have h1 := freeMapHom_lof Y β k idx w
            have h2 := coprodDescHom_lof (F := freeFam Y m₂)
              (fun i => gN i.down.1 ≫ E.map i.down.2.op)
              ⟨⟨idx.down.1, β.unop ≫ idx.down.2⟩⟩ k w
            have h3 := coprodDescHom_lof (F := freeFam Y m₁)
              (fun i => gN i.down.1 ≫ E.map i.down.2.op) idx k w
            refine (congrArg _ h1).trans
              (h2.trans (Eq.trans ?_ (congrArg ((E.map β).f k) h3.symm)))
            simp only [op_comp, E.map_comp]; rfl) x }
  have hlR : lR ≫ q = bR := NatTrans.ext (funext fun m => QChainHom.ext fun k x =>
    ds_eq (((q.app m).f k).comp ((lR.app m).f k)) ((bR.app m).f k) (fun idx w => by
      change (q.app m).f k ((coprodDescHom (F := freeFam Y m)
        (fun i => gN i.down.1 ≫ E.map i.down.2.op)).f k _) = (bR.app m).f k _
      rw [coprodDescHom_lof (F := freeFam Y m) _ idx k w]
      change ((gN idx.down.1 ≫ E.map idx.down.2.op) ≫ q.app m).f k w = _
      rw [Category.assoc, q.naturality idx.down.2.op, ← Category.assoc, hgN idx.down.1]
      have hnat := congrArg (fun h => h.f k
        (DirectSum.lof ℚ (FreeIdx.{u} (op (SimplexCategory.mk idx.down.1)))
          (fun i => (freeFam Y (op (SimplexCategory.mk idx.down.1)) i).V k)
          ⟨⟨idx.down.1, 𝟙 (SimplexCategory.mk idx.down.1)⟩⟩ w))
        (bR.naturality idx.down.2.op)
      refine hnat.symm.trans ?_
      cases idx with | up p =>
        rcases p with ⟨n, α⟩
        have hf := freeMapHom_lof Y α.op k ⟨⟨n, 𝟙 (SimplexCategory.mk n)⟩⟩ w
        have hα : (α.op).unop ≫ 𝟙 (SimplexCategory.mk n) = α := Category.comp_id α
        rw [hα] at hf
        exact congrArg ((bR.app m).f k) hf) x)
  refine ⟨⟨sBiprodDesc t lR,
    NatTrans.ext (funext fun m => QChainHom.ext fun k x => by
      change (t.app m).f k x + (lR.app m).f k 0 = (t.app m).f k x
      rw [map_zero, add_zero]),
    NatTrans.ext (funext fun m => QChainHom.ext fun k ⟨x, w⟩ => by
      have h1 : (q.app m).f k ((t.app m).f k x) = (b.app m).f k (x, 0) :=
        congrArg (fun h => (h.app m).f k x) sq.w
      have h2 : (q.app m).f k ((lR.app m).f k w) = (b.app m).f k (0, w) :=
        congrArg (fun h => (h.app m).f k w) hlR
      change (q.app m).f k ((t.app m).f k x + (lR.app m).f k w) = (b.app m).f k (x, w)
      have hsp : (b.app m).f k (x, w) = (b.app m).f k (x, 0) + (b.app m).f k (0, w) := by
        exact (congrArg ((b.app m).f k) (Prod.ext (add_zero x).symm (zero_add w).symm)).trans
          (map_add ((b.app m).f k) (x, 0) (0, w))
      rw [map_add, h1, h2, hsp])⟩⟩

lemma sLift_trivCof_fib {A B X Y : SQChain.{u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hcof : sCof i) (hweq : sWeq i) (hfib : sFib p) : HasLiftingProperty i p := by
  obtain ⟨Z, j, r, hjw, hrf, hjr, hjlift⟩ := sFac_trivCof_fib i
  have hrw : sWeq r := sWeq_twoOutOfThree.of_precomp j r hjw (by rwa [hjr])
  have : HasLiftingProperty i r := hcof r ⟨hrf, hrw⟩
  have sq : CommSq j i r (𝟙 B) := ⟨by rw [hjr, Category.comp_id]⟩
  have : HasLiftingProperty j p := hjlift p hfib
  refine ⟨fun {t b} sq2 => ?_⟩
  have sq3 : CommSq t j p (r ≫ b) := ⟨by rw [← Category.assoc, hjr, sq2.w]⟩
  exact ⟨⟨sq.lift ≫ sq3.lift,
    by rw [← Category.assoc, sq.fac_left, sq3.fac_left],
    by rw [Category.assoc, sq3.fac_right, ← Category.assoc, sq.fac_right, Category.id_comp]⟩⟩

/-! #### Factorization CM5b in `SQChain.{u}` via countable cell attachment -/

structure CellData {E Y : SQChain.{u}} (g : E ⟶ Y) (k : ℤ) : Type u where
  n : ℕ
  z : (E.obj (op (SimplexCategory.mk n))).V (k + 1)
  y : (Y.obj (op (SimplexCategory.mk n))).V k
  hz : (E.obj (op (SimplexCategory.mk n))).d (k + 1) z = 0
  hy : (Y.obj (op (SimplexCategory.mk n))).d k y = (g.app (op (SimplexCategory.mk n))).f (k + 1) z

structure CellAt {E Y : SQChain.{u}} (g : E ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) : Type u where
  cell : CellData g k
  α : unop m ⟶ SimplexCategory.mk cell.n

abbrev CellMod {E Y : SQChain.{u}} (g : E ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) : Type u :=
  DirectSum (CellAt g m k) fun _ => ULift.{u} ℚ

def qScale {M : Type u} [AddCommGroup M] [Module ℚ M] (v : M) : ULift.{u} ℚ →ₗ[ℚ] M where
  toFun c := c.down • v
  map_add' a b := add_smul a.down b.down v
  map_smul' r a := mul_smul r a.down v

noncomputable def cellSum {E Y : SQChain.{u}} (g : E ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    {M : Type u} [AddCommGroup M] [Module ℚ M] (val : CellAt g m k → M) :
    CellMod g m k →ₗ[ℚ] M :=
  DirectSum.toModule ℚ (CellAt g m k) M fun c => qScale (val c)

lemma cellSum_lof {E Y : SQChain.{u}} (g : E ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    {M : Type u} [AddCommGroup M] [Module ℚ M] (val : CellAt g m k → M)
    (c : CellAt g m k) (q : ULift.{u} ℚ) :
    cellSum g m k val (DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c q) =
      q.down • val c :=
  dsTo_lof (M := fun _ => ULift.{u} ℚ) (N := M) (fun c' => qScale (val c')) c q

noncomputable def cellReindex {E Y : SQChain.{u}} (g : E ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (β : m₁ ⟶ m₂) (k : ℤ) : CellMod g m₁ k →ₗ[ℚ] CellMod g m₂ k :=
  DirectSum.toModule ℚ (CellAt g m₁ k) (CellMod g m₂ k) fun c =>
    DirectSum.lof ℚ (CellAt g m₂ k) (fun _ => ULift.{u} ℚ) ⟨c.cell, β.unop ≫ c.α⟩

lemma cellReindex_lof {E Y : SQChain.{u}} (g : E ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (β : m₁ ⟶ m₂) (k : ℤ) (c : CellAt g m₁ k) (q : ULift.{u} ℚ) :
    cellReindex g β k (DirectSum.lof ℚ (CellAt g m₁ k) (fun _ => ULift.{u} ℚ) c q) =
      DirectSum.lof ℚ (CellAt g m₂ k) (fun _ => ULift.{u} ℚ) ⟨c.cell, β.unop ≫ c.α⟩ q :=
  DirectSum.toModule_lof ℚ (ι := CellAt g m₁ k) (M := fun _ => ULift.{u} ℚ)
    (N := CellMod g m₂ k)
    (φ := fun c' => DirectSum.lof ℚ (CellAt g m₂ k) (fun _ => ULift.{u} ℚ)
      ⟨c'.cell, β.unop ≫ c'.α⟩) c q

noncomputable def stepObj {E Y : SQChain.{u}} (g : E ⟶ Y) : SQChain.{u} where
  obj m :=
    { V := fun k => (E.obj m).V k × CellMod g m k
      grp := fun _ => inferInstance
      mod := fun _ => inferInstance
      d := fun k =>
        { toFun := fun p =>
            ((E.obj m).d k p.1 +
              cellSum g m k (fun c => (E.map c.α.op).f (k + 1) c.cell.z) p.2, 0)
          map_add' := fun a b => Prod.ext
            (by
              let cs := cellSum g m k (fun c => (E.map c.α.op).f (k + 1) c.cell.z)
              change (E.obj m).d k (a.1 + b.1) + cs (a.2 + b.2) =
                ((E.obj m).d k a.1 + cs a.2) + ((E.obj m).d k b.1 + cs b.2)
              rw [map_add, map_add]; abel)
            (add_zero 0).symm
          map_smul' := fun r a => Prod.ext
            (by
              let cs := cellSum g m k (fun c => (E.map c.α.op).f (k + 1) c.cell.z)
              change (E.obj m).d k (r • a.1) + cs (r • a.2) =
                r • ((E.obj m).d k a.1 + cs a.2)
              rw [map_smul, map_smul, smul_add])
            (smul_zero r).symm }
      dd := fun k p => by
        refine Prod.ext ?_ rfl
        change (E.obj m).d (k + 1) ((E.obj m).d k p.1 + _) + cellSum g m (k + 1) _ 0 = 0
        rw [map_zero, add_zero, map_add, (E.obj m).dd k p.1, zero_add]
        exact ds_eq (((E.obj m).d (k + 1)).comp
          (cellSum g m k fun c => (E.map c.α.op).f (k + 1) c.cell.z)) 0
          (fun c q => by
            simp only [LinearMap.comp_apply, cellSum_lof, map_smul,
              ← (E.map c.α.op).comm (k + 1) c.cell.z, c.cell.hz, map_zero, smul_zero]
            rfl) p.2 }
  map {m₁ m₂} β :=
    { f := fun k => ((E.map β).f k).prodMap (cellReindex g β k)
      comm := fun k p => by
        refine Prod.ext ?_ (map_zero (cellReindex g β (k + 1))).symm
        let cs1 := cellSum g m₁ k (fun c => (E.map c.α.op).f (k + 1) c.cell.z)
        let cs2 := cellSum g m₂ k (fun c => (E.map c.α.op).f (k + 1) c.cell.z)
        change (E.map β).f (k + 1) ((E.obj m₁).d k p.1 + cs1 p.2) =
          (E.obj m₂).d k ((E.map β).f k p.1) + cs2 (cellReindex g β k p.2)
        rw [map_add, (E.map β).comm k p.1]
        congr 1
        exact ds_eq (((E.map β).f (k + 1)).comp cs1) (cs2.comp (cellReindex g β k))
          (fun c q => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply, cellReindex_lof,
              cellSum_lof, cellSum_lof, map_smul, op_comp, E.map_comp]
            rfl) p.2 }
  map_id m := QChainHom.ext fun k p =>
    Prod.ext (congrArg (fun h => h.f k p.1) (E.map_id m))
      (ds_eq (cellReindex g (𝟙 m) k) LinearMap.id (fun c q => by
        rw [cellReindex_lof]
        have hid : (⟨c.cell, (𝟙 m : m ⟶ m).unop ≫ c.α⟩ : CellAt g m k) = c := by cases c; simp
        rw [hid]; rfl) p.2)
  map_comp β₁ β₂ := QChainHom.ext fun k p =>
    Prod.ext (congrArg (fun h => h.f k p.1) (E.map_comp β₁ β₂))
      (ds_eq (cellReindex g (β₁ ≫ β₂) k) ((cellReindex g β₂ k).comp (cellReindex g β₁ k))
        (fun c q => by
          simp only [LinearMap.comp_apply, cellReindex_lof, unop_comp, Category.assoc]) p.2)

noncomputable def stepIncl {E Y : SQChain.{u}} (g : E ⟶ Y) : E ⟶ stepObj g where
  app m :=
    { f := fun k => LinearMap.inl ℚ ((E.obj m).V k) (CellMod g m k)
      comm := fun k x => Prod.ext (by
        change (E.obj m).d k x = (E.obj m).d k x + cellSum g m k _ 0
        rw [map_zero, add_zero]) rfl }
  naturality _ _ β := QChainHom.ext fun k _ => Prod.ext rfl (map_zero (cellReindex g β k)).symm

noncomputable def stepProj {E Y : SQChain.{u}} (g : E ⟶ Y) : stepObj g ⟶ Y where
  app m :=
    { f := fun k => ((g.app m).f k).coprod
        (cellSum g m k fun c => (Y.map c.α.op).f k c.cell.y)
      comm := fun k p => by
        change (g.app m).f (k + 1) ((E.obj m).d k p.1 +
            cellSum g m k (fun c => (E.map c.α.op).f (k + 1) c.cell.z) p.2) +
            cellSum g m (k + 1) (fun c => (Y.map c.α.op).f (k + 1) c.cell.y) 0 =
          (Y.obj m).d k ((g.app m).f k p.1 +
            cellSum g m k (fun c => (Y.map c.α.op).f k c.cell.y) p.2)
        rw [map_zero, add_zero, map_add, map_add, (g.app m).comm k p.1]
        congr 1
        exact ds_eq (((g.app m).f (k + 1)).comp (cellSum g m k _))
          (((Y.obj m).d k).comp (cellSum g m k _))
          (fun c q => by
            simp only [LinearMap.comp_apply, cellSum_lof, map_smul,
              ← (Y.map c.α.op).comm k c.cell.y, c.cell.hy]
            congr 1
            exact congrArg (fun h => h.f (k + 1) c.cell.z) (g.naturality c.α.op)) p.2 }
  naturality _ _ β := QChainHom.ext fun k p => by
    change (g.app _).f k ((E.map β).f k p.1) + _ =
      (Y.map β).f k ((g.app _).f k p.1 + _)
    have hg1 : (g.app _).f k ((E.map β).f k p.1) = (Y.map β).f k ((g.app _).f k p.1) :=
      congrArg (fun h => h.f k p.1) (g.naturality β)
    rw [map_add, hg1]
    congr 1
    exact ds_eq ((cellSum g _ k _).comp (cellReindex g β k))
      (((Y.map β).f k).comp (cellSum g _ k _))
      (fun c q => by
        simp only [LinearMap.comp_apply, cellReindex_lof, cellSum_lof, map_smul,
          op_comp, Y.map_comp]
        rfl) p.2

lemma stepIncl_proj {E Y : SQChain.{u}} (g : E ⟶ Y) : stepIncl g ≫ stepProj g = g :=
  NatTrans.ext (funext fun m => QChainHom.ext fun k x => by
    change (g.app m).f k x +
      cellSum g m k (fun c => (Y.map c.α.op).f k c.cell.y) 0 = (g.app m).f k x
    rw [map_zero, add_zero])

lemma stepIncl_hasCell {E Y : SQChain.{u}} (g : E ⟶ Y) (n : ℕ) (k : ℤ)
    (z : (E.obj (op (SimplexCategory.mk n))).V (k + 1))
    (hz : (E.obj (op (SimplexCategory.mk n))).d (k + 1) z = 0)
    (y : (Y.obj (op (SimplexCategory.mk n))).V k)
    (hy : (Y.obj (op (SimplexCategory.mk n))).d k y =
      (g.app (op (SimplexCategory.mk n))).f (k + 1) z) :
    ∃ e : ((stepObj g).obj (op (SimplexCategory.mk n))).V k,
      ((stepObj g).obj (op (SimplexCategory.mk n))).d k e =
        ((stepIncl g).app (op (SimplexCategory.mk n))).f (k + 1) z ∧
      ((stepProj g).app (op (SimplexCategory.mk n))).f k e = y := by
  let cd : CellData g k := ⟨n, z, y, hz, hy⟩
  let ca : CellAt g (op (SimplexCategory.mk n)) k := ⟨cd, 𝟙 (SimplexCategory.mk n)⟩
  let mn := op (SimplexCategory.mk n)
  let e1 : CellMod g mn k :=
    DirectSum.lof ℚ (CellAt g mn k) (fun _ => ULift.{u} ℚ) ca ⟨(1 : ℚ)⟩
  refine ⟨(0, e1), ?_, ?_⟩
  · refine Prod.ext ?_ rfl
    change (E.obj mn).d k 0 +
      cellSum g mn k (fun c => (E.map c.α.op).f (k + 1) c.cell.z) e1 = z
    rw [map_zero, zero_add, cellSum_lof]
    change (1 : ℚ) • (E.map (𝟙 mn)).f (k + 1) z = z
    rw [one_smul, E.map_id]; rfl
  · change (g.app mn).f k 0 +
      cellSum g mn k (fun c => (Y.map c.α.op).f k c.cell.y) e1 = y
    rw [map_zero, zero_add, cellSum_lof]
    change (1 : ℚ) • (Y.map (𝟙 _)).f k y = y
    rw [one_smul, Y.map_id]; rfl

lemma sCof_stepIncl {E Y : SQChain.{u}} (g : E ⟶ Y) : sCof (stepIncl g) := by
  intro A B p ⟨hpf, hpw⟩
  refine ⟨fun {t b} sq => ?_⟩
  have hcell : ∀ (k : ℤ) (cd : CellData g k),
      ∃ a : (A.obj (op (SimplexCategory.mk cd.n))).V k,
        (A.obj (op (SimplexCategory.mk cd.n))).d k a =
          (t.app (op (SimplexCategory.mk cd.n))).f (k + 1) cd.z ∧
        (p.app (op (SimplexCategory.mk cd.n))).f k a =
          (b.app (op (SimplexCategory.mk cd.n))).f k
            (0, DirectSum.lof ℚ (CellAt g (op (SimplexCategory.mk cd.n)) k)
              (fun _ => ULift.{u} ℚ) ⟨cd, 𝟙 (SimplexCategory.mk cd.n)⟩ ⟨(1 : ℚ)⟩) := by
    intro k cd
    let mn := op (SimplexCategory.mk cd.n)
    let gen : ((stepObj g).obj mn).V k :=
      (0, DirectSum.lof ℚ (CellAt g mn k) (fun _ => ULift.{u} ℚ)
        ⟨cd, 𝟙 (SimplexCategory.mk cd.n)⟩ ⟨(1 : ℚ)⟩)
    have hdgen : ((stepObj g).obj mn).d k gen = ((stepIncl g).app mn).f (k + 1) cd.z := by
      refine Prod.ext ?_ rfl
      change (E.obj mn).d k 0 +
        cellSum g mn k (fun c => (E.map c.α.op).f (k + 1) c.cell.z)
          (DirectSum.lof ℚ (CellAt g mn k) (fun _ => ULift.{u} ℚ)
            ⟨cd, 𝟙 (SimplexCategory.mk cd.n)⟩ ⟨(1 : ℚ)⟩) = cd.z
      rw [map_zero, zero_add, cellSum_lof]
      change (1 : ℚ) • (E.map (𝟙 mn)).f (k + 1) cd.z = cd.z
      rw [one_smul, E.map_id]; rfl
    apply qChain_cycle_lift (p.app mn) (hpf mn) (hpw mn) k ((t.app mn).f (k + 1) cd.z)
    · rw [← (t.app mn).comm (k + 1) cd.z, cd.hz, map_zero]
    · rw [← (b.app mn).comm k gen, hdgen]
      exact (congrArg (fun h => (h.app mn).f (k + 1) cd.z) sq.w).symm
  choose aCell haD haP using hcell
  let l : stepObj g ⟶ A :=
    { app := fun m =>
        { f := fun k => ((t.app m).f k).coprod
            (cellSum g m k fun c => (A.map c.α.op).f k (aCell k c.cell))
          comm := fun k x => by
            change (t.app m).f (k + 1) ((E.obj m).d k x.1 +
                cellSum g m k (fun c => (E.map c.α.op).f (k + 1) c.cell.z) x.2) +
                cellSum g m (k + 1) (fun c => (A.map c.α.op).f (k + 1) (aCell (k + 1) c.cell)) 0 =
              (A.obj m).d k ((t.app m).f k x.1 +
                cellSum g m k (fun c => (A.map c.α.op).f k (aCell k c.cell)) x.2)
            rw [map_zero, add_zero, map_add, map_add, (t.app m).comm k x.1]
            congr 1
            exact ds_eq (((t.app m).f (k + 1)).comp (cellSum g m k _))
              (((A.obj m).d k).comp (cellSum g m k fun c => (A.map c.α.op).f k (aCell k c.cell)))
              (fun c q => by
                simp only [LinearMap.comp_apply, cellSum_lof, map_smul,
                  ← (A.map c.α.op).comm k (aCell k c.cell), haD k c.cell]
                congr 1
                exact congrArg (fun h => h.f (k + 1) c.cell.z) (t.naturality c.α.op)) x.2 }
      naturality := fun _ _ β => QChainHom.ext fun k x => by
        change (t.app _).f k ((E.map β).f k x.1) + _ =
          (A.map β).f k ((t.app _).f k x.1 + _)
        have ht1 : (t.app _).f k ((E.map β).f k x.1) = (A.map β).f k ((t.app _).f k x.1) :=
          congrArg (fun h => h.f k x.1) (t.naturality β)
        rw [map_add, ht1]
        congr 1
        exact ds_eq ((cellSum g _ k fun c => (A.map c.α.op).f k (aCell k c.cell)).comp
            (cellReindex g β k))
          (((A.map β).f k).comp (cellSum g _ k fun c => (A.map c.α.op).f k (aCell k c.cell)))
          (fun c q => by
            simp only [LinearMap.comp_apply, cellReindex_lof, cellSum_lof, map_smul,
              op_comp, A.map_comp]
            rfl) x.2 }
  refine ⟨⟨l,
    NatTrans.ext (funext fun m => QChainHom.ext fun k x => by
      change (t.app m).f k x +
        cellSum g m k (fun c => (A.map c.α.op).f k (aCell k c.cell)) 0 = (t.app m).f k x
      rw [map_zero, add_zero]),
    NatTrans.ext (funext fun m => QChainHom.ext fun k x => ?_)⟩⟩
  change (p.app m).f k ((t.app m).f k x.1 +
    cellSum g m k (fun c => (A.map c.α.op).f k (aCell k c.cell)) x.2) =
    (b.app m).f k (x.1, x.2)
  have hsplit : (b.app m).f k (x.1, x.2) = (b.app m).f k (x.1, 0) + (b.app m).f k (0, x.2) := by
    exact (congrArg ((b.app m).f k) (Prod.ext (add_zero x.1).symm (zero_add x.2).symm)).trans
      (map_add ((b.app m).f k) (x.1, 0) (0, x.2))
  have hsq1 : (p.app m).f k ((t.app m).f k x.1) = (b.app m).f k (x.1, 0) :=
    congrArg (fun h => (h.app m).f k x.1) sq.w
  rw [map_add, hsplit, hsq1]
  congr 1
  refine DirectSum.induction_on x.2
    (by rw [map_zero, map_zero]; exact (map_zero ((b.app m).f k)).symm)
    (fun c q => ?_)
    (fun u v hu hv => by
      have hpeq : ((0 : (E.obj m).V k), u + v) = ((0 : (E.obj m).V k), u) + (0, v) :=
        Prod.ext (add_zero (0 : (E.obj m).V k)).symm rfl
      have hbadd : (b.app m).f k (0, u + v) = (b.app m).f k (0, u) + (b.app m).f k (0, v) :=
        (congrArg ((b.app m).f k) hpeq).trans (map_add ((b.app m).f k) (0, u) (0, v))
      rw [map_add, map_add, hbadd, hu, hv])
  change (p.app m).f k ((cellSum g m k fun c' => (A.map c'.α.op).f k (aCell k c'.cell))
      (DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c q)) =
    (b.app m).f k (0, DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c q)
  rw [cellSum_lof]
  change (p.app m).f k (q.down • (A.map c.α.op).f k (aCell k c.cell)) =
    (b.app m).f k (0, DirectSum.lof ℚ _ _ c q)
  have hq1 : (0, DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c q) =
      q.down • ((0 : (E.obj m).V k),
        DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c ⟨1⟩) := by
    refine Prod.ext (smul_zero q.down).symm ?_
    change DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c q =
      q.down • DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c ⟨(1 : ℚ)⟩
    rw [← map_smul]
    exact congrArg (DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c)
      (ULift.ext _ _ (mul_one q.down).symm)
  have hbsm : (b.app m).f k (q.down • ((0 : (E.obj m).V k),
        DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c ⟨1⟩)) =
      q.down • (b.app m).f k (0, DirectSum.lof ℚ (CellAt g m k) (fun _ => ULift.{u} ℚ) c ⟨1⟩) :=
    map_smul ((b.app m).f k) q.down _
  rw [map_smul, hq1, hbsm]
  congr 1
  change (A.map c.α.op ≫ p.app m).f k (aCell k c.cell) = _
  rw [p.naturality c.α.op]
  change (Y.map c.α.op |> fun _ => (B.map c.α.op).f k ((p.app _).f k (aCell k c.cell))) = _
  rw [haP k c.cell]
  have hnat := congrArg (fun h => h.f k
    ((0 : (E.obj (op (SimplexCategory.mk c.cell.n))).V k),
      DirectSum.lof ℚ (CellAt g (op (SimplexCategory.mk c.cell.n)) k) (fun _ => ULift.{u} ℚ)
        ⟨c.cell, 𝟙 (SimplexCategory.mk c.cell.n)⟩ ⟨(1 : ℚ)⟩))
    (b.naturality c.α.op)
  refine hnat.symm.trans ?_
  change (b.app m).f k ((E.map c.α.op).f k 0,
    cellReindex g c.α.op k (DirectSum.lof ℚ (CellAt g (op (SimplexCategory.mk c.cell.n)) k)
      (fun _ => ULift.{u} ℚ) ⟨c.cell, 𝟙 (SimplexCategory.mk c.cell.n)⟩ ⟨(1 : ℚ)⟩)) = _
  rw [map_zero, cellReindex_lof]
  cases m with | op am =>
    cases c with | mk cd α =>
      have hα : (α.op).unop ≫ 𝟙 (SimplexCategory.mk cd.n) = α := Category.comp_id α
      dsimp only
      rw [hα]

noncomputable def soaSeq {X Y : SQChain.{u}} (f : X ⟶ Y) :
    ℕ → Σ E : SQChain.{u}, E ⟶ Y
  | 0 => ⟨X, f⟩
  | r + 1 => ⟨stepObj (soaSeq f r).2, stepProj (soaSeq f r).2⟩

noncomputable def soaStep {X Y : SQChain.{u}} (f : X ⟶ Y) (r : ℕ) :
    (soaSeq f r).1 ⟶ (soaSeq f (r + 1)).1 :=
  stepIncl (soaSeq f r).2

noncomputable def soaTrans {X Y : SQChain.{u}} (f : X ⟶ Y) :
    ∀ {r s : ℕ}, r ≤ s → ((soaSeq f r).1 ⟶ (soaSeq f s).1)
  | r, 0, h => by
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
    exact 𝟙 _
  | r, s + 1, h =>
    if hrs : r = s + 1 then
      eqToHom (by rw [hrs])
    else
      soaTrans f (Nat.le_of_lt_succ (lt_of_le_of_ne h hrs)) ≫ soaStep f s

lemma soaTrans_self {X Y : SQChain.{u}} (f : X ⟶ Y) (r : ℕ) :
    soaTrans f (le_refl r) = 𝟙 (soaSeq f r).1 := by
  cases r with
  | zero => rfl
  | succ s => simp [soaTrans]

lemma soaTrans_succ {X Y : SQChain.{u}} (f : X ⟶ Y) {r s : ℕ} (h : r ≤ s) :
    soaTrans f (Nat.le_succ_of_le h) = soaTrans f h ≫ soaStep f s := by
  have hne : r ≠ s + 1 := by omega
  simp [soaTrans, hne]

lemma soaTrans_comp {X Y : SQChain.{u}} (f : X ⟶ Y) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    soaTrans f h1 ≫ soaTrans f h2 = soaTrans f (le_trans h1 h2) := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero h2
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h1
    exact Category.id_comp _
  | succ s ih =>
    by_cases hbs : b = s + 1
    · subst hbs
      rw [soaTrans_self, Category.comp_id]
    · have hbs' : b ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hbs)
      rw [soaTrans_succ f hbs', soaTrans_succ f (le_trans h1 hbs'), ← Category.assoc, ih hbs']

lemma soaTrans_proj {X Y : SQChain.{u}} (f : X ⟶ Y) {a b : ℕ} (h : a ≤ b) :
    soaTrans f h ≫ (soaSeq f b).2 = (soaSeq f a).2 := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    exact Category.id_comp _
  | succ s ih =>
    by_cases has : a = s + 1
    · subst has; rw [soaTrans_self, Category.id_comp]
    · have has' : a ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne h has)
      rw [soaTrans_succ f has', Category.assoc]
      exact (congrArg (soaTrans f has' ≫ ·) (stepIncl_proj (soaSeq f s).2)).trans (ih has')

/-! #### Explicit directed colimit of `soaSeq f` in `SQChain.{u}` -/

noncomputable def dirSub {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) :
    Submodule ℚ (DirectSum (ULift.{u} ℕ) fun r => ((soaSeq f r.down).1.obj m).V k) :=
  Submodule.span ℚ
    {w | ∃ (r : ℕ) (x : ((soaSeq f r).1.obj m).V k),
      w = DirectSum.lof ℚ (ULift.{u} ℕ) (fun i => ((soaSeq f i.down).1.obj m).V k) ⟨r⟩ x -
        DirectSum.lof ℚ (ULift.{u} ℕ) (fun i => ((soaSeq f i.down).1.obj m).V k) ⟨r + 1⟩
          (((soaStep f r).app m).f k x)}

noncomputable def dirIn {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) (r : ℕ) :
    ((soaSeq f r).1.obj m).V k →ₗ[ℚ]
      (DirectSum (ULift.{u} ℕ) fun i => ((soaSeq f i.down).1.obj m).V k) ⧸ dirSub f m k :=
  (dirSub f m k).mkQ.comp
    (DirectSum.lof ℚ (ULift.{u} ℕ) (fun i => ((soaSeq f i.down).1.obj m).V k) ⟨r⟩)

lemma dirIn_step {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) (r : ℕ)
    (x : ((soaSeq f r).1.obj m).V k) :
    dirIn f m k (r + 1) (((soaStep f r).app m).f k x) = dirIn f m k r x := by
  symm
  exact (Submodule.Quotient.eq (dirSub f m k)).mpr (Submodule.subset_span ⟨r, x, rfl⟩)

lemma dirIn_trans {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    {a b : ℕ} (h : a ≤ b) (x : ((soaSeq f a).1.obj m).V k) :
    dirIn f m k b (((soaTrans f h).app m).f k x) = dirIn f m k a x := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h
    rw [soaTrans_self]; rfl
  | succ s ih =>
    by_cases has : a = s + 1
    · subst has; rw [soaTrans_self]; rfl
    · have has' : a ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne h has)
      rw [soaTrans_succ f has']
      exact (dirIn_step f m k s _).trans (ih has')

lemma dir_surj {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    (q : (DirectSum (ULift.{u} ℕ) fun i => ((soaSeq f i.down).1.obj m).V k) ⧸ dirSub f m k) :
    ∃ (r : ℕ) (x : ((soaSeq f r).1.obj m).V k), dirIn f m k r x = q := by
  refine Submodule.Quotient.induction_on _ q fun w => ?_
  refine DirectSum.induction_on w ⟨0, 0, map_zero _⟩ (fun i x => ⟨i.down, x, rfl⟩) ?_
  rintro a b ⟨r₁, x₁, hx₁⟩ ⟨r₂, x₂, hx₂⟩
  change ∃ r x, dirIn f m k r x = Submodule.Quotient.mk a + Submodule.Quotient.mk b
  rw [← hx₁, ← hx₂]
  refine ⟨max r₁ r₂,
    ((soaTrans f (le_max_left r₁ r₂)).app m).f k x₁ +
      ((soaTrans f (le_max_right r₁ r₂)).app m).f k x₂, ?_⟩
  rw [map_add, dirIn_trans, dirIn_trans]

lemma dirIn_eq_zero {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    (r : ℕ) (x : ((soaSeq f r).1.obj m).V k) (hq : dirIn f m k r x = 0) :
    ∃ (N : ℕ) (hr : r ≤ N), ((soaTrans f hr).app m).f k x = 0 := by
  let Fam (i : ULift.{u} ℕ) := ((soaSeq f i.down).1.obj m).V k
  let ev (N : ℕ) : DirectSum (ULift.{u} ℕ) Fam →ₗ[ℚ] ((soaSeq f N).1.obj m).V k :=
    DirectSum.toModule ℚ (ULift.{u} ℕ) (((soaSeq f N).1.obj m).V k) fun i =>
      if hi : i.down ≤ N then ((soaTrans f hi).app m).f k else 0
  have hev_lof : ∀ (N : ℕ) (i : ULift.{u} ℕ) (v : Fam i),
      ev N (DirectSum.lof ℚ (ULift.{u} ℕ) Fam i v) =
        if hi : i.down ≤ N then ((soaTrans f hi).app m).f k v else 0 := fun N i v => by
    have h0 := dsTo_lof (M := Fam) (N := ((soaSeq f N).1.obj m).V k)
      (fun j => if hj : j.down ≤ N then ((soaTrans f hj).app m).f k else 0) i v
    refine h0.trans ?_
    by_cases hi : i.down ≤ N
    · rw [dif_pos hi, dif_pos hi]
    · rw [dif_neg hi, dif_neg hi]; rfl
  let bnd (N : ℕ) : Submodule ℚ (DirectSum (ULift.{u} ℕ) Fam) :=
    { carrier := fun u => ∀ i : ULift.{u} ℕ, u i ≠ 0 → i.down ≤ N
      zero_mem' := fun _ h => absurd rfl h
      add_mem' := fun {a b} ha hb i h => by
        by_cases hai : a i = 0
        · exact hb i fun hbi => h (by change a i + b i = 0; rw [hai, hbi, add_zero])
        · exact ha i hai
      smul_mem' := fun c {a} ha i h =>
        ha i fun hai => h (by change c • a i = 0; rw [hai, smul_zero]) }
  have hbnd_lof : ∀ (t N : ℕ), t ≤ N → ∀ v : Fam ⟨t⟩,
      DirectSum.lof ℚ (ULift.{u} ℕ) Fam ⟨t⟩ v ∈ bnd N := fun t N ht v i hi => by
    by_cases hit : i = ⟨t⟩
    · subst hit; exact ht
    · exact absurd (DirectSum.of_eq_of_ne (β := Fam) ⟨t⟩ i v hit) hi
  let trunc (N : ℕ) : DirectSum (ULift.{u} ℕ) Fam →ₗ[ℚ] DirectSum (ULift.{u} ℕ) Fam :=
    DirectSum.toModule ℚ (ULift.{u} ℕ) (DirectSum (ULift.{u} ℕ) Fam) fun i =>
      if i.down ≤ N then DirectSum.lof ℚ (ULift.{u} ℕ) Fam i else 0
  have htrunc_eq : ∀ (N : ℕ) (u : DirectSum (ULift.{u} ℕ) Fam), u ∈ bnd N → trunc N u = u := by
    intro N u hu
    have hcomp : ∀ i : ULift.{u} ℕ, (trunc N u) i = if i.down ≤ N then u i else 0 := fun i => by
      have hds := ds_eq ((DirectSum.component ℚ (ULift.{u} ℕ) Fam i).comp (trunc N))
        (if i.down ≤ N then DirectSum.component ℚ (ULift.{u} ℕ) Fam i else 0)
        (fun j v => by
          change (trunc N (DirectSum.lof ℚ (ULift.{u} ℕ) Fam j v)) i =
            (if i.down ≤ N then DirectSum.component ℚ (ULift.{u} ℕ) Fam i else 0)
              (DirectSum.lof ℚ (ULift.{u} ℕ) Fam j v)
          rw [show trunc N (DirectSum.lof ℚ (ULift.{u} ℕ) Fam j v) =
            (if j.down ≤ N then DirectSum.lof ℚ (ULift.{u} ℕ) Fam j else 0) v from
            dsTo_lof (M := Fam) (N := DirectSum (ULift.{u} ℕ) Fam)
              (fun l => if l.down ≤ N then DirectSum.lof ℚ (ULift.{u} ℕ) Fam l else 0) j v]
          by_cases hji : j = i
          · subst hji
            by_cases hjN : j.down ≤ N
            · rw [if_pos hjN, if_pos hjN]; rfl
            · rw [if_neg hjN, if_neg hjN]; rfl
          · have h0 : (DirectSum.lof ℚ (ULift.{u} ℕ) Fam j v) i = 0 :=
              DirectSum.of_eq_of_ne (β := Fam) j i v (fun h => hji h.symm)
            by_cases hjN : j.down ≤ N <;> by_cases hiN : i.down ≤ N
            · rw [if_pos hjN, if_pos hiN]; rfl
            · rw [if_pos hjN, if_neg hiN]; exact h0
            · rw [if_neg hjN, if_pos hiN]; exact h0.symm
            · rw [if_neg hjN, if_neg hiN]; rfl) u
      refine hds.trans ?_
      by_cases hiN : i.down ≤ N
      · rw [if_pos hiN, if_pos hiN]; rfl
      · rw [if_neg hiN, if_neg hiN]; rfl
    refine DFinsupp.ext fun i => ?_
    rw [hcomp i]
    by_cases hui : u i = 0
    · rw [hui]; split_ifs <;> rfl
    · exact if_pos (hu i hui)
  have hev_mono : ∀ {N M : ℕ} (hNM : N ≤ M) (u : DirectSum (ULift.{u} ℕ) Fam),
      u ∈ bnd N → ev M u = ((soaTrans f hNM).app m).f k (ev N u) := fun {N M} hNM u hu => by
    rw [← htrunc_eq N u hu]
    exact ds_eq ((ev M).comp (trunc N))
      ((((soaTrans f hNM).app m).f k).comp ((ev N).comp (trunc N)))
      (fun i v => by
        simp only [LinearMap.comp_apply]
        rw [show trunc N (DirectSum.lof ℚ (ULift.{u} ℕ) Fam i v) =
          (if i.down ≤ N then DirectSum.lof ℚ (ULift.{u} ℕ) Fam i else 0) v from
          dsTo_lof (M := Fam) (N := DirectSum (ULift.{u} ℕ) Fam)
            (fun l => if l.down ≤ N then DirectSum.lof ℚ (ULift.{u} ℕ) Fam l else 0) i v]
        by_cases hiN : i.down ≤ N
        · rw [if_pos hiN, hev_lof, hev_lof, dif_pos (le_trans hiN hNM), dif_pos hiN]
          exact (congrArg (fun h => (h.app m).f k v) (soaTrans_comp f hiN hNM)).symm
        · rw [if_neg hiN, LinearMap.zero_apply, map_zero, map_zero, map_zero]) u
  let zeroAt : Submodule ℚ (DirectSum (ULift.{u} ℕ) Fam) :=
    { carrier := fun u => ∃ N : ℕ, u ∈ bnd N ∧ ev N u = 0
      zero_mem' := ⟨0, (bnd 0).zero_mem, map_zero _⟩
      add_mem' := fun {a b} ⟨Na, hba, ha⟩ ⟨Nb, hbb, hb⟩ =>
        ⟨max Na Nb,
          (bnd (max Na Nb)).add_mem
            (fun i hi => le_trans (hba i hi) (le_max_left Na Nb))
            (fun i hi => le_trans (hbb i hi) (le_max_right Na Nb)),
          by rw [map_add, hev_mono (le_max_left Na Nb) a hba, ha, map_zero,
               hev_mono (le_max_right Na Nb) b hbb, hb, map_zero, add_zero]⟩
      smul_mem' := fun c {a} ⟨Na, hba, ha⟩ =>
        ⟨Na, (bnd Na).smul_mem c hba, by rw [map_smul, ha, smul_zero]⟩ }
  have hle : dirSub f m k ≤ zeroAt := Submodule.span_le.mpr fun _ ⟨t, y, hw⟩ => by
    rw [hw]
    refine ⟨t + 1, (bnd (t + 1)).sub_mem (hbnd_lof t (t + 1) (Nat.le_succ t) y)
      (hbnd_lof (t + 1) (t + 1) (le_refl (t + 1)) _), ?_⟩
    rw [map_sub, hev_lof, hev_lof, dif_pos (Nat.le_succ t), dif_pos (le_refl (t + 1)),
      soaTrans_succ f (le_refl t), soaTrans_self, soaTrans_self]
    exact sub_self (((soaStep f t).app m).f k y)
  obtain ⟨N, hN, hsum⟩ := hle ((Submodule.Quotient.mk_eq_zero (dirSub f m k)).mp hq)
  refine ⟨max r N, le_max_left r N, ?_⟩
  have hm := hev_mono (le_max_right r N) (DirectSum.lof ℚ (ULift.{u} ℕ) Fam ⟨r⟩ x) hN
  rw [hsum, map_zero, hev_lof, dif_pos (le_max_left r N)] at hm
  exact hm

noncomputable def dirLift {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (φ : ∀ r : ℕ, ((soaSeq f r).1.obj m).V k →ₗ[ℚ] M)
    (hφ : ∀ (r : ℕ) (x : ((soaSeq f r).1.obj m).V k),
      φ (r + 1) (((soaStep f r).app m).f k x) = φ r x) :
    ((DirectSum (ULift.{u} ℕ) fun i => ((soaSeq f i.down).1.obj m).V k) ⧸ dirSub f m k) →ₗ[ℚ] M :=
  (dirSub f m k).liftQ
    (DirectSum.toModule ℚ (ULift.{u} ℕ) M fun i => φ i.down)
    (Submodule.span_le.mpr fun w ⟨r, x, hw⟩ => by
      change DirectSum.toModule ℚ (ULift.{u} ℕ) M (fun i => φ i.down) w = 0
      rw [hw, map_sub,
        dsTo_lof (M := fun i : ULift.{u} ℕ => ((soaSeq f i.down).1.obj m).V k) (N := M)
          (fun i => φ i.down) ⟨r⟩ x,
        dsTo_lof (M := fun i : ULift.{u} ℕ => ((soaSeq f i.down).1.obj m).V k) (N := M)
          (fun i => φ i.down) ⟨r + 1⟩ _,
        hφ r x, sub_self])

lemma dirLift_in {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    {M : Type u} [AddCommGroup M] [Module ℚ M]
    (φ : ∀ r : ℕ, ((soaSeq f r).1.obj m).V k →ₗ[ℚ] M)
    (hφ : ∀ (r : ℕ) (x : ((soaSeq f r).1.obj m).V k),
      φ (r + 1) (((soaStep f r).app m).f k x) = φ r x)
    (r : ℕ) (x : ((soaSeq f r).1.obj m).V k) :
    dirLift f m k φ hφ (dirIn f m k r x) = φ r x :=
  dsTo_lof (M := fun i : ULift.{u} ℕ => ((soaSeq f i.down).1.obj m).V k) (N := M)
    (fun i => φ i.down) ⟨r⟩ x

abbrev DirQuot {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) : Type u :=
  (DirectSum (ULift.{u} ℕ) fun i => ((soaSeq f i.down).1.obj m).V k) ⧸ dirSub f m k

noncomputable def soaColimDiff {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ) :
    DirQuot f m k →ₗ[ℚ] DirQuot f m (k + 1) :=
  dirLift f m k
    (fun r => (dirIn f m (k + 1) r).comp (((soaSeq f r).1.obj m).d k))
    (fun r x => by
      change dirIn f m (k + 1) (r + 1)
          (((soaSeq f (r + 1)).1.obj m).d k (((soaStep f r).app m).f k x)) =
        dirIn f m (k + 1) r (((soaSeq f r).1.obj m).d k x)
      rw [← ((soaStep f r).app m).comm k x, dirIn_step])

lemma soaColimDiff_in {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) (k : ℤ)
    (r : ℕ) (x : ((soaSeq f r).1.obj m).V k) :
    soaColimDiff f m k (dirIn f m k r x) = dirIn f m (k + 1) r (((soaSeq f r).1.obj m).d k x) :=
  dirLift_in f m k _ _ r x

noncomputable def soaColimMapLin {X Y : SQChain.{u}} (f : X ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (β : m₁ ⟶ m₂) (k : ℤ) : DirQuot f m₁ k →ₗ[ℚ] DirQuot f m₂ k :=
  dirLift f m₁ k
    (fun r => (dirIn f m₂ k r).comp (((soaSeq f r).1.map β).f k))
    (fun r x => by
      change dirIn f m₂ k (r + 1)
          (((soaSeq f (r + 1)).1.map β).f k (((soaStep f r).app m₁).f k x)) =
        dirIn f m₂ k r (((soaSeq f r).1.map β).f k x)
      have hnat : ((soaStep f r).app m₂).f k (((soaSeq f r).1.map β).f k x) =
          ((soaSeq f (r + 1)).1.map β).f k (((soaStep f r).app m₁).f k x) :=
        congrArg (fun h => h.f k x) ((soaStep f r).naturality β)
      rw [← hnat, dirIn_step])

lemma soaColimMapLin_in {X Y : SQChain.{u}} (f : X ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (β : m₁ ⟶ m₂) (k : ℤ) (r : ℕ) (x : ((soaSeq f r).1.obj m₁).V k) :
    soaColimMapLin f β k (dirIn f m₁ k r x) =
      dirIn f m₂ k r (((soaSeq f r).1.map β).f k x) :=
  dirLift_in f m₁ k _ _ r x

noncomputable def soaColimObj {X Y : SQChain.{u}} (f : X ⟶ Y) (m : SimplexCategoryᵒᵖ) :
    QChain.{u} where
  V k := DirQuot f m k
  grp k := Submodule.Quotient.addCommGroup (dirSub f m k)
  mod k := Submodule.Quotient.module (dirSub f m k)
  d k := soaColimDiff f m k
  dd k q := by
    obtain ⟨r, x, rfl⟩ := dir_surj f m k q
    rw [soaColimDiff_in, soaColimDiff_in, ((soaSeq f r).1.obj m).dd k x, map_zero]

noncomputable def soaColimMap {X Y : SQChain.{u}} (f : X ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ}
    (β : m₁ ⟶ m₂) : soaColimObj f m₁ ⟶ soaColimObj f m₂ where
  f k := soaColimMapLin f β k
  comm k q := by
    obtain ⟨r, x, rfl⟩ := dir_surj f m₁ k q
    change soaColimMapLin f β (k + 1) (soaColimDiff f m₁ k (dirIn f m₁ k r x)) =
      soaColimDiff f m₂ k (soaColimMapLin f β k (dirIn f m₁ k r x))
    rw [soaColimDiff_in, soaColimMapLin_in, soaColimMapLin_in, soaColimDiff_in,
      ((soaSeq f r).1.map β).comm k x]

noncomputable def soaColim {X Y : SQChain.{u}} (f : X ⟶ Y) : SQChain.{u} where
  obj m := soaColimObj f m
  map β := soaColimMap f β
  map_id m := QChainHom.ext fun k q => by
    obtain ⟨r, x, rfl⟩ := dir_surj f m k q
    change soaColimMapLin f (𝟙 m) k (dirIn f m k r x) = dirIn f m k r x
    have hid : ((soaSeq f r).1.map (𝟙 m)).f k x = x :=
      congrArg (fun h => h.f k x) ((soaSeq f r).1.map_id m)
    rw [soaColimMapLin_in, hid]
  map_comp {m₁ m₂ m₃} β₁ β₂ := QChainHom.ext fun k q => by
    obtain ⟨r, x, rfl⟩ := dir_surj f m₁ k q
    have h1 : soaColimMapLin f (β₁ ≫ β₂) k (dirIn f m₁ k r x) =
        dirIn f m₃ k r (((soaSeq f r).1.map (β₁ ≫ β₂)).f k x) :=
      soaColimMapLin_in f (β₁ ≫ β₂) k r x
    have h2 : soaColimMapLin f β₁ k (dirIn f m₁ k r x) =
        dirIn f m₂ k r (((soaSeq f r).1.map β₁).f k x) :=
      soaColimMapLin_in f β₁ k r x
    have h3 : soaColimMapLin f β₂ k (dirIn f m₂ k r (((soaSeq f r).1.map β₁).f k x)) =
        dirIn f m₃ k r (((soaSeq f r).1.map β₂).f k (((soaSeq f r).1.map β₁).f k x)) :=
      soaColimMapLin_in f β₂ k r (((soaSeq f r).1.map β₁).f k x)
    have hcp : ((soaSeq f r).1.map (β₁ ≫ β₂)).f k x =
        ((soaSeq f r).1.map β₂).f k (((soaSeq f r).1.map β₁).f k x) :=
      congrArg (fun h => h.f k x) ((soaSeq f r).1.map_comp β₁ β₂)
    change soaColimMapLin f (β₁ ≫ β₂) k (dirIn f m₁ k r x) =
      soaColimMapLin f β₂ k (soaColimMapLin f β₁ k (dirIn f m₁ k r x))
    rw [h1, h2, h3, hcp]

noncomputable def soaLeg {X Y : SQChain.{u}} (f : X ⟶ Y) (r : ℕ) :
    (soaSeq f r).1 ⟶ soaColim f where
  app m :=
    { f := fun k => dirIn f m k r
      comm := fun k x => (soaColimDiff_in f m k r x).symm }
  naturality _ _ β := QChainHom.ext fun k x => (soaColimMapLin_in f β k r x).symm

lemma soaStep_leg {X Y : SQChain.{u}} (f : X ⟶ Y) (r : ℕ) :
    soaStep f r ≫ soaLeg f (r + 1) = soaLeg f r :=
  NatTrans.ext (funext fun m => QChainHom.ext fun k x => dirIn_step f m k r x)

noncomputable def soaDescLin {X Y W : SQChain.{u}} (f : X ⟶ Y)
    (γ : ∀ r : ℕ, (soaSeq f r).1 ⟶ W)
    (hγ : ∀ r : ℕ, soaStep f r ≫ γ (r + 1) = γ r)
    (m : SimplexCategoryᵒᵖ) (k : ℤ) : DirQuot f m k →ₗ[ℚ] (W.obj m).V k :=
  dirLift f m k (fun r => ((γ r).app m).f k)
    (fun r x => congrArg (fun h => (h.app m).f k x) (hγ r))

lemma soaDescLin_in {X Y W : SQChain.{u}} (f : X ⟶ Y)
    (γ : ∀ r : ℕ, (soaSeq f r).1 ⟶ W)
    (hγ : ∀ r : ℕ, soaStep f r ≫ γ (r + 1) = γ r)
    (m : SimplexCategoryᵒᵖ) (k : ℤ) (r : ℕ) (x : ((soaSeq f r).1.obj m).V k) :
    soaDescLin f γ hγ m k (dirIn f m k r x) = ((γ r).app m).f k x :=
  dirLift_in f m k _ _ r x

noncomputable def soaDesc {X Y W : SQChain.{u}} (f : X ⟶ Y)
    (γ : ∀ r : ℕ, (soaSeq f r).1 ⟶ W)
    (hγ : ∀ r : ℕ, soaStep f r ≫ γ (r + 1) = γ r) : soaColim f ⟶ W where
  app m :=
    { f := fun k => soaDescLin f γ hγ m k
      comm := fun k q => by
        obtain ⟨r, x, rfl⟩ := dir_surj f m k q
        change soaDescLin f γ hγ m (k + 1) (soaColimDiff f m k (dirIn f m k r x)) =
          (W.obj m).d k (soaDescLin f γ hγ m k (dirIn f m k r x))
        rw [soaColimDiff_in, soaDescLin_in, soaDescLin_in, ((γ r).app m).comm k x] }
  naturality {m₁ m₂} β := QChainHom.ext fun k q => by
    obtain ⟨r, x, rfl⟩ := dir_surj f m₁ k q
    change soaDescLin f γ hγ m₂ k (soaColimMapLin f β k (dirIn f m₁ k r x)) =
      (W.map β).f k (soaDescLin f γ hγ m₁ k (dirIn f m₁ k r x))
    rw [soaColimMapLin_in, soaDescLin_in, soaDescLin_in]
    exact congrArg (fun h => h.f k x) ((γ r).naturality β)

lemma soaDesc_in {X Y W : SQChain.{u}} (f : X ⟶ Y)
    (γ : ∀ r : ℕ, (soaSeq f r).1 ⟶ W)
    (hγ : ∀ r : ℕ, soaStep f r ≫ γ (r + 1) = γ r)
    (m : SimplexCategoryᵒᵖ) (k : ℤ) (r : ℕ) (x : ((soaSeq f r).1.obj m).V k) :
    ((soaDesc f γ hγ).app m).f k (dirIn f m k r x) = ((γ r).app m).f k x :=
  soaDescLin_in f γ hγ m k r x

noncomputable def soaI {X Y : SQChain.{u}} (f : X ⟶ Y) : X ⟶ soaColim f :=
  soaLeg f 0

noncomputable def soaP {X Y : SQChain.{u}} (f : X ⟶ Y) : soaColim f ⟶ Y :=
  soaDesc f (fun r => (soaSeq f r).2) (fun r => stepIncl_proj (soaSeq f r).2)

lemma soaI_comp_P {X Y : SQChain.{u}} (f : X ⟶ Y) : soaI f ≫ soaP f = f :=
  NatTrans.ext (funext fun m => QChainHom.ext fun k x =>
    soaDesc_in f (fun r => (soaSeq f r).2) (fun r => stepIncl_proj (soaSeq f r).2) m k 0 x)

lemma sCof_soaI {X Y : SQChain.{u}} (f : X ⟶ Y) : sCof (soaI f) := by
  intro A B p hp
  refine ⟨fun {t b} sq => ?_⟩
  let stepLift : ∀ (r : ℕ)
      (cur : {tr : (soaSeq f r).1 ⟶ A // tr ≫ p = soaLeg f r ≫ b}),
      {tr' : (soaSeq f (r + 1)).1 ⟶ A //
        soaStep f r ≫ tr' = cur.1 ∧ tr' ≫ p = soaLeg f (r + 1) ≫ b} := fun r cur => by
    have : HasLiftingProperty (soaStep f r) p := sCof_stepIncl (soaSeq f r).2 p hp
    have sqr : CommSq cur.1 (soaStep f r) p (soaLeg f (r + 1) ≫ b) :=
      ⟨by rw [cur.2, ← Category.assoc, soaStep_leg]⟩
    exact ⟨sqr.lift, sqr.fac_left, sqr.fac_right⟩
  let seq : ∀ r : ℕ, {tr : (soaSeq f r).1 ⟶ A // tr ≫ p = soaLeg f r ≫ b} :=
    Nat.rec ⟨t, sq.w⟩ fun r cur => ⟨(stepLift r cur).1, (stepLift r cur).2.2⟩
  have hcompat : ∀ r : ℕ, soaStep f r ≫ (seq (r + 1)).1 = (seq r).1 :=
    fun r => (stepLift r (seq r)).2.1
  refine ⟨⟨soaDesc f (fun r => (seq r).1) hcompat,
    NatTrans.ext (funext fun m => QChainHom.ext fun k x =>
      soaDesc_in f (fun r => (seq r).1) hcompat m k 0 x),
    NatTrans.ext (funext fun m => QChainHom.ext fun k q => ?_)⟩⟩
  obtain ⟨r, x, rfl⟩ := dir_surj f m k q
  change (p.app m).f k (((soaDesc f (fun r => (seq r).1) hcompat).app m).f k
    (dirIn f m k r x)) = (b.app m).f k (dirIn f m k r x)
  rw [soaDesc_in]
  exact congrArg (fun h => (h.app m).f k x) (seq r).2

lemma sTrivFib_soaP {X Y : SQChain.{u}} (f : X ⟶ Y) : sTrivFib (soaP f) := by
  have hmk : ∀ n : ℕ, qFib ((soaP f).app (op (SimplexCategory.mk n))) ∧
      qWeq ((soaP f).app (op (SimplexCategory.mk n))) := by
    intro n
    let mn := op (SimplexCategory.mk n)
    have hcycle : ∀ (k : ℤ) (y : (Y.obj mn).V k), (Y.obj mn).d k y = 0 →
        ∃ e1 : ((soaSeq f 1).1.obj mn).V k,
          ((soaSeq f 1).1.obj mn).d k e1 = 0 ∧ ((soaSeq f 1).2.app mn).f k e1 = y := by
      intro k y hdy
      obtain ⟨e1, hde1, hpe1⟩ := stepIncl_hasCell (soaSeq f 0).2 n k 0 (map_zero _) y
        (by rw [hdy, map_zero])
      rw [map_zero] at hde1
      exact ⟨e1, hde1, hpe1⟩
    refine ⟨fun k y => ?_, fun k => ⟨?_, ?_⟩⟩
    · obtain ⟨e1, hde1, hpe1⟩ := hcycle (k + 1) ((Y.obj mn).d k y) ((Y.obj mn).dd k y)
      obtain ⟨e2, _, hpe2⟩ := stepIncl_hasCell (soaSeq f 1).2 n k e1 hde1 y hpe1.symm
      exact ⟨dirIn f mn k 2 e2, (soaDesc_in f _ _ mn k 2 e2).trans hpe2⟩
    · intro q hdq ⟨y', hy'⟩
      obtain ⟨r, x, rfl⟩ := dir_surj f mn k q
      have hdz0 : dirIn f mn (k + 1) r (((soaSeq f r).1.obj mn).d k x) = 0 :=
        (soaColimDiff_in f mn k r x).symm.trans hdq
      obtain ⟨s, hrs, hs0⟩ := dirIn_eq_zero f mn (k + 1) r _ hdz0
      let xs := ((soaTrans f hrs).app mn).f k x
      have hdxs : ((soaSeq f s).1.obj mn).d k xs = 0 := by
        rw [← ((soaTrans f hrs).app mn).comm k x]; exact hs0
      have hpxs : ((soaSeq f s).2.app mn).f k xs = ((soaP f).app mn).f k (dirIn f mn k r x) :=
        (congrArg (fun h => (h.app mn).f k x) (soaTrans_proj f hrs)).trans
          (soaDesc_in f (fun r => (soaSeq f r).2)
            (fun r => stepIncl_proj (soaSeq f r).2) mn k r x).symm
      have hdy' : (Y.obj mn).d (k - 1) y' =
          vCast (Y.obj mn) (sub_add_cancel k 1).symm (((soaSeq f s).2.app mn).f k xs) := by
        rw [hpxs, ← hy', vCast_vCast, vCast_rfl]
      have hcell : ∀ {a b : ℤ} (hab : a + 1 = b) (z : ((soaSeq f s).1.obj mn).V b)
          (hz : ((soaSeq f s).1.obj mn).d b z = 0) (y : (Y.obj mn).V a)
          (hy : (Y.obj mn).d a y = vCast (Y.obj mn) hab.symm (((soaSeq f s).2.app mn).f b z)),
          isBound ((soaColim f).obj mn) b (dirIn f mn b s z) := by
        rintro a _ rfl z hz y hy
        obtain ⟨e', hde', _⟩ := stepIncl_hasCell (soaSeq f s).2 n a z hz y hy
        have hbound : ∀ {c : ℤ} (hc : c = a) (hcb : c + 1 = a + 1),
            ∃ w : ((soaColim f).obj mn).V c,
              vCast ((soaColim f).obj mn) hcb (((soaColim f).obj mn).d c w) =
                dirIn f mn (a + 1) s z := by
          rintro c hc hcb; cases hc
          refine ⟨dirIn f mn a (s + 1) e', ?_⟩
          rw [vCast_rfl]
          refine (soaColimDiff_in f mn a (s + 1) e').trans ?_
          exact (congrArg (dirIn f mn (a + 1) (s + 1)) hde').trans
            (dirIn_step f mn (a + 1) s z)
        exact hbound (add_sub_cancel_right a 1) (sub_add_cancel (a + 1) 1)
      rw [← dirIn_trans f mn k hrs x]
      exact hcell (sub_add_cancel k 1) xs hdxs y' hdy'
    · intro y hdy
      obtain ⟨e1, hde1, hpe1⟩ := hcycle k y hdy
      refine ⟨dirIn f mn k 1 e1, ?_, ?_⟩
      · change soaColimDiff f mn k (dirIn f mn k 1 e1) = 0
        rw [soaColimDiff_in, hde1, map_zero]
      · have hp1 : ((soaP f).app mn).f k (dirIn f mn k 1 e1) = y :=
          (soaDesc_in f _ _ mn k 1 e1).trans hpe1
        rw [hp1, sub_self]; exact isBound_zero _ k
  refine ⟨fun m => ?_, fun m => ?_⟩
  · cases m with | op a => cases a with | mk n => exact (hmk n).1
  · cases m with | op a => cases a with | mk n => exact (hmk n).2

local instance instCatFibSQ : CategoryWithFibrations SQChain.{u} where
  fibrations := sFib
local instance instCatCofSQ : CategoryWithCofibrations SQChain.{u} where
  cofibrations := sCof
local instance instCatWeqSQ : CategoryWithWeakEquivalences SQChain.{u} where
  weakEquivalences := sWeq

local instance instModelCategorySQ : ModelCategory SQChain.{u} where
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := by change sWeq.{u}.HasTwoOutOfThreeProperty; exact sWeq_twoOutOfThree
  cm3a := by change sWeq.{u}.IsStableUnderRetracts; exact sWeq_retract
  cm3b := by change sFib.{u}.IsStableUnderRetracts; exact sFib_retract
  cm3c := by change sCof.{u}.IsStableUnderRetracts; exact sCof_retract
  cm4a i p hci hwi hfp :=
    sLift_trivCof_fib i p ((cofibration_iff i).mp hci)
      ((weakEquivalence_iff i).mp hwi) ((fibration_iff p).mp hfp)
  cm4b i p hci hfp hwp :=
    ((cofibration_iff i).mp hci) p ⟨(fibration_iff p).mp hfp, (weakEquivalence_iff p).mp hwp⟩
  cm5a := ⟨fun f => by
    obtain ⟨Z, i, p, hiw, hpf, hfac, hlift⟩ := sFac_trivCof_fib f
    exact ⟨{
      Z := Z
      i := i
      p := p
      fac := hfac
      hi := (mem_trivialCofibrations_iff i).mpr
        ⟨(cofibration_iff i).mpr fun _ _ q hq => hlift q hq.1,
          (weakEquivalence_iff i).mpr hiw⟩
      hp := (show fibrations SQChain.{u} p from hpf) }⟩⟩
  cm5b := ⟨fun f =>
    ⟨{ Z := soaColim f
       i := soaI f
       p := soaP f
       fac := soaI_comp_P f
       hi := (show cofibrations SQChain.{u} (soaI f) from sCof_soaI f)
       hp := (mem_trivialFibrations_iff _).mpr
         ⟨(fibration_iff (soaP f)).mpr (show sFib (soaP f) from (sTrivFib_soaP f).1),
           (weakEquivalence_iff (soaP f)).mpr (show sWeq (soaP f) from (sTrivFib_soaP f).2)⟩ }⟩⟩

lemma isProjective_SQ : IsProjectiveSimplicialModel QChain.{u} :=
  ⟨fun f => (weakEquivalence_iff f).trans
      (forall_congr' fun n => (weakEquivalence_iff (f.app n)).symm),
   fun f => (fibration_iff f).trans
      (forall_congr' fun n => (fibration_iff (f.app n)).symm)⟩

/-! ### Section 5: Explicit weak equivalence of fibrant simplicial objects broken by `π₀` -/

structure QAt (k₀ k : ℤ) : Type u where
  val : k = k₀ → ULift.{u, 0} ℚ

lemma QAt.ext {k₀ k : ℤ} {a b : QAt.{u} k₀ k} (h : ∀ hk, a.val hk = b.val hk) : a = b := by
  cases a; cases b; exact congrArg QAt.mk (funext h)

local instance instGrpQAt (k₀ k : ℤ) : AddCommGroup (QAt.{u} k₀ k) where
  zero := ⟨fun _ => ⟨0⟩⟩
  add a b := ⟨fun hk => ⟨(a.val hk).down + (b.val hk).down⟩⟩
  neg a := ⟨fun hk => ⟨-(a.val hk).down⟩⟩
  sub a b := ⟨fun hk => ⟨(a.val hk).down - (b.val hk).down⟩⟩
  nsmul n a := ⟨fun hk => ⟨n • (a.val hk).down⟩⟩
  zsmul n a := ⟨fun hk => ⟨n • (a.val hk).down⟩⟩
  add_assoc _ _ _ := QAt.ext fun _ => ULift.ext _ _ (add_assoc _ _ _)
  zero_add _ := QAt.ext fun _ => ULift.ext _ _ (zero_add _)
  add_zero _ := QAt.ext fun _ => ULift.ext _ _ (add_zero _)
  add_comm _ _ := QAt.ext fun _ => ULift.ext _ _ (add_comm _ _)
  neg_add_cancel _ := QAt.ext fun _ => ULift.ext _ _ (neg_add_cancel _)
  sub_eq_add_neg _ _ := QAt.ext fun _ => ULift.ext _ _ (sub_eq_add_neg _ _)
  nsmul_zero _ := QAt.ext fun _ => ULift.ext _ _ (zero_nsmul _)
  nsmul_succ n _ := QAt.ext fun _ => ULift.ext _ _ (succ_nsmul _ n)
  zsmul_zero' _ := QAt.ext fun _ => ULift.ext _ _ (zero_zsmul _)
  zsmul_succ' n _ := QAt.ext fun _ => ULift.ext _ _ (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := QAt.ext fun _ => ULift.ext _ _ (SubNegMonoid.zsmul_neg' n _)

local instance instModQAt (k₀ k : ℤ) : Module ℚ (QAt.{u} k₀ k) where
  smul c a := ⟨fun hk => ⟨c * (a.val hk).down⟩⟩
  one_smul _ := QAt.ext fun _ => ULift.ext _ _ (one_mul _)
  mul_smul _ _ _ := QAt.ext fun _ => ULift.ext _ _ (mul_assoc _ _ _)
  smul_zero _ := QAt.ext fun _ => ULift.ext _ _ (mul_zero _)
  smul_add _ _ _ := QAt.ext fun _ => ULift.ext _ _ (mul_add _ _ _)
  add_smul _ _ _ := QAt.ext fun _ => ULift.ext _ _ (add_mul _ _ _)
  zero_smul _ := QAt.ext fun _ => ULift.ext _ _ (zero_mul _)

def sphereM1 : QChain.{u} where
  V k := QAt.{u} (-1) k
  grp k := instGrpQAt (-1) k
  mod k := instModQAt (-1) k
  d _ := 0
  dd _ _ := rfl

def diskM1Shift (k : ℤ) : QAt.{u} (-1) k →ₗ[ℚ] QAt.{u} 0 (k + 1) where
  toFun a := ⟨fun hk => a.val (by omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diskM1Diff (k : ℤ) :
    (QAt.{u} (-1) k × QAt.{u} 0 k) →ₗ[ℚ] (QAt.{u} (-1) (k + 1) × QAt.{u} 0 (k + 1)) where
  toFun p := (0, diskM1Shift.{u} k p.1)
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl
  map_smul' r _ := Prod.ext (smul_zero r).symm rfl

def diskM1 : QChain.{u} where
  V k := QAt.{u} (-1) k × QAt.{u} 0 k
  grp _ := inferInstance
  mod _ := inferInstance
  d k := diskM1Diff.{u} k
  dd _ _ := rfl

lemma isAcyclic_diskM1 : IsAcyclic diskM1.{u} := by
  intro k p h
  rcases p with ⟨a, b⟩
  have ha : a = 0 := QAt.ext fun hk => by
    have h2 : (diskM1Shift.{u} k a).val (by omega) = ⟨0⟩ :=
      congrArg (fun q : QAt.{u} 0 (k + 1) => q.val (by omega)) (congrArg Prod.snd h)
    exact h2
  let pre : diskM1.{u}.V (k - 1) := (⟨fun hk => b.val (by omega)⟩, 0)
  refine ⟨pre, ?_⟩
  have hv : ∀ {m n : ℤ} (hmn : m = n) (r : QAt.{u} (-1) m × QAt.{u} 0 m),
      (vCast diskM1.{u} hmn r).1 = ⟨fun hn => r.1.val (hmn.trans hn)⟩ ∧
      (vCast diskM1.{u} hmn r).2 = ⟨fun hn => r.2.val (hmn.trans hn)⟩ := by
    rintro m _ rfl ⟨_, _⟩; exact ⟨rfl, rfl⟩
  have hpr := hv (sub_add_cancel k 1) (diskM1Diff.{u} (k - 1) pre)
  exact Prod.ext (hpr.1.trans ha.symm) (hpr.2.trans (QAt.ext fun _ => rfl))

def sphere0 : QChain.{u} where
  V k := QAt.{u} 0 k
  grp k := instGrpQAt 0 k
  mod k := instModQAt 0 k
  d _ := 0
  dd _ _ := rfl

def incl0D : sphere0.{u} ⟶ diskM1.{u} where
  f k := LinearMap.inr ℚ (QAt.{u} (-1) k) (QAt.{u} 0 k)
  comm _ _ := rfl

def evalFin0 {α : Type u} [Zero α] {n : ℕ} (w : Fin n → α) (i : Fin (n + 1)) : α :=
  if hi : i.1 = 0 then 0 else w ⟨i.1 - 1, by omega⟩

lemma evalFin0_zero {α : Type u} [Zero α] {n : ℕ} (w : Fin n → α) :
    evalFin0 w (0 : Fin (n + 1)) = 0 := rfl

lemma evalFin0_succ {α : Type u} [Zero α] {n : ℕ} (w : Fin n → α) (j : Fin n) :
    evalFin0 w j.succ = w j := dif_neg (Nat.succ_ne_zero j.1)

lemma evalFin0_add {α : Type u} [AddCommGroup α] {n : ℕ} (a b : Fin n → α) (i : Fin (n + 1)) :
    evalFin0 (a + b) i = evalFin0 a i + evalFin0 b i := by
  unfold evalFin0
  split_ifs
  · exact (add_zero 0).symm
  · rfl

lemma evalFin0_smul {α : Type u} [AddCommGroup α] [Module ℚ α] {n : ℕ}
    (c : ℚ) (a : Fin n → α) (i : Fin (n + 1)) :
    evalFin0 (c • a) i = c • evalFin0 a i := by
  unfold evalFin0
  split_ifs
  · exact (smul_zero c).symm
  · rfl

lemma evalFin0_map {α β : Type u} [AddCommGroup α] [AddCommGroup β] [Module ℚ α] [Module ℚ β]
    (l : α →ₗ[ℚ] β) {n : ℕ} (w : Fin n → α) (i : Fin (n + 1)) :
    evalFin0 (fun j => l (w j)) i = l (evalFin0 w i) := by
  unfold evalFin0
  split_ifs
  · exact (map_zero l).symm
  · rfl

def arrowObj (M N : QChain.{u}) (m : SimplexCategoryᵒᵖ) : QChain.{u} where
  V k := N.V k × (Fin (unop m).len → M.V k)
  grp _ := inferInstance
  mod _ := inferInstance
  d k := (N.d k).prodMap (LinearMap.pi fun j => (M.d k).comp (LinearMap.proj j))
  dd k p := Prod.ext (N.dd k p.1) (funext fun j => M.dd k (p.2 j))

def arrowMapLin {M N : QChain.{u}} (φ : M ⟶ N) {m₁ m₂ : SimplexCategoryᵒᵖ} (β : m₁ ⟶ m₂)
    (k : ℤ) : (N.V k × (Fin (unop m₁).len → M.V k)) →ₗ[ℚ]
      (N.V k × (Fin (unop m₂).len → M.V k)) where
  toFun p :=
    (p.1 + φ.f k (evalFin0 p.2 (β.unop.toOrderHom 0)),
      fun j => evalFin0 p.2 (β.unop.toOrderHom j.succ) -
        evalFin0 p.2 (β.unop.toOrderHom 0))
  map_add' a b := Prod.ext
    (by
      change (a.1 + b.1) + φ.f k (evalFin0 (a.2 + b.2) (β.unop.toOrderHom 0)) =
        (a.1 + φ.f k (evalFin0 a.2 (β.unop.toOrderHom 0))) +
          (b.1 + φ.f k (evalFin0 b.2 (β.unop.toOrderHom 0)))
      rw [evalFin0_add, map_add]; abel)
    (funext fun j => by
      change evalFin0 (a.2 + b.2) _ - evalFin0 (a.2 + b.2) _ =
        (evalFin0 a.2 _ - evalFin0 a.2 _) + (evalFin0 b.2 _ - evalFin0 b.2 _)
      rw [evalFin0_add, evalFin0_add]; abel)
  map_smul' c a := Prod.ext
    (by
      change c • a.1 + φ.f k (evalFin0 (c • a.2) (β.unop.toOrderHom 0)) =
        c • (a.1 + φ.f k (evalFin0 a.2 (β.unop.toOrderHom 0)))
      rw [evalFin0_smul, map_smul, smul_add])
    (funext fun j => by
      change evalFin0 (c • a.2) _ - evalFin0 (c • a.2) _ =
        c • (evalFin0 a.2 _ - evalFin0 a.2 _)
      rw [evalFin0_smul, evalFin0_smul, smul_sub])

def arrowSimp {M N : QChain.{u}} (φ : M ⟶ N) : SQChain.{u} where
  obj m := arrowObj M N m
  map {m₁ m₂} β :=
    { f := fun k => arrowMapLin φ β k
      comm := fun k p => Prod.ext
        (by
          change N.d k p.1 + φ.f (k + 1) (evalFin0 (fun j => M.d k (p.2 j)) _) =
            N.d k (p.1 + φ.f k (evalFin0 p.2 _))
          rw [evalFin0_map, map_add, φ.comm k])
        (funext fun j => by
          change evalFin0 (fun i => M.d k (p.2 i)) _ - evalFin0 (fun i => M.d k (p.2 i)) _ =
            M.d k (evalFin0 p.2 _ - evalFin0 p.2 _)
          rw [evalFin0_map, evalFin0_map, map_sub]) }
  map_id m := QChainHom.ext fun k p => Prod.ext
    (by
      change p.1 + φ.f k (evalFin0 p.2 0) = p.1
      rw [evalFin0_zero, map_zero, add_zero])
    (funext fun j => by
      change evalFin0 p.2 j.succ - evalFin0 p.2 0 = p.2 j
      rw [evalFin0_succ, evalFin0_zero, sub_zero])
  map_comp {m₁ m₂ m₃} β₁ β₂ := QChainHom.ext fun k p => by
    let g2 : Fin (unop m₂).len → M.V k := fun j =>
      evalFin0 p.2 (β₁.unop.toOrderHom j.succ) - evalFin0 p.2 (β₁.unop.toOrderHom 0)
    have hpull : ∀ i : Fin ((unop m₂).len + 1),
        evalFin0 g2 i =
          evalFin0 p.2 (β₁.unop.toOrderHom i) - evalFin0 p.2 (β₁.unop.toOrderHom 0) :=
      fun i => Fin.cases (by rw [evalFin0_zero, sub_self]) (fun j => evalFin0_succ g2 j) i
    refine Prod.ext ?_ (funext fun j => ?_)
    · change p.1 + φ.f k (evalFin0 p.2 (β₁.unop.toOrderHom (β₂.unop.toOrderHom 0))) =
        (p.1 + φ.f k (evalFin0 p.2 (β₁.unop.toOrderHom 0))) +
          φ.f k (evalFin0 g2 (β₂.unop.toOrderHom 0))
      rw [hpull, map_sub, add_assoc, add_sub_cancel]
    · change evalFin0 p.2 (β₁.unop.toOrderHom (β₂.unop.toOrderHom j.succ)) -
          evalFin0 p.2 (β₁.unop.toOrderHom (β₂.unop.toOrderHom 0)) =
        evalFin0 g2 (β₂.unop.toOrderHom j.succ) - evalFin0 g2 (β₂.unop.toOrderHom 0)
      rw [hpull, hpull, sub_sub_sub_cancel_right]

def simX : SQChain.{u} := arrowSimp incl0D.{u}

def simY : SQChain.{u} := arrowSimp (zeroHom sphere0.{u} zeroChain.{u})

def simF : simX.{u} ⟶ simY.{u} where
  app m :=
    { f := fun k =>
        { toFun := fun p : diskM1.{u}.V k × (Fin (unop m).len → sphere0.{u}.V k) =>
            (PUnit.unit, p.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun _ _ => rfl }
  naturality _ _ _ := QChainHom.ext fun _ _ => rfl

def zeroSQ : SQChain.{u} where
  obj _ := zeroChain.{u}
  map _ := zeroHom _ _
  map_id _ := QChainHom.ext fun _ _ => rfl
  map_comp _ _ := QChainHom.ext fun _ _ => rfl

lemma isFibrant_all (Z : SQChain.{u}) : IsFibrant Z := by
  change Fibration (terminal.from Z)
  rw [fibration_iff]
  intro m k y
  let t1 : ⊤_ SQChain.{u} ⟶ zeroSQ.{u} :=
    { app := fun _ => zeroHom _ zeroChain.{u}
      naturality := fun _ _ _ => QChainHom.ext fun _ _ => rfl }
  let t2 : zeroSQ.{u} ⟶ ⊤_ SQChain.{u} := terminal.from zeroSQ.{u}
  have hid : t1 ≫ t2 = 𝟙 (⊤_ SQChain.{u}) := terminal.hom_ext _ _
  have hy : (t2.app m).f k ((t1.app m).f k y) = y := congrArg (fun h => (h.app m).f k y) hid
  have h0 : (t1.app m).f k y = 0 := rfl
  rw [h0, map_zero] at hy
  exact ⟨0, (map_zero _).trans hy⟩

lemma sWeq_simF : WeakEquivalence simF.{u} := by
  rw [weakEquivalence_iff]
  intro m k
  refine ⟨fun p hdu hp => ?_, fun q hdw => ?_⟩
  · rcases p with ⟨u, w⟩
    rcases hp with ⟨⟨_, w'⟩, hw'⟩
    obtain ⟨u', hu'⟩ := isAcyclic_diskM1 k u (congrArg Prod.fst hdu)
    have hcast : ∀ {a b : ℤ} (hab : a = b)
        (r : diskM1.{u}.V a × (Fin (unop m).len → sphere0.{u}.V a)),
        vCast (simX.{u}.obj m) hab r =
          (vCast diskM1.{u} hab r.1, fun j => vCast sphere0.{u} hab (r.2 j)) := by
      rintro a _ rfl ⟨_, _⟩; rfl
    have hcastY : ∀ {a b : ℤ} (hab : a = b)
        (r : zeroChain.{u}.V a × (Fin (unop m).len → sphere0.{u}.V a)),
        vCast (simY.{u}.obj m) hab r =
          (PUnit.unit, fun j => vCast sphere0.{u} hab (r.2 j)) := by
      rintro a _ rfl ⟨_, _⟩; rfl
    have hw2 : (fun j => vCast sphere0.{u} (sub_add_cancel k 1) (sphere0.{u}.d (k - 1) (w' j))) =
        w := by
      have h2 := congrArg Prod.snd hw'
      change (vCast (simY.{u}.obj m) (sub_add_cancel k 1)
        (PUnit.unit, fun j => sphere0.{u}.d (k - 1) (w' j))).2 = w at h2
      rwa [hcastY] at h2
    refine ⟨(u', w'), ?_⟩
    change vCast (simX.{u}.obj m) (sub_add_cancel k 1)
      (diskM1.{u}.d (k - 1) u', fun j => sphere0.{u}.d (k - 1) (w' j)) = (u, w)
    rw [hcast, hu', hw2]
  · have hdw2 : (fun j => sphere0.{u}.d k (q.2 j)) = 0 := congrArg Prod.snd hdw
    refine ⟨((0 : diskM1.{u}.V k), q.2), Prod.ext (map_zero (diskM1.{u}.d k)) hdw2, ?_⟩
    have heqY : (simF.{u}.app m).f k (0, q.2) = q := Prod.ext rfl rfl
    rw [heqY, sub_self]; exact isBound_zero _ _

lemma not_weq_piZero_simF : ¬ WeakEquivalence (piZeroMap simF.{u}) := by
  rw [weakEquivalence_iff]
  intro hweq
  let d1X := simX.{u}.δ (1 : Fin 2)
  let d0X := simX.{u}.δ (0 : Fin 2)
  let d1Y := simY.{u}.δ (1 : Fin 2)
  let d0Y := simY.{u}.δ (0 : Fin 2)
  let proj : diskM1.{u} ⟶ sphereM1.{u} :=
    { f := fun k => LinearMap.fst ℚ (QAt.{u} (-1) k) (QAt.{u} 0 k)
      comm := fun _ _ => rfl }
  let qX : simX.{u}.obj (op (SimplexCategory.mk 0)) ⟶ sphereM1.{u} :=
    { f := fun k => (proj.f k).comp
        (LinearMap.fst ℚ (diskM1.{u}.V k) (Fin 0 → sphere0.{u}.V k))
      comm := fun _ _ => rfl }
  have hcondX : d1X ≫ qX = d0X ≫ qX := QChainHom.ext fun k p => by
    change proj.f k (p.1 + incl0D.f k (evalFin0 p.2 _)) =
      proj.f k (p.1 + incl0D.f k (evalFin0 p.2 _))
    have hkill : ∀ z : sphere0.{u}.V k, proj.f k (incl0D.f k z) = 0 := fun _ => rfl
    have ha1 := (map_add (proj.f k) p.1 (incl0D.f k (evalFin0 p.2
      ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)))).trans
      ((congrArg (proj.f k p.1 + ·) (hkill _)).trans (add_zero _))
    have ha0 := (map_add (proj.f k) p.1 (incl0D.f k (evalFin0 p.2
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)))).trans
      ((congrArg (proj.f k p.1 + ·) (hkill _)).trans (add_zero _))
    exact ha1.trans ha0.symm
  let descX : piZeroObj simX.{u} ⟶ sphereM1.{u} := coequalizer.desc qX hcondX
  let oneM1 : diskM1.{u}.V (-1) := (⟨fun _ => ⟨(1 : ℚ)⟩⟩, 0)
  let x0 : (simX.{u}.obj (op (SimplexCategory.mk 0))).V (-1) := (oneM1, Fin.elim0)
  let πX := coequalizer.π d1X d0X
  let c : (piZeroObj simX.{u}).V (-1) := πX.f (-1) x0
  have hdc : (piZeroObj simX.{u}).d (-1) c = 0 := by
    change (coequalizer d1X d0X).d (-1) (πX.f (-1) x0) = 0
    rw [← πX.comm (-1) x0]
    let w1 : Fin 1 → sphere0.{u}.V 0 := fun _ => ⟨fun _ => ⟨(1 : ℚ)⟩⟩
    let z1 : (simX.{u}.obj (op (SimplexCategory.mk 1))).V 0 := ((0 : diskM1.{u}.V 0), w1)
    have hd1z : d1X.f 0 z1 = (0 : (simX.{u}.obj (op (SimplexCategory.mk 0))).V 0) := by
      refine Prod.ext ?_ (funext fun j => Fin.elim0 j)
      have h10 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom (0 : Fin 1) = (0 : Fin 2) := rfl
      change (0 : diskM1.{u}.V 0) +
        incl0D.f 0 (evalFin0 w1 ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)) = 0
      rw [h10, evalFin0_zero, map_zero, add_zero]
    have hd0z : d0X.f 0 z1 = (simX.{u}.obj (op (SimplexCategory.mk 0))).d (-1) x0 := by
      refine Prod.ext ?_ (funext fun j => Fin.elim0 j)
      have h00 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom (0 : Fin 1) = (1 : Fin 2) := rfl
      change (0 : diskM1.{u}.V 0) +
        incl0D.f 0 (evalFin0 w1 ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)) =
        diskM1Diff.{u} (-1) oneM1
      rw [h00]; exact zero_add _
    have heq := congrArg (fun h => h.f 0 z1) (coequalizer.condition d1X d0X)
    change πX.f 0 (d1X.f 0 z1) = πX.f 0 (d0X.f 0 z1) at heq
    rw [hd0z, hd1z] at heq
    exact heq.symm.trans (map_zero (πX.f 0))
  have hY0 : ∀ (k : ℤ) (p : (simY.{u}.obj (op (SimplexCategory.mk 0))).V k), p = 0 :=
    fun _ p => Prod.ext rfl (funext fun j => Fin.elim0 j)
  have hYzero : IsZero (piZeroObj simY.{u}) := by
    refine ⟨fun W => ⟨⟨zeroHom _ W⟩, fun m => ?_⟩, fun W => ⟨⟨zeroHom W _⟩, fun m => ?_⟩⟩
    · apply coequalizer.hom_ext
      refine QChainHom.ext fun k p => ?_
      rw [hY0 k p]; exact map_zero ((coequalizer.π d1Y d0Y ≫ m).f k)
    · have eY : piZeroObj simY.{u} ≅ coeqChain d1Y d0Y :=
        (colimit.isColimit (parallelPair d1Y d0Y)).coconePointUniqueUpToIso
          (coeqIsColimit d1Y d0Y)
      refine QChainHom.ext fun k v => ?_
      apply (show Function.Injective (eY.hom.f k) from fun a b hab => by
        have ha : eY.inv.f k (eY.hom.f k a) = a := congrArg (fun h => h.f k a) eY.hom_inv_id
        have hb : eY.inv.f k (eY.hom.f k b) = b := congrArg (fun h => h.f k b) eY.hom_inv_id
        rw [← ha, ← hb]; exact congrArg (eY.inv.f k) hab)
      change eY.hom.f k (m.f k v) = eY.hom.f k 0
      rw [map_zero]
      refine Submodule.Quotient.induction_on _ (eY.hom.f k (m.f k v)) fun p => ?_
      rw [hY0 k p]; exact Submodule.Quotient.mk_zero _
  have hfc0 : (piZeroMap simF.{u}).f (-1) c = 0 := by
    have hz : piZeroMap simF.{u} = zeroHom _ _ := hYzero.eq_of_tgt _ _
    rw [hz]; rfl
  have hbc : isBound (piZeroObj simX.{u}) (-1) c :=
    (hweq (-1)).1 c hdc (by rw [hfc0]; exact isBound_zero _ _)
  obtain ⟨z', hz'⟩ := isBound_map descX hbc
  have hlhs : vCast sphereM1.{u} (sub_add_cancel (-1) 1) (sphereM1.{u}.d (-1 - 1) z') = 0 :=
    map_zero _
  have hrhs : descX.f (-1) c = ⟨fun _ => ⟨(1 : ℚ)⟩⟩ := by
    change (πX ≫ descX).f (-1) x0 = _
    rw [coequalizer.π_desc]; rfl
  rw [hlhs, hrhs] at hz'
  have h01 : (0 : ℚ) = 1 :=
    congrArg (fun q : QAt.{u} (-1) (-1) => (q.val rfl).down) hz'
  exact one_ne_zero h01.symm

theorem main_false :
    ¬ (∀ (C : Type (u + 1)) [Category.{u} C] [HasZeroObject C] [HasLimits C] [HasColimits C]
        [ModelCategory C] [ModelCategory (SimplicialObject C)],
        IsProjectiveSimplicialModel C →
        ∀ {X Y : SimplicialObject C} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
          WeakEquivalence f → WeakEquivalence (piZeroMap f)) := by
  intro hmain
  have : IsFibrant simX.{u} := isFibrant_all simX.{u}
  have : IsFibrant simY.{u} := isFibrant_all simY.{u}
  exact not_weq_piZero_simF.{u} (hmain QChain.{u} isProjective_SQ.{u} simF.{u} sWeq_simF.{u})

end MO282976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282976.main) :=
  MO282976.main_false
