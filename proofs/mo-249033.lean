import OMAStatements.S_mo_249033
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject

namespace OMA_Helpers

noncomputable section

-- The skeleton of finite-dimensional vector spaces over the field of eight elements.
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
abbrev k := ZMod 2
abbrev L := GaloisField 2 3
def σ : L ≃ₐ[k] L := FiniteField.frobeniusAlgEquivOfAlgebraic k L

structure Obj where
  dim : ℕ

abbrev V (X : Obj) := Fin X.dim → L

instance : Category Obj where
  Hom X Y := V X →ₗ[L] V Y
  id _ := LinearMap.id
  comp f g := g.comp f

abbrev lin {X Y : Obj} (f : X ⟶ Y) : V X →ₗ[L] V Y := f

local instance (X Y : Obj) : CoeFun (X ⟶ Y) (fun _ => V X → V Y) :=
  ⟨fun f => lin f⟩

@[simp] lemma comp_apply {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (x : V X) :
    (f ≫ g) x = g (f x) := rfl

instance : Preadditive Obj where
  homGroup _ _ := inferInstanceAs (AddCommGroup (_ →ₗ[L] _))
  add_comp := by
    intro X Y Z f g h
    apply LinearMap.ext
    intro x
    exact (lin h).map_add (f x) (g x)
  comp_add := by intros; rfl

instance : Linear k Obj where
  homModule _ _ := inferInstanceAs (Module k (_ →ₗ[L] _))
  smul_comp := by
    intro X Y Z r f g
    apply LinearMap.ext
    intro x
    change lin g (r • lin f x) = r • lin g (lin f x)
    exact (lin g).map_smul_of_tower r _
  comp_smul := by intros; rfl

-- Conjugate each linear map by the coordinatewise field automorphism.
def act (e : L ≃ₐ[k] L) {X : Obj} (x : V X) : V X := fun i => e (x i)

@[simp] lemma act_symm (e : L ≃ₐ[k] L) {X : Obj} (x : V X) :
    act e.symm (act e x) = x := by ext i; simp [act]

lemma act_add (e : L ≃ₐ[k] L) {X : Obj} (x y : V X) :
    act e (x + y) = act e x + act e y := by ext i; simp [act]

lemma act_smul (e : L ≃ₐ[k] L) {X : Obj} (r : L) (x : V X) :
    act e (r • x) = e r • act e x := by ext i; simp [act]

abbrev twist (e : L ≃ₐ[k] L) : Obj ⥤ Obj where
  obj X := X
  map {X Y} f := show V X →ₗ[L] V Y from
    { toFun := fun x => act e (f (act e.symm x))
      map_add' := by intro x y; simp only [act_add, map_add]
      map_smul' := by intro r x; simp only [act_smul, map_smul, AlgEquiv.apply_symm_apply, RingHom.id_apply] }
  map_id := by intro X; apply LinearMap.ext; intro x; exact act_symm e.symm x
  map_comp := by intro X Y Z f g; apply LinearMap.ext; intro x; simp

@[simp] lemma twist_apply (e : L ≃ₐ[k] L) {X Y : Obj} (f : X ⟶ Y) (x : V X) :
    (twist e).map f (act e x) = act e (f x) := by change act e (f (act e.symm (act e x))) = _; simp

def shiftCore : ShiftMkCore Obj ℤ where
  F n := twist (σ ^ n)
  zero := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp only [Iso.refl_hom]
    rw [zpow_zero]
    apply LinearMap.ext
    intro x
    rfl)
  add a b := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    simp only [Iso.refl_hom]
    change (twist (σ ^ (a + b))).map f = (twist (σ ^ b)).map ((twist (σ ^ a)).map f)
    rw [add_comm a b, zpow_add]
    apply LinearMap.ext
    intro x
    rfl)
  assoc_hom_app := by
    intro a b c X
    change 𝟙 X ≫ (twist (σ ^ c)).map (𝟙 X) = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
    rw [CategoryTheory.Functor.map_id]
    rfl
  zero_add_hom_app := by
    intro n X
    change 𝟙 X = 𝟙 X ≫ (twist (σ ^ n)).map (𝟙 X)
    rw [CategoryTheory.Functor.map_id]
    rfl
  add_zero_hom_app := by
    intro n X
    rfl

instance : HasShift Obj ℤ := hasShiftMk Obj ℤ shiftCore

instance (n : ℤ) : (shiftFunctor Obj n).Additive := by
  change (twist (σ ^ n)).Additive
  constructor
  intro X Y f g
  apply LinearMap.ext
  intro x
  change act (σ ^ n) ((lin f + lin g) (act (σ ^ n).symm x)) = _
  exact act_add _ _ _

instance (n : ℤ) : (shiftFunctor Obj n).Linear k := by
  change (twist (σ ^ n)).Linear k
  constructor
  intro X Y f r
  apply LinearMap.ext
  intro x
  change act (σ ^ n) ((r • lin f) (act (σ ^ n).symm x)) =
    r • act (σ ^ n) (lin f (act (σ ^ n).symm x))
  ext i
  exact map_smul (σ ^ n) r _

abbrev skel (X : Obj) : FGModuleCat L := FGModuleCat.of L (V X)

def embedding : Obj ⥤ FGModuleCat L where
  obj := skel
  map f := FGModuleCat.ofHom f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : embedding.Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

instance : embedding.Faithful where
  map_injective h := congrArg (fun f => f.hom.hom) h

instance : embedding.EssSurj where
  mem_essImage X := by
    let e := (Module.finBasis L X).equivFun
    refine ⟨⟨Module.finrank L X⟩, ⟨?_⟩⟩
    exact ⟨FGModuleCat.ofHom e.symm.toLinearMap, FGModuleCat.ofHom e.toLinearMap,
      by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩

instance : embedding.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩

instance : HasFiniteLimits Obj where
  out _ _ _ := Adjunction.hasLimitsOfShape_of_equivalence embedding

instance : HasFiniteBiproducts Obj := HasFiniteBiproducts.of_hasFiniteProducts
instance : HasBinaryBiproducts Obj := hasBinaryBiproducts_of_finite_biproducts Obj

abbrev susp {X Y : Obj} (f : X ⟶ Y) : X ⟶ Y := (twist (σ ^ (1 : ℤ))).map f

@[simp] lemma id_apply (X : Obj) (x : V X) : (𝟙 X) x = x := rfl
@[simp] lemma zero_apply {X Y : Obj} (x : V X) : (0 : X ⟶ Y) x = 0 := rfl
@[simp] lemma sub_apply {X Y : Obj} (f g : X ⟶ Y) (x : V X) :
    (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply {X Y : Obj} (f : X ⟶ Y) (x : V X) : (-f) x = -f x := rfl

lemma point {X Y : Obj} {f g : X ⟶ Y} (h : f = g) (x : V X) : f x = g x :=
  congrArg (fun u : X ⟶ Y => u x) h

abbrev E {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) := Function.Exact f g

lemma vanish {X Y Z : Obj} {f : X ⟶ Y} {g : Y ⟶ Z} (h : E f g) (x : V X) :
    g (f x) = 0 := (h _).2 ⟨x, rfl⟩

lemma shifted {X Y Z : Obj} {f : X ⟶ Y} {g : Y ⟶ Z} :
    E (susp f) (susp g) ↔ E f g := by
  let e := σ ^ (1 : ℤ)
  have he (A : Obj) : Function.Bijective (@act e A) :=
    ⟨Function.LeftInverse.injective (act_symm e), Function.LeftInverse.surjective (act_symm e.symm)⟩
  have hz (A : Obj) : @act e A 0 = 0 := by ext i; simp [act]
  constructor
  · intro h y
    have H := h (act e y)
    change (twist e).map g (act e y) = 0 ↔ _ at H
    rw [twist_apply, ← hz Z] at H
    constructor
    · intro hy
      obtain ⟨u, hu⟩ := H.mp (congrArg (act e) hy)
      obtain ⟨x, rfl⟩ := (he X).2 u
      change (twist e).map f (act e x) = act e y at hu
      exact ⟨x, (he Y).1 (by rwa [twist_apply] at hu)⟩
    · rintro ⟨x, rfl⟩
      exact (he Z).1 (H.mpr ⟨act e x, twist_apply e f x⟩)
  · intro h y
    obtain ⟨y, rfl⟩ := (he Y).2 y
    change (twist e).map g (act e y) = 0 ↔ _
    rw [twist_apply, ← hz Z]
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (h y).mp ((he Z).1 hy)
      exact ⟨act e x, twist_apply e f x⟩
    · rintro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := (he X).2 u
      change (twist e).map f (act e x) = act e y at hu
      rw [twist_apply] at hu
      rw [← (he Y).1 hu, vanish h]

abbrev third (T : Triangle Obj) : T.obj₃ ⟶ T.obj₁ := T.mor₃

-- Exactness at all three vertices, with the first map shifted at the last vertex.
def good (T : Triangle Obj) : Prop :=
  E T.mor₁ T.mor₂ ∧ E T.mor₂ (third T) ∧ E (third T) (susp T.mor₁)

lemma exact_iso {A B C A' B' C' : Obj} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    [IsIso a] [IsIso b] [IsIso c] (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g')
    (h : E f' g') : E f g := by
  have inj {X Y : Obj} (u : X ⟶ Y) [IsIso u] : Function.Injective u :=
    Function.LeftInverse.injective (fun x => point (IsIso.hom_inv_id u) x)
  have surj {X Y : Obj} (u : X ⟶ Y) [IsIso u] : Function.Surjective u :=
    Function.RightInverse.surjective (fun y => point (IsIso.inv_hom_id u) y)
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (b x)).mp (by
      change (b ≫ g') x = 0
      rw [← hg, comp_apply, hx]
      exact (lin c).map_zero)
    obtain ⟨z, rfl⟩ := surj a y
    exact ⟨z, inj b ((point hf z).trans hy)⟩
  · rintro ⟨y, rfl⟩
    apply inj c
    rw [show c (g (f y)) = g' (b (f y)) from point hg (f y),
      show b (f y) = f' (a y) from point hf y, vanish h]
    exact (lin c).map_zero.symm

lemma exact_neg_right {X Y Z : Obj} {f : X ⟶ Y} {g : Y ⟶ Z} :
    E f (-g) ↔ E f g := by simp only [Function.Exact, neg_apply, neg_eq_zero]

lemma exact_neg_left {X Y Z : Obj} {f : X ⟶ Y} {g : Y ⟶ Z} :
    E (-f) g ↔ E f g := by
  have H (y : V Y) : (∃ x, (-f) x = y) ↔ (∃ x, f x = y) := by
    constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨-x, by simpa only [neg_apply, map_neg, neg_neg] using hx⟩
  simp only [Function.Exact, Set.mem_range, H]

lemma good_rotate (T : Triangle Obj) : good T ↔ good T.rotate := by
  change (E T.mor₁ T.mor₂ ∧ E T.mor₂ (third T) ∧ E (third T) (susp T.mor₁)) ↔
    (E T.mor₂ (third T) ∧ E (third T) (-susp T.mor₁) ∧ E (-susp T.mor₁) (susp T.mor₂))
  rw [exact_neg_right, exact_neg_left, shifted]
  tauto

lemma cone {X Y : Obj} (f : X ⟶ Y) :
    ∃ (Z : Obj) (v : Y ⟶ Z) (w : Z ⟶ X), good (Triangle.mk f v w) := by
  let Q := V Y ⧸ (lin f).range
  let K := (lin (susp f)).ker
  let Z : Obj := ⟨Module.finrank L (Q × K)⟩
  let e : V Z ≃ₗ[L] Q × K := (Module.finBasis L (Q × K)).equivFun.symm
  let v : Y ⟶ Z := e.symm.toLinearMap.comp ((lin f).range.mkQ.prod 0)
  let w : Z ⟶ X := K.subtype.comp ((LinearMap.snd L Q K).comp e.toLinearMap)
  have hv (y : V Y) : v y = e.symm ((lin f).range.mkQ y, 0) := rfl
  have hw (z : V Z) : w z = (e z).2.val := rfl
  refine ⟨Z, v, w, ?_⟩
  change E f v ∧ E v w ∧ E w (susp f)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [hv, ← e.symm.map_zero, e.symm.injective.eq_iff]
    change ((lin f).range.mkQ y, (0 : K)) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, and_true, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  · intro z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := (lin f).range.mkQ_surjective (e z).1
      refine ⟨y, ?_⟩
      rw [hv]
      apply e.injective
      rw [e.apply_symm_apply, hy]
      exact Prod.ext rfl (Subtype.ext (by change 0 = (e z).2.val; exact (show (e z).2.val = 0 from hz).symm))
    · rintro ⟨y, rfl⟩
      rw [hw, hv, e.apply_symm_apply]
      rfl
  · intro x
    constructor
    · intro hx
      exact ⟨e.symm (0, ⟨x, hx⟩), by simp only [hw, e.apply_symm_apply]⟩
    · rintro ⟨z, rfl⟩
      exact (e z).2.property

lemma genInv {X Y : Obj} (f : X ⟶ Y) :
    ∃ r : Y ⟶ X, ∀ x : V X, f (r (f x)) = f x := by
  obtain ⟨s, hs⟩ := (lin f).rangeRestrict.exists_rightInverse_of_surjective
    (lin f).range_rangeRestrict
  let p := (lin f).range.subtype.leftInverse
  have hp := LinearMap.leftInverse_comp_of_inj ((lin f).range.ker_subtype)
  refine ⟨s.comp p, fun x => ?_⟩
  change lin f (s (p ((lin f).range.subtype ((lin f).rangeRestrict x)))) = lin f x
  rw [show p ((lin f).range.subtype ((lin f).rangeRestrict x)) = (lin f).rangeRestrict x from
    LinearMap.congr_fun hp _]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ((lin f).rangeRestrict x))

lemma linear_sub {X Y : Obj} (f : X ⟶ Y) (x y : V X) :
    f (x - y) = f x - f y := (lin f).map_sub _ _
lemma linear_add {X Y : Obj} (f : X ⟶ Y) (x y : V X) :
    f (x + y) = f x + f y := (lin f).map_add _ _
lemma linear_zero {X Y : Obj} (f : X ⟶ Y) : f 0 = 0 := (lin f).map_zero

lemma susp_comp {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    susp (f ≫ g) = susp f ≫ susp g := (twist (σ ^ (1 : ℤ))).map_comp f g

lemma good_map (T U : Triangle Obj) (hT : good T) (hU : good U)
    (a : T.obj₁ ⟶ U.obj₁) (b : T.obj₂ ⟶ U.obj₂)
    (hab : T.mor₁ ≫ b = a ≫ U.mor₁) :
    ∃ c : T.obj₃ ⟶ U.obj₃,
      T.mor₂ ≫ c = b ≫ U.mor₂ ∧ third T ≫ susp a = c ≫ third U := by
  obtain ⟨r, hr⟩ := genInv T.mor₂
  obtain ⟨s, hs⟩ := genInv (third T)
  obtain ⟨q, hq⟩ := genInv (third U)
  let c : T.obj₃ ⟶ U.obj₃ :=
    (𝟙 _ - third T ≫ s) ≫ r ≫ b ≫ U.mor₂ + third T ≫ susp a ≫ q
  have hc (z : V T.obj₃) :
      c z = U.mor₂ (b (r (z - s (third T z)))) + q (susp a (third T z)) := rfl
  refine ⟨c, ?_, ?_⟩ <;> apply LinearMap.ext <;> intro x
  · change c (T.mor₂ x) = U.mor₂ (b x)
    have h : T.mor₂ (r (T.mor₂ x) - x) = 0 := by
      rw [linear_sub, hr, sub_self]
    obtain ⟨y, hy⟩ := (hT.1 _).mp h
    have H : U.mor₂ (b (r (T.mor₂ x) - x)) = 0 := by
      rw [← hy]
      exact (congrArg (fun z => U.mor₂ z) (point hab y)).trans (vanish hU.1 (a y))
    rw [linear_sub, linear_sub, sub_eq_zero] at H
    rw [hc, vanish hT.2.1, linear_zero s, linear_zero (susp a), linear_zero q,
      sub_zero, add_zero, H]
  · change susp a (third T x) = third U (c x)
    have H : susp U.mor₁ (susp a (third T x)) = 0 := by
      have hh : susp T.mor₁ ≫ susp b = susp a ≫ susp U.mor₁ := by
        rw [← susp_comp, ← susp_comp, hab]
      change (susp a ≫ susp U.mor₁) (third T x) = 0
      rw [← hh, comp_apply, vanish hT.2.2, linear_zero]
    obtain ⟨y, hy⟩ := (hU.2.2 _).mp H
    rw [hc, linear_add, vanish hU.2.1, zero_add, ← hy, hq]

lemma zero_vec {X : Obj} (h : IsZero X) (x : V X) : x = 0 :=
  point (h.eq_of_src (𝟙 X) 0) x

lemma good_id (X : Obj) : good (contractibleTriangle X) := by
  change E (𝟙 X) (0 : X ⟶ 0) ∧ E (0 : X ⟶ 0) (0 : 0 ⟶ X) ∧
    E (0 : 0 ⟶ X) (susp (𝟙 X))
  rw [show susp (𝟙 X) = 𝟙 X from (twist (σ ^ (1 : ℤ))).map_id X]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  · intro x
    exact ⟨fun _ => ⟨0, (zero_vec (isZero_zero Obj) x).symm⟩, fun _ => rfl⟩
  · intro x
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

lemma good_iso (T U : Triangle Obj) (h : good T) (e : U ≅ T) : good U := by
  let a := e.hom
  have : IsIso a.hom₁ := ⟨⟨e.inv.hom₁, congrArg TriangleMorphism.hom₁ e.hom_inv_id,
    congrArg TriangleMorphism.hom₁ e.inv_hom_id⟩⟩
  have : IsIso a.hom₂ := ⟨⟨e.inv.hom₂, congrArg TriangleMorphism.hom₂ e.hom_inv_id,
    congrArg TriangleMorphism.hom₂ e.inv_hom_id⟩⟩
  have : IsIso a.hom₃ := ⟨⟨e.inv.hom₃, congrArg TriangleMorphism.hom₃ e.hom_inv_id,
    congrArg TriangleMorphism.hom₃ e.inv_hom_id⟩⟩
  have s₁ : IsIso ((shiftFunctor Obj (1 : ℤ)).map a.hom₁) := inferInstance
  have : IsIso (susp a.hom₁) := s₁
  have : IsIso (susp a.hom₂) :=
    (inferInstance : IsIso ((shiftFunctor Obj (1 : ℤ)).map a.hom₂))
  have h₃ : third U ≫ susp a.hom₁ = a.hom₃ ≫ third T := a.comm₃
  refine ⟨exact_iso a.comm₁ a.comm₂ h.1, exact_iso a.comm₂ h₃ h.2.1, ?_⟩
  apply exact_iso (a := a.hom₃) (b := susp a.hom₁) (c := susp a.hom₂) h₃ _ h.2.2
  rw [← susp_comp, ← susp_comp, a.comm₁]

instance : Pretriangulated Obj where
  distinguishedTriangles := {T | good T}
  isomorphic_distinguished := fun T h U e => good_iso T U h e
  contractible_distinguished := good_id
  distinguished_cocone_triangle := cone
  rotate_distinguished_triangle := good_rotate
  complete_distinguished_triangle_morphism := good_map

instance : IsTriangulated Obj where
  octahedron_axiom := by
    intro X Y Z A B C f g u h p i hp q j hq r l hr
    subst u
    change A ⟶ X at i
    change B ⟶ Y at j
    change C ⟶ X at l
    change good (Triangle.mk f p i) at hp
    change good (Triangle.mk g q j) at hq
    change good (Triangle.mk (f ≫ g) r l) at hr
    obtain ⟨a₀, ha₀, hi₀⟩ := good_map _ _ hp hr (𝟙 X) g (Category.id_comp _).symm
    obtain ⟨b, hb, hj⟩ := good_map _ _ hr hq f (𝟙 Z) (Category.comp_id _)
    change A ⟶ C at a₀
    change C ⟶ B at b
    change E f p ∧ E p i ∧ E i (susp f) at hp
    change E g q ∧ E q j ∧ E j (susp g) at hq
    change E (f ≫ g) r ∧ E r l ∧ E l (susp (f ≫ g)) at hr
    change p ≫ a₀ = g ≫ r at ha₀
    change i ≫ susp (𝟙 X) = a₀ ≫ l at hi₀
    rw [show susp (𝟙 X) = 𝟙 X from (twist (σ ^ (1 : ℤ))).map_id X, Category.comp_id] at hi₀
    change r ≫ b = 𝟙 Z ≫ q at hb
    rw [Category.id_comp] at hb
    change l ≫ susp f = b ≫ j at hj
    -- Correct the first lift so that the two maps between cones compose to zero.
    obtain ⟨s, hs⟩ := genInv q
    let a : A ⟶ C := a₀ - a₀ ≫ b ≫ s ≫ r
    have ha (x : V A) : a x = a₀ x - r (s (b (a₀ x))) := rfl
    have H₁ (x : V Y) : a₀ (p x) = r (g x) := point ha₀ x
    have H₂ (x : V A) : l (a₀ x) = i x := point hi₀.symm x
    have H₃ (x : V Z) : b (r x) = q x := point hb x
    have H₄ (x : V C) : j (b x) = susp f (l x) := point hj.symm x
    have hab (x : V A) : b (a x) = 0 := by
      obtain ⟨z, hz⟩ := (hq.2.1 (b (a₀ x))).mp (by rw [H₄, H₂, vanish hp.2.2])
      rw [ha, linear_sub, H₃, ← hz, hs, sub_self]
    have ha₁ (x : V Y) : a (p x) = r (g x) := by
      rw [ha, H₁, H₃, vanish hq.1, linear_zero, linear_zero, sub_zero]
    have ha₂ (x : V A) : l (a x) = i x := by
      rw [ha, linear_sub, H₂, vanish hr.2.1, sub_zero]
    have he₁ : p ≫ a = g ≫ r := LinearMap.ext ha₁
    have he₂ : a ≫ l = i := LinearMap.ext ha₂
    have sp : E (susp f) (susp p) := shifted.mpr hp.1
    have H₅ (x : V Y) : susp a (susp p x) = susp r (susp g x) := by
      exact point (by rw [← susp_comp, ← susp_comp, he₁] :
        susp p ≫ susp a = susp g ≫ susp r) x
    have H₆ (x : V A) : susp l (susp a x) = susp i x := by
      exact point (by rw [← susp_comp, he₂] : susp a ≫ susp l = susp i) x
    refine ⟨Octahedron.mk a b he₁ he₂ hb hj ?_⟩
    change E a b ∧ E b (j ≫ susp p) ∧ E (j ≫ susp p) (susp a)
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (hp.2.2 (l x)).mp (by rw [← H₄, hx, linear_zero])
        obtain ⟨z, hz⟩ := (hr.2.1 (x - a y)).mp (by rw [linear_sub, ha₂, hy, sub_self])
        obtain ⟨v, hv⟩ := (hq.1 z).mp (by
          rw [← H₃, hz, linear_sub, hx, hab, sub_zero])
        refine ⟨y + p v, ?_⟩
        rw [linear_add, ha₁, hv, hz, add_sub_cancel]
      · rintro ⟨y, rfl⟩
        exact hab y
    · intro x
      change susp p (j x) = 0 ↔ _
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := (sp (j x)).mp hx
        obtain ⟨z, hz⟩ := (hr.2.2 y).mp (by
          rw [susp_comp, comp_apply, hy, vanish hq.2.2])
        obtain ⟨v, hv⟩ := (hq.2.1 (x - b z)).mp (by
          rw [linear_sub, H₄, hz, hy, sub_self])
        refine ⟨z + r v, ?_⟩
        rw [linear_add, H₃, hv, add_sub_cancel]
      · rintro ⟨y, rfl⟩
        rw [H₄, vanish sp]
    · intro x
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := ((shifted.mpr hp.2.1) x).mp (by rw [← H₆, hx, linear_zero])
        obtain ⟨z, hz⟩ := ((shifted.mpr hr.1) (susp g y)).mp (by rw [← H₅, hy, hx])
        obtain ⟨v, hv⟩ := (hq.2.2 (y - susp f z)).mp (by
          rw [linear_sub, ← comp_apply (susp f), ← susp_comp, hz, sub_self])
        refine ⟨v, ?_⟩
        rw [comp_apply, hv, linear_sub, vanish sp, sub_zero, hy]
      · rintro ⟨y, rfl⟩
        rw [comp_apply, H₅, vanish hq.2.2, linear_zero]

open OMA.S_mo_249033

abbrev U : Obj := ⟨1⟩

lemma vdim (X : Obj) : Module.finrank L (V X) = X.dim := by
  simp

lemma zero_dim (X : Obj) : IsZero X ↔ X.dim = 0 := by
  rw [← vdim, Module.finrank_eq_zero_iff_of_free]
  exact ⟨fun h => ⟨fun x y => (zero_vec h x).trans (zero_vec h y).symm⟩,
    fun h => (IsZero.iff_id_eq_zero X).mpr (LinearMap.ext fun _ => h.elim _ _)⟩

lemma iso_dim {X Y : Obj} (e : X ≅ Y) : X.dim = Y.dim := by
  let l : V X ≃ₗ[L] V Y :=
    { lin e.hom with
      invFun := e.inv
      left_inv := point e.hom_inv_id
      right_inv := point e.inv_hom_id }
  exact (vdim X).symm.trans (l.finrank_eq.trans (vdim Y))

lemma biprod_dim (X Y : Obj) : (X ⊞ Y).dim = X.dim + Y.dim := by
  let M := V X × V Y
  let P : Obj := ⟨Module.finrank L M⟩
  let e : V P ≃ₗ[L] M := (Module.finBasis L M).equivFun.symm
  let f : P ⟶ X := (LinearMap.fst L (V X) (V Y)).comp e.toLinearMap
  let g : P ⟶ Y := (LinearMap.snd L (V X) (V Y)).comp e.toLinearMap
  let s : X ⊞ Y ⟶ P := e.symm.toLinearMap.comp ((lin biprod.fst).prod (lin biprod.snd))
  have hs (x : V (X ⊞ Y)) : e (s x) = ((biprod.fst : X ⊞ Y ⟶ X) x, (biprod.snd : X ⊞ Y ⟶ Y) x) := e.apply_symm_apply _
  have H : P ≅ X ⊞ Y :=
    ⟨biprod.lift f g, s, by
      apply LinearMap.ext
      intro x
      apply e.injective
      change e (s (biprod.lift f g x)) = e x
      rw [hs]
      exact Prod.ext (point (biprod.lift_fst f g) x) (point (biprod.lift_snd f g) x),
     by
      apply biprod.hom_ext <;> rw [Category.assoc]
      · rw [biprod.lift_fst]
        exact LinearMap.ext (fun x => congrArg Prod.fst (hs x))
      · rw [biprod.lift_snd]
        exact LinearMap.ext (fun x => congrArg Prod.snd (hs x))⟩
  rw [← iso_dim H]
  change Module.finrank L (V X × V Y) = _
  rw [Module.finrank_prod, vdim, vdim]

lemma indecomp_dim (X : Obj) : IsIndecomposable Obj X ↔ X.dim = 1 := by
  constructor
  · intro h
    have hn : X.dim ≠ 0 := fun e => h.1 ((zero_dim X).2 e)
    by_contra ht
    let Y : Obj := ⟨X.dim - 1⟩
    have hy : X = (U ⊞ Y) := by
      change Obj.mk X.dim = Obj.mk (U ⊞ Y).dim
      congr 1
      rw [biprod_dim]
      change X.dim = 1 + (X.dim - 1)
      omega
    obtain hz | hz := h.2 U Y ⟨eqToIso hy⟩
    · exact Nat.one_ne_zero ((zero_dim U).1 hz)
    · have hY := (zero_dim Y).1 hz
      change X.dim - 1 = 0 at hY
      omega
  · intro h
    refine ⟨fun hz => by have hZ := (zero_dim X).1 hz; omega, ?_⟩
    rintro Y Z ⟨e⟩
    have he := iso_dim e
    rw [biprod_dim, h] at he
    rw [zero_dim, zero_dim]
    omega

local instance : CoeFun (End U) (fun _ => V U → V U) :=
  ⟨fun f => (lin (X := U) (Y := U) f)⟩

def scalar (a : L) : End U := a • (LinearMap.id : V U →ₗ[L] V U)

@[simp] lemma scalar_apply (a : L) (x : V U) (i : Fin 1) :
    scalar a x i = a * x i := rfl

lemma end_apply (f : End U) (x : V U) (i : Fin 1) :
    f x i = f 1 0 * x i := by
  have hx : x = x 0 • (1 : V U) := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact (mul_one _).symm
  have H := congrFun ((lin f).map_smul (x 0) (1 : V U)) 0
  rw [Subsingleton.elim i (0 : Fin 1), mul_comm]
  exact (congrArg (fun y : V U => f y 0) hx).trans H

def endEquiv : End U ≃+* L where
  toFun f := f 1 0
  invFun := scalar
  left_inv f := LinearMap.ext (fun x => funext (fun i => (end_apply f x i).symm))
  right_inv a := mul_one a
  map_mul' f g := by
    change f (g 1) 0 = _
    exact end_apply f (g 1) 0
  map_add' _ _ := rfl

lemma krull : IsKrullSchmidt Obj := by
  constructor
  · intro X
    let f : Fin X.dim → Obj := fun _ => U
    let p (i : Fin X.dim) : X ⟶ f i :=
      (LinearMap.pi fun _ : Fin 1 => (LinearMap.proj i : V X →ₗ[L] L))
    let s : (⨁ f) ⟶ X := LinearMap.pi fun i => (LinearMap.proj (0 : Fin 1)).comp
      (lin (biproduct.π f i))
    have hs (x : V (⨁ f)) (i : Fin X.dim) : s x i = biproduct.π f i x 0 := rfl
    refine ⟨X.dim, f, fun _ => (indecomp_dim U).2 rfl, ⟨biproduct.lift p, s, ?_, ?_⟩⟩
    · apply LinearMap.ext
      intro x
      funext i
      change s (biproduct.lift p x) i = x i
      rw [hs]
      exact congrFun (point (biproduct.lift_π p i) x) 0
    · apply biproduct.hom_ext
      intro i
      rw [Category.assoc, biproduct.lift_π, Category.id_comp]
      apply LinearMap.ext
      intro x
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      exact hs x i
  · intro X h
    have e : X = U := congrArg Obj.mk ((indecomp_dim X).1 h)
    subst X
    exact endEquiv.symm.isLocalRing

lemma only_one (X : Obj) (h : IsIndecomposable Obj X) : X = U :=
  congrArg Obj.mk ((indecomp_dim X).1 h)

lemma twist_scalar (e : L ≃ₐ[k] L) (a : L) :
    (twist e).map (scalar a) = scalar (e a) := by
  apply LinearMap.ext
  intro x
  funext i
  change e (a * e.symm (x i)) = e a * x i
  rw [map_mul, AlgEquiv.apply_symm_apply]

lemma not_periodic : IsEmpty (shiftFunctor Obj (4 : ℤ) ≅ 𝟭 Obj) := by
  constructor
  intro h
  let u : U ≅ U := h.app U
  have hu : u.hom 1 0 ≠ 0 := by
    intro hz
    have hh : u.hom 1 = 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hz
    have H := point u.hom_inv_id (1 : V U)
    change u.inv (u.hom 1) = 1 at H
    rw [hh, linear_zero] at H
    exact zero_ne_one (congrFun H (0 : Fin 1))
  have he : σ ^ (4 : ℤ) = 1 := by
    ext a
    have H := h.hom.naturality (scalar a)
    change (twist (σ ^ (4 : ℤ))).map (scalar a) ≫ u.hom = u.hom ≫ scalar a at H
    rw [twist_scalar] at H
    have H' := congrFun (point H (1 : V U)) (0 : Fin 1)
    change u.hom (scalar ((σ ^ (4 : ℤ)) a) 1) 0 = scalar a (u.hom 1) 0 at H'
    rw [end_apply u.hom, scalar_apply, scalar_apply] at H'
    change u.hom 1 0 * ((σ ^ (4 : ℤ)) a * 1) = a * u.hom 1 0 at H'
    rw [mul_one, mul_comm a] at H'
    exact mul_left_cancel₀ hu H'
  have hn : orderOf σ = 3 :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k L).trans (GaloisField.finrank 2 (by decide))
  have hd : orderOf σ ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by exact_mod_cast he)
  rw [hn] at hd
  norm_num at hd

end
end OMA_Helpers

open OMA_Helpers OMA.S_mo_249033 in
theorem OMA.solution : type_of% @OMA.S_mo_249033.main := by
  classical
  refine ⟨k, inferInstance, Obj, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, krull, ?_, ?_, not_periodic⟩
  · intro X Y
    change Module.Finite k (V X →ₗ[L] V Y)
    infer_instance
  · exact ⟨{U}, fun X h => ⟨U, Finset.mem_singleton_self _, ⟨eqToIso (only_one X h)⟩⟩⟩
  · exact fun X => ⟨1, by decide, by decide, ⟨Iso.refl X⟩⟩
