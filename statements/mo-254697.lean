import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Could `RHom(A, -)` distinguish non-quasi-equivalent dg-categories?

Source: https://mathoverflow.net/questions/254697

For two small differential graded categories `A` and `B` over the base field `ℂ`, Toën's derived
internal hom `RHom(A, B)` is characterized in the homotopy category `Hqe` (obtained from `dg-Cat`
by formally inverting all quasi-equivalences) by a natural bijection

  `[C ⊗^L A, B] ≃ [C, RHom(A, B)]`

for every `C` in `Hqe`. If `B ≃ C` in `Hqe`, then `RHom(A, B) ≃ RHom(A, C)` in `Hqe` for every
dg-category `A`. This file formalizes the converse question: for small `ℂ`-dg-categories `A`, `B`,
`C` with `A` not quasi-equivalent to the empty dg-category, does `RHom(A, B) ≃ RHom(A, C)` in
`Hqe` imply `B ≃ C` in `Hqe`?
-/

open CategoryTheory

namespace OMA.S_mo_254697

/-- Koszul sign `(-1)^p` in `ℂ` associated to an integer degree `p`. -/
noncomputable def koszulSign (p : ℤ) : ℂ :=
  (-1 : ℂ) ^ p

/-- A `ℤ`-graded cochain complex of `ℂ`-vector spaces with differential `d^n : V^n → V^{n+1}`
satisfying `d^{n+1} ∘ d^n = 0`. -/
structure CochainVec where
  V : ℤ → Type
  addGrp : ∀ n : ℤ, AddCommGroup (V n)
  mod : ∀ n : ℤ, Module ℂ (V n)
  d : ∀ n : ℤ, @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (V n) (V (n + 1))
    (addGrp n).toAddCommMonoid (addGrp (n + 1)).toAddCommMonoid (mod n) (mod (n + 1))
  d_comp_d : ∀ (n : ℤ) (x : V n), d (n + 1) (d n x) = 0

instance instCochainAddCommGroup (K : CochainVec) (n : ℤ) : AddCommGroup (K.V n) :=
  K.addGrp n

instance instCochainModule (K : CochainVec) (n : ℤ) : Module ℂ (K.V n) :=
  K.mod n

/-- Transport an element of `K.V m` to `K.V n` along a degree equality `m = n`. -/
def degCast (K : CochainVec) {m n : ℤ} (h : m = n) : K.V m → K.V n :=
  fun x => Eq.rec (motive := fun t _ => K.V t) x h

/-- A degree-`0` cochain map between `ℤ`-graded cochain complexes of `ℂ`-vector spaces. -/
structure CochainMap (K L : CochainVec) where
  f : ∀ n : ℤ, K.V n →ₗ[ℂ] L.V n
  comm : ∀ (n : ℤ) (x : K.V n), f (n + 1) (K.d n x) = L.d n (f n x)

/-- Identity cochain map. -/
def CochainMap.id (K : CochainVec) : CochainMap K K where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of cochain maps. -/
def CochainMap.comp {K L M : CochainVec} (g : CochainMap L M) (f : CochainMap K L) :
    CochainMap K M where
  f n := (g.f n).comp (f.f n)
  comm n x := (congrArg (g.f (n + 1)) (f.comm n x)).trans (g.comm n (f.f n x))

/-- A cochain map `φ : K → L` is a quasi-isomorphism if the induced map on every cohomology group
`H^{m+1}(K) = ker(d^{m+1}) / im(d^m) → H^{m+1}(L) = ker(d^{m+1}) / im(d^m)` is both injective and
surjective (as `m` ranges over `ℤ`, `m + 1` ranges over all integer degrees). -/
def IsQuasiIso {K L : CochainVec} (φ : CochainMap K L) : Prop :=
  (∀ (m : ℤ) (x : K.V (m + 1)),
    K.d (m + 1) x = 0 →
    (∃ y : L.V m, L.d m y = φ.f (m + 1) x) →
    ∃ x₀ : K.V m, K.d m x₀ = x) ∧
  (∀ (m : ℤ) (z : L.V (m + 1)),
    L.d (m + 1) z = 0 →
    ∃ (x : K.V (m + 1)) (y : L.V m), K.d (m + 1) x = 0 ∧ φ.f (m + 1) x + L.d m y = z)

/-- A small differential graded category over `ℂ`. -/
structure DGCat where
  Obj : Type
  hom : Obj → Obj → CochainVec
  id : ∀ x : Obj, (hom x x).V 0
  d_id : ∀ x : Obj, (hom x x).d 0 (id x) = 0
  comp : ∀ {x y z : Obj} (p q : ℤ),
    (hom y z).V p →ₗ[ℂ] (hom x y).V q →ₗ[ℂ] (hom x z).V (p + q)
  d_comp : ∀ {x y z : Obj} (p q : ℤ) (g : (hom y z).V p) (f : (hom x y).V q),
    (hom x z).d (p + q) (comp p q g f) =
      degCast (hom x z) (add_right_comm p 1 q) (comp (p + 1) q ((hom y z).d p g) f) +
        koszulSign p •
          degCast (hom x z) (add_assoc p q 1).symm (comp p (q + 1) g ((hom x y).d q f))
  comp_assoc : ∀ {w x y z : Obj} (r p q : ℤ)
    (h : (hom y z).V r) (g : (hom x y).V p) (f : (hom w x).V q),
    degCast (hom w z) (add_assoc r p q) (comp (r + p) q (comp r p h g) f) =
      comp r (p + q) h (comp p q g f)
  id_comp : ∀ {x y : Obj} (q : ℤ) (f : (hom x y).V q),
    degCast (hom x y) (zero_add q) (comp 0 q (id y) f) = f
  comp_id : ∀ {x y : Obj} (p : ℤ) (g : (hom x y).V p),
    degCast (hom x y) (add_zero p) (comp p 0 g (id x)) = g

/-- A dg-functor between small `ℂ`-dg-categories. -/
structure DGFunctor (A B : DGCat) where
  obj : A.Obj → B.Obj
  map : ∀ x y : A.Obj, CochainMap (A.hom x y) (B.hom (obj x) (obj y))
  map_id : ∀ x : A.Obj, (map x x).f 0 (A.id x) = B.id (obj x)
  map_comp : ∀ {x y z : A.Obj} (p q : ℤ) (g : (A.hom y z).V p) (f : (A.hom x y).V q),
    (map x z).f (p + q) (A.comp p q g f) =
      B.comp p q ((map y z).f p g) ((map x y).f q f)

/-- Identity dg-functor. -/
def DGFunctor.id (A : DGCat) : DGFunctor A A where
  obj x := x
  map x y := CochainMap.id (A.hom x y)
  map_id _ := rfl
  map_comp _ _ _ _ := rfl

/-- Composition of dg-functors in diagrammatic order. -/
def DGFunctor.comp {A B C : DGCat} (F : DGFunctor A B) (G : DGFunctor B C) : DGFunctor A C where
  obj x := G.obj (F.obj x)
  map x y := CochainMap.comp (G.map (F.obj x) (F.obj y)) (F.map x y)
  map_id x :=
    (congrArg ((G.map (F.obj x) (F.obj x)).f 0) (F.map_id x)).trans (G.map_id (F.obj x))
  map_comp p q g f :=
    (congrArg ((G.map _ _).f (p + q)) (F.map_comp p q g f)).trans
      (G.map_comp p q ((F.map _ _).f p g) ((F.map _ _).f q f))

instance instCategoryDGCat : Category DGCat where
  Hom A B := DGFunctor A B
  id A := DGFunctor.id A
  comp F G := DGFunctor.comp F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The empty `ℂ`-dg-category (with empty type of objects). -/
def emptyDGCat : DGCat where
  Obj := PEmpty
  hom x := x.elim
  id x := x.elim
  d_id x := x.elim
  comp {x} := x.elim
  d_comp {x} := x.elim
  comp_assoc {w} := w.elim
  id_comp {x} := x.elim
  comp_id {x} := x.elim

/-- Coboundary relation identifying degree-`0` cocycles in the homotopy category `H^0(A)`. -/
def CochainHomotopic0 (A : DGCat) {x y : A.Obj} (f g : (A.hom x y).V 0) : Prop :=
  ∃ h : (A.hom x y).V (-1),
    degCast (A.hom x y) (neg_add_cancel 1) ((A.hom x y).d (-1) h) = f - g

/-- Isomorphism of objects `x` and `y` in the zeroth cohomology category `H^0(A)`. -/
def IsH0Iso (A : DGCat) (x y : A.Obj) : Prop :=
  ∃ (u : (A.hom x y).V 0) (v : (A.hom y x).V 0),
    (A.hom x y).d 0 u = 0 ∧
    (A.hom y x).d 0 v = 0 ∧
    CochainHomotopic0 A (degCast (A.hom x x) (zero_add 0) (A.comp 0 0 v u)) (A.id x) ∧
    CochainHomotopic0 A (degCast (A.hom y y) (zero_add 0) (A.comp 0 0 u v)) (A.id y)

/-- A dg-functor `F : A ⟶ B` is a quasi-equivalence if it induces quasi-isomorphisms on all
morphism complexes and is essentially surjective on `H^0`. -/
def IsQuasiEquivalence {A B : DGCat} (F : A ⟶ B) : Prop :=
  (∀ x y : A.Obj, IsQuasiIso (F.map x y)) ∧
  (∀ y : B.Obj, ∃ x : A.Obj, IsH0Iso B (F.obj x) y)

/-- The class of quasi-equivalences in `DGCat`. -/
def quasiEquiv : MorphismProperty DGCat :=
  fun _ _ F => IsQuasiEquivalence F

/-- The homotopy category `Hqe` of small `ℂ`-dg-categories obtained by inverting all
quasi-equivalences. -/
abbrev Hqe : Type 1 :=
  quasiEquiv.Localization

/-- Canonical localization functor `DGCat ⥤ Hqe`. -/
def toHqe : DGCat ⥤ Hqe :=
  quasiEquiv.Q

/-- Equivalence `A ≃ B` in `Hqe` (existence of an isomorphism between `A` and `B` in `Hqe`). -/
def HqeEquiv (A B : DGCat) : Prop :=
  Nonempty (toHqe.obj A ≅ toHqe.obj B)

/-- Bidegrees `(p, q) : ℤ × ℤ` of total degree `n`. -/
abbrev Bideg (n : ℤ) : Type :=
  {pq : ℤ × ℤ // pq.1 + pq.2 = n}

/-- Degree-`n` space `⨁_{p+q=n} K^p ⊗_ℂ L^q` of the tensor product of two cochain complexes. -/
abbrev TensorSpace (K L : CochainVec) (n : ℤ) : Type :=
  DirectSum (Bideg n) (fun s => TensorProduct ℂ (K.V s.1.1) (L.V s.1.2))

/-- Canonical inclusion of the `(p, q)`-summand `K^p ⊗_ℂ L^q` into `TensorSpace K L n`. -/
noncomputable def tensorIncl (K L : CochainVec) {n p q : ℤ} (h : p + q = n) :
    TensorProduct ℂ (K.V p) (L.V q) →ₗ[ℂ] TensorSpace K L n :=
  DirectSum.lof ℂ (Bideg n) (fun s => TensorProduct ℂ (K.V s.1.1) (L.V s.1.2)) ⟨(p, q), h⟩

/-- Characterization of the Koszul-signed tensor product bifunctor `- ⊗_ℂ - : DGCat ⥤ DGCat ⥤ DGCat`
and its induced derived tensor product `- ⊗^L - : Hqe ⥤ Hqe ⥤ Hqe` along `toHqe : DGCat ⥤ Hqe`
(over the field `ℂ`, every cochain complex of `ℂ`-vector spaces is flat, so `- ⊗_ℂ -` preserves
quasi-equivalences in both variables and descends directly to `- ⊗^L -` on `Hqe`). -/
structure DerivedTensorProduct (Lten : Hqe ⥤ Hqe ⥤ Hqe) where
  ten : DGCat ⥤ DGCat ⥤ DGCat
  objEquiv : ∀ (A B : DGCat), ((ten.obj A).obj B).Obj ≃ A.Obj × B.Obj
  homEquiv : ∀ (A B : DGCat) (x y : ((ten.obj A).obj B).Obj) (n : ℤ),
    (((ten.obj A).obj B).hom x y).V n ≃ₗ[ℂ]
      TensorSpace (A.hom (objEquiv A B x).1 (objEquiv A B y).1)
        (B.hom (objEquiv A B x).2 (objEquiv A B y).2) n
  hom_d : ∀ (A B : DGCat) (x y : ((ten.obj A).obj B).Obj) {n p q : ℤ} (h : p + q = n)
    (u : (A.hom (objEquiv A B x).1 (objEquiv A B y).1).V p)
    (v : (B.hom (objEquiv A B x).2 (objEquiv A B y).2).V q),
    homEquiv A B x y (n + 1)
      ((((ten.obj A).obj B).hom x y).d n
        ((homEquiv A B x y n).symm (tensorIncl _ _ h (TensorProduct.tmul ℂ u v)))) =
      tensorIncl _ _ ((add_right_comm p 1 q).trans (congrArg (· + 1) h))
        (TensorProduct.tmul ℂ ((A.hom _ _).d p u) v) +
      koszulSign p •
        tensorIncl _ _ ((add_assoc p q 1).symm.trans (congrArg (· + 1) h))
          (TensorProduct.tmul ℂ u ((B.hom _ _).d q v))
  hom_id : ∀ (A B : DGCat) (x : ((ten.obj A).obj B).Obj),
    homEquiv A B x x 0 (((ten.obj A).obj B).id x) =
      tensorIncl _ _ (zero_add 0)
        (TensorProduct.tmul ℂ (A.id (objEquiv A B x).1) (B.id (objEquiv A B x).2))
  hom_comp : ∀ (A B : DGCat) (x y z : ((ten.obj A).obj B).Obj)
    {p q p₁ q₁ p₂ q₂ : ℤ} (h₁ : p₁ + q₁ = p) (h₂ : p₂ + q₂ = q)
    (g₁ : (A.hom (objEquiv A B y).1 (objEquiv A B z).1).V p₁)
    (g₂ : (B.hom (objEquiv A B y).2 (objEquiv A B z).2).V q₁)
    (f₁ : (A.hom (objEquiv A B x).1 (objEquiv A B y).1).V p₂)
    (f₂ : (B.hom (objEquiv A B x).2 (objEquiv A B y).2).V q₂),
    homEquiv A B x z (p + q)
      (((ten.obj A).obj B).comp p q
        ((homEquiv A B y z p).symm (tensorIncl _ _ h₁ (TensorProduct.tmul ℂ g₁ g₂)))
        ((homEquiv A B x y q).symm (tensorIncl _ _ h₂ (TensorProduct.tmul ℂ f₁ f₂)))) =
      koszulSign (q₁ * p₂) •
        tensorIncl _ _
          ((add_add_add_comm p₁ q₁ p₂ q₂).symm.trans (congrArg₂ (· + ·) h₁ h₂))
          (TensorProduct.tmul ℂ (A.comp p₁ p₂ g₁ f₁) (B.comp q₁ q₂ g₂ f₂))
  map_obj : ∀ {A₁ A₂ B₁ B₂ : DGCat} (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂)
    (x : ((ten.obj A₁).obj B₁).Obj),
    objEquiv A₂ B₂ ((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).obj x) =
      (F.obj (objEquiv A₁ B₁ x).1, G.obj (objEquiv A₁ B₁ x).2)
  map_tmul : ∀ {A₁ A₂ B₁ B₂ : DGCat} (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂)
    (x y : ((ten.obj A₁).obj B₁).Obj) {n p q : ℤ} (h : p + q = n)
    (u : (A₁.hom (objEquiv A₁ B₁ x).1 (objEquiv A₁ B₁ y).1).V p)
    (v : (B₁.hom (objEquiv A₁ B₁ x).2 (objEquiv A₁ B₁ y).2).V q),
    homEquiv A₂ B₂
      ((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).obj x)
      ((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).obj y) n
      (((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).map x y).f n
        ((homEquiv A₁ B₁ x y n).symm (tensorIncl _ _ h (TensorProduct.tmul ℂ u v)))) =
      tensorIncl _ _ h
        (TensorProduct.tmul ℂ
          (Eq.rec (motive := fun ab _ =>
              (A₂.hom ab.1
                (objEquiv A₂ B₂ ((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).obj y)).1).V p)
            (Eq.rec (motive := fun cd _ =>
                (A₂.hom (F.obj (objEquiv A₁ B₁ x).1) cd.1).V p)
              ((F.map _ _).f p u) (map_obj F G y).symm)
            (map_obj F G x).symm)
          (Eq.rec (motive := fun ab _ =>
              (B₂.hom ab.2
                (objEquiv A₂ B₂ ((((ten.map F).app B₁) ≫ (ten.obj A₂).map G).obj y)).2).V q)
            (Eq.rec (motive := fun cd _ =>
                (B₂.hom (G.obj (objEquiv A₁ B₁ x).2) cd.2).V q)
              ((G.map _ _).f q v) (map_obj F G y).symm)
            (map_obj F G x).symm))
  preserves_quasiEquiv : ∀ {A₁ A₂ B₁ B₂ : DGCat} (F : A₁ ⟶ A₂) (G : B₁ ⟶ B₂),
    IsQuasiEquivalence F → IsQuasiEquivalence G →
      IsQuasiEquivalence (((ten.map F).app B₁) ≫ (ten.obj A₂).map G)
  hqeIso : ∀ (C A : DGCat),
    (Lten.obj (toHqe.obj C)).obj (toHqe.obj A) ≅ toHqe.obj ((ten.obj C).obj A)
  hqeIso_natural : ∀ {C₁ C₂ A₁ A₂ : DGCat} (F : C₁ ⟶ C₂) (G : A₁ ⟶ A₂),
    ((Lten.map (toHqe.map F)).app (toHqe.obj A₁) ≫
        (Lten.obj (toHqe.obj C₂)).map (toHqe.map G)) ≫
      (hqeIso C₂ A₂).hom =
      (hqeIso C₁ A₁).hom ≫ toHqe.map (((ten.map F).app A₁) ≫ (ten.obj C₂).map G)

/-- Predicate asserting that `Lten : Hqe ⥤ Hqe ⥤ Hqe` is a derived tensor product on `Hqe`. -/
def IsDerivedTensorProduct (Lten : Hqe ⥤ Hqe ⥤ Hqe) : Prop :=
  Nonempty (DerivedTensorProduct Lten)

/-- Witness that `RHomAB` is Toën's derived internal hom `RHom(A, B)` in `Hqe`, equipped with a
bijection `[C ⊗^L A, B] ≃ [C, RHom(A, B)]` of hom-sets in `Hqe` natural in `C : Hqe`. -/
structure DerivedInternalHom (Lten : Hqe ⥤ Hqe ⥤ Hqe) (A B RHomAB : DGCat) where
  homEquiv : ∀ C : Hqe,
    ((Lten.obj C).obj (toHqe.obj A) ⟶ toHqe.obj B) ≃ (C ⟶ toHqe.obj RHomAB)
  natural : ∀ {C₁ C₂ : Hqe} (f : C₁ ⟶ C₂)
    (g : (Lten.obj C₂).obj (toHqe.obj A) ⟶ toHqe.obj B),
    homEquiv C₁ ((Lten.map f).app (toHqe.obj A) ≫ g) = f ≫ homEquiv C₂ g

/-- Predicate asserting that `RHomAB` represents `RHom(A, B)` in `Hqe` with respect to `Lten`. -/
def IsDerivedInternalHom (Lten : Hqe ⥤ Hqe ⥤ Hqe) (A B RHomAB : DGCat) : Prop :=
  Nonempty (DerivedInternalHom Lten A B RHomAB)

/-- Does `RHom(A, B) ≃ RHom(A, C)` in `Hqe` (for `A` not equivalent in `Hqe` to the empty
dg-category) imply `B ≃ C` in `Hqe`? -/
theorem main :
    ∀ (Lten : Hqe ⥤ Hqe ⥤ Hqe),
      IsDerivedTensorProduct Lten →
      ∀ (A B C RHomAB RHomAC : DGCat),
        ¬ HqeEquiv A emptyDGCat →
        IsDerivedInternalHom Lten A B RHomAB →
        IsDerivedInternalHom Lten A C RHomAC →
        HqeEquiv RHomAB RHomAC →
        HqeEquiv B C := by
  sorry

end OMA.S_mo_254697
