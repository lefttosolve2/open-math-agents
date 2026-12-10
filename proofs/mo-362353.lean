import OMAStatements.S_mo_362353

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory TensorProduct

universe u

namespace MO362353
noncomputable section

structure Paired (R : Type u) [CommRing R] where
  M : ModuleCat.{u} R
  tests : Submodule R (M →ₗ[R] R)

namespace Paired

variable {R : Type u} [CommRing R]

def maps (X Y : Paired R) : Submodule R (X.M →ₗ[R] Y.M) where
  carrier := {f | ∀ p ∈ Y.tests, p.comp f ∈ X.tests}
  zero_mem' := by intro p hp; simp
  add_mem' := by
    intro f g hf hg p hp
    rw [LinearMap.comp_add]
    exact X.tests.add_mem (hf p hp) (hg p hp)
  smul_mem' := by
    intro a f hf p hp
    rw [LinearMap.comp_smul]
    exact X.tests.smul_mem a (hf p hp)

instance : Category (Paired R) where
  Hom X Y := maps X Y
  id X := ⟨LinearMap.id, fun p hp => by simp only [LinearMap.comp_id]; exact hp⟩
  comp f g := ⟨g.val.comp f.val, fun p hp => f.property _ (g.property _ hp)⟩
  id_comp f := by apply Subtype.ext; exact LinearMap.comp_id _
  comp_id f := by apply Subtype.ext; exact LinearMap.id_comp _
  assoc f g h := by rfl

abbrev lin {X Y : Paired R} (f : X ⟶ Y) : X.M →ₗ[R] Y.M := f.val

lemma q7 {X Y : Paired R} (f g : X ⟶ Y)
    (h : ∀ x, lin f x = lin g x) : f = g :=
  Subtype.ext (LinearMap.ext h)

instance : Preadditive (Paired R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (maps X Y))
  add_comp _ _ _ f g h := q7 _ _ (fun x => map_add (lin h) (lin f x) (lin g x))
  comp_add _ _ _ _ _ _ := rfl

abbrev qs : Paired R ⥤ ModuleCat.{u} R where
  obj := Paired.M
  map f := ModuleCat.ofHom (lin f)

instance : (qs (R := R)).Faithful where
  map_injective h := Subtype.ext (congrArg ModuleCat.Hom.hom h)

instance : (qs (R := R)).Additive where
  map_add := by intros; rfl

def q5 {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (y : Y) : X →ₗ[R] R :=
  p.comp ((TensorProduct.mk R X Y).flip y)

def q4 {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (x : X) : Y →ₗ[R] R :=
  p.comp (TensorProduct.mk R X Y x)

@[simp] lemma qQ {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (y : Y) (x : X) :
    q5 p y x = p (x ⊗ₜ[R] y) := rfl

@[simp] lemma qP {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (x : X) (y : Y) :
    q4 p x y = p (x ⊗ₜ[R] y) := rfl

abbrev tensor (X Y : Paired R) : Paired R where
  M := ModuleCat.of R (X.M ⊗[R] Y.M)
  tests :=
    { carrier := {p | (∀ y : Y.M, q5 p y ∈ X.tests) ∧ (∀ x : X.M, q4 p x ∈ Y.tests)}
      zero_mem' := by constructor <;> intro x <;> simp [q5, q4]
      add_mem' := by
        intro p q hp hq
        exact ⟨fun y => X.tests.add_mem (hp.1 y) (hq.1 y),
          fun x => Y.tests.add_mem (hp.2 x) (hq.2 x)⟩
      smul_mem' := by
        intro a p hp
        exact ⟨fun y => X.tests.smul_mem a (hp.1 y),
          fun x => Y.tests.smul_mem a (hp.2 x)⟩ }

def qv {X X' Y Y' : Paired R} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  ⟨TensorProduct.map (lin f) (lin g), by
    intro p hp
    constructor
    · intro y
      have h : q5 (p.comp (TensorProduct.map (lin f) (lin g))) y =
          (q5 p (lin g y)).comp (lin f) := LinearMap.ext (by intro x; simp)
      rw [h]
      exact f.property _ (hp.1 _)
    · intro x
      have h : q4 (p.comp (TensorProduct.map (lin f) (lin g))) x =
          (q4 p (lin f x)).comp (lin g) := LinearMap.ext (by intro y; simp)
      rw [h]
      exact g.property _ (hp.2 _)⟩

abbrev unit : Paired R where
  M := ModuleCat.of R R
  tests := ⊤

lemma qB {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (p : (X ⊗[R] (Y ⊗[R] Z)) →ₗ[R] R)
    (S : Submodule R (X →ₗ[R] R)) (h : ∀ y z, q5 p (y ⊗ₜ[R] z) ∈ S)
    (w : Y ⊗[R] Z) : q5 p w ∈ S := by
  induction w using TensorProduct.induction_on with
  | zero =>
    have h₀ : q5 p 0 = 0 := LinearMap.ext (by intro x; simp)
    rw [h₀]; exact S.zero_mem
  | tmul y z => exact h y z
  | add a b ha hb =>
    have hadd : q5 p (a + b) = q5 p a + q5 p b :=
      LinearMap.ext (by intro x; simp [TensorProduct.tmul_add])
    exact hadd ▸ S.add_mem ha hb

lemma qA {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (p : ((X ⊗[R] Y) ⊗[R] Z) →ₗ[R] R)
    (S : Submodule R (Z →ₗ[R] R)) (h : ∀ x y, q4 p (x ⊗ₜ[R] y) ∈ S)
    (w : X ⊗[R] Y) : q4 p w ∈ S := by
  induction w using TensorProduct.induction_on with
  | zero =>
    have h₀ : q4 p 0 = 0 := LinearMap.ext (by intro x; simp)
    rw [h₀]; exact S.zero_mem
  | tmul x y => exact h x y
  | add a b ha hb =>
    have hadd : q4 p (a + b) = q4 p a + q4 p b :=
      LinearMap.ext (by intro x; simp [TensorProduct.add_tmul])
    exact hadd ▸ S.add_mem ha hb

def q9 {X Y : Paired R} (e : X.M ≃ₗ[R] Y.M)
    (h : ∀ p ∈ Y.tests, p.comp e.toLinearMap ∈ X.tests)
    (k : ∀ p ∈ X.tests, p.comp e.symm.toLinearMap ∈ Y.tests) : X ≅ Y where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, k⟩
  hom_inv_id := q7 _ _ e.symm_apply_apply
  inv_hom_id := q7 _ _ e.apply_symm_apply

def assoc (X Y Z : Paired R) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) := by
  apply q9 (TensorProduct.assoc R X.M Y.M Z.M)
  · intro p hp
    constructor
    · intro z
      constructor
      · intro y
        convert hp.1 (y ⊗ₜ[R] z) using 1
        ext x; rfl
      · intro x
        convert (hp.2 x).1 z using 1
        ext y; rfl
    · apply qA
      intro x y
      convert (hp.2 x).2 y using 1
      ext z; rfl
  · intro p hp
    constructor
    · apply qB
      intro y z
      convert (hp.1 z).1 y using 1
      ext x; rfl
    · intro x
      constructor
      · intro z
        convert (hp.1 z).2 x using 1
        ext y; rfl
      · intro y
        convert hp.2 (x ⊗ₜ[R] y) using 1
        ext z; rfl

def qR (X : Paired R) : tensor unit X ≅ X := by
  apply q9 (TensorProduct.lid R X.M)
  · intro p hp
    constructor
    · intro; exact Submodule.mem_top
    · intro r
      convert X.tests.smul_mem r hp using 1
      ext x
      change p (r • x) = r * p x
      exact map_smul p r x
  · intro p hp
    convert hp.2 (1 : R) using 1
    ext x
    rfl

def qO (X : Paired R) : tensor X unit ≅ X := by
  apply q9 (TensorProduct.rid R X.M)
  · intro p hp
    constructor
    · intro r
      convert X.tests.smul_mem r hp using 1
      ext x
      change p (r • x) = r * p x
      exact map_smul p r x
    · intro; exact Submodule.mem_top
  · intro p hp
    convert hp.1 (1 : R) using 1
    ext x
    rfl

instance : MonoidalCategoryStruct (Paired R) where
  tensorObj := tensor
  whiskerLeft X _ _ f := qv (𝟙 X) f
  whiskerRight f Y := qv f (𝟙 Y)
  tensorHom := qv
  tensorUnit := unit
  associator := assoc
  leftUnitor := qR
  rightUnitor := qO

def qI : Monoidal.InducingFunctorData (qs (R := R)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; simp [Iso.refl]; rfl
  whiskerRight_eq := by intros; simp [Iso.refl]; rfl
  tensorHom_eq := by intros; simp [Iso.refl]; rfl
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

instance : MonoidalCategory (Paired R) := Monoidal.induced qs qI

instance : (qs (R := R)).Monoidal := Monoidal.fromInducedMonoidal qs qI

instance : MonoidalPreadditive (Paired R) := monoidalPreadditive_of_faithful qs

end Paired
end
end MO362353
namespace MO362353.Paired
noncomputable section

variable {R : Type u} [CommRing R]

def qn {X Y : Paired R} (x : X.M) (p : Y.tests) : maps X Y →ₗ[R] R where
  toFun f := p.val (lin f x)
  map_add' f g := map_add p.val (lin f x) (lin g x)
  map_smul' a f := map_smul p.val a (lin f x)

abbrev internal (X Y : Paired R) : Paired R where
  M := ModuleCat.of R (maps X Y)
  tests := Submodule.span R (Set.range (fun xp : X.M × Y.tests => qn xp.1 xp.2))

lemma qi {X Y : Paired R} (x : X.M) (p : Y.tests) :
    qn x p ∈ (internal X Y).tests :=
  Submodule.subset_span ⟨(x, p), rfl⟩

lemma qq {S T : Paired R} (f : S.M →ₗ[R] T.M) {G : Set (T.M →ₗ[R] R)}
    (hT : T.tests = Submodule.span R G)
    (h : ∀ p ∈ G, p.comp f ∈ S.tests) : ∀ p ∈ T.tests, p.comp f ∈ S.tests := by
  intro p hp
  rw [hT] at hp
  let pull : (T.M →ₗ[R] R) →ₗ[R] (S.M →ₗ[R] R) :=
    { toFun := fun q => q.comp f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : Submodule.span R G ≤ S.tests.comap pull := Submodule.span_le.mpr h
  exact hle hp

def qH (X : Paired R) {Y Z : Paired R} (g : Y ⟶ Z) :
    internal X Y ⟶ internal X Z := by
  let lift : (internal X Y).M →ₗ[R] (internal X Z).M :=
    { toFun := fun f => f ≫ g
      map_add' := fun f h => Preadditive.add_comp X Y Z f h g
      map_smul' := fun a f => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine ⟨lift, qq lift rfl ?_⟩
  rintro _ ⟨⟨x, p⟩, rfl⟩
  exact qi x ⟨p.val.comp (lin g), g.property _ p.property⟩

abbrev qk (X : Paired R) : Paired R ⥤ Paired R where
  obj Y := internal X Y
  map g := qH X g
  map_id Y := q7 _ _ (by
    intro f
    change f ≫ 𝟙 Y = f
    exact Category.comp_id (show X ⟶ Y from f))
  map_comp f g := q7 _ _ (by
    intro h
    change h ≫ (f ≫ g) = (h ≫ f) ≫ g
    exact (Category.assoc h f g).symm)

def curry {X Y Z : Paired R} (f : tensor X Y ⟶ Z) : Y ⟶ internal X Z := by
  let raw : Y.M →ₗ[R] X.M →ₗ[R] Z.M :=
    (LinearMap.compr₂ (TensorProduct.mk R X.M Y.M) (lin f)).flip
  let lift : Y.M →ₗ[R] (internal X Z).M := raw.codRestrict (maps X Z) (by
    intro y p hp
    exact (f.property p hp).1 y)
  refine ⟨lift, qq lift rfl ?_⟩
  rintro _ ⟨⟨x, p⟩, rfl⟩
  exact (f.property p.val p.property).2 x

def qM {X Y Z : Paired R} (f : Y ⟶ internal X Z) : tensor X Y ⟶ Z := by
  let raw : Y.M →ₗ[R] X.M →ₗ[R] Z.M := (maps X Z).subtype.comp (lin f)
  let lift := TensorProduct.lift raw.flip
  refine ⟨lift, ?_⟩
  intro p hp
  constructor
  · intro y
    have h : q5 (p.comp lift) y = p.comp (lin (lin f y)) :=
      LinearMap.ext (by intro x; simp [lift, raw])
    rw [h]
    exact (lin f y).property p hp
  · intro x
    have h : q4 (p.comp lift) x = (qn x ⟨p, hp⟩).comp (lin f) :=
      LinearMap.ext (by intro y; simp [lift, raw, qn])
    rw [h]
    exact f.property _ (qi x ⟨p, hp⟩)

@[simp] lemma qo {X Y Z : Paired R} (f : tensor X Y ⟶ Z) (x : X.M) (y : Y.M) :
    lin (lin (curry f) y) x = lin f (x ⊗ₜ[R] y) := rfl

@[simp] lemma qp {X Y Z : Paired R} (f : Y ⟶ internal X Z) (x : X.M) (y : Y.M) :
    lin (qM f) (x ⊗ₜ[R] y) = lin (lin f y) x := rfl

lemma qe {X Y Z : Paired R} (f g : tensor X Y ⟶ Z)
    (h : ∀ x y, lin f (x ⊗ₜ[R] y) = lin g (x ⊗ₜ[R] y)) : f = g :=
  Subtype.ext (TensorProduct.ext' h)

def homEquiv (X Y Z : Paired R) : (tensor X Y ⟶ Z) ≃ (Y ⟶ internal X Z) where
  toFun := curry
  invFun := qM
  left_inv f := qe _ _ (by
    intro x y
    rw [qp, qo])
  right_inv f := q7 _ _ (fun y => q7 _ _ (by
    intro x
    rw [qo, qp]))

def qz (X : Paired R) : Adjunction.CoreHomEquiv (tensorLeft X) (qk X) where
  homEquiv Y Z := by
    change (tensor X Y ⟶ Z) ≃ (Y ⟶ internal X Z)
    exact homEquiv X Y Z
  homEquiv_naturality_left_symm := by
    intros
    apply qe
    intro x y
    rfl
  homEquiv_naturality_right := by
    intros
    apply q7
    intro y
    apply q7
    intro x
    rfl

instance : MonoidalClosed (Paired R) where
  closed X := ⟨qk X, Adjunction.mkOfHomEquiv (qz X)⟩

lemma qS {X Y Z : Paired R} (f : tensor X Y ⟶ Z) :
    MonoidalClosed.curry (A := X) (X := Z) (Y := Y) f =
      (show Y ⟶ (ihom X).obj Z from curry f) := by
  change (Adjunction.mkOfHomEquiv (qz X)).homEquiv Y Z f = _
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end
end MO362353.Paired
namespace MO362353
noncomputable section

open Paired

variable {A : Type u} [Ring A] [StarRing A]

abbrev q0 (A : Type u) := Fin 3 → A

abbrev q2 (A : Type u) [Ring A] := TrivSqZeroExt ℤ (q0 A)

instance : Module ℤᵐᵒᵖ (q0 A) :=
  Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom

instance : IsCentralScalar ℤ (q0 A) where
  op_smul_eq_smul _ _ := rfl

def qN (A : Type u) [Ring A] : q2 A →+* ℤ where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Module (q2 A) (q0 A) := Module.compHom _ (qN A)

def next (i : Fin 3) : Fin 3 := i + 1

lemma qc : ∀ i : Fin 3, next i ≠ i := by decide
lemma qh : ∀ i : Fin 3, next (next i) ≠ i := by decide
lemma qx : ∀ i : Fin 3, next (next (next i)) = i := by decide

def vec (i : Fin 3) : q0 A := fun j => if j = i then 1 else 0

def pair (x y : q0 A) : q0 A :=
  fun i => star (x i) * y (next i) + star (y i) * x (next i)

lemma q6 (x y : q0 A) : pair x y = pair y x :=
  funext (fun _ => add_comm _ _)

def qD (x : q0 A) : q0 A →+ q0 A where
  toFun := pair x
  map_zero' := by ext i; simp [pair]
  map_add' y z := by
    ext i
    simp [pair, mul_add, add_mul, add_add_add_comm]

def qb (x : q0 A) : q0 A →ₗ[q2 A] q2 A where
  toFun y := TrivSqZeroExt.inr (pair x y)
  map_add' y z := by
    change TrivSqZeroExt.inr (qD x (y + z)) = _
    rw [map_add, TrivSqZeroExt.inr_add]
    rfl
  map_smul' r y := by
    change TrivSqZeroExt.inr (qD x (r.fst • y)) = r * TrivSqZeroExt.inr (qD x y)
    rw [map_zsmul]
    ext
    · simp [TrivSqZeroExt.fst_mul]
    · simp [TrivSqZeroExt.snd_mul]

def q1 : q0 A →ₗ[q2 A] q0 A →ₗ[q2 A] q2 A where
  toFun := qb
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change TrivSqZeroExt.inr (R := ℤ) (pair (x + y) z) =
      TrivSqZeroExt.inr (pair x z) + TrivSqZeroExt.inr (pair y z)
    rw [q6 (x + y), q6 x z, q6 y z]
    exact (qb z).map_add x y
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    change TrivSqZeroExt.inr (R := ℤ) (pair (r • x) z) = r * TrivSqZeroExt.inr (pair x z)
    rw [q6 (r • x), q6 x z]
    exact (qb z).map_smul r x

lemma qa (x y : q0 A) : q1 x y = q1 y x :=
  congrArg TrivSqZeroExt.inr (q6 x y)

abbrev object (A : Type u) [Ring A] [StarRing A] : Paired (q2 A) where
  M := ModuleCat.of _ (q0 A)
  tests := LinearMap.range q1

lemma ql (x : q0 A) : q1 x ∈ (object A).tests := ⟨x, rfl⟩

lemma qt (p : (object A).M →ₗ[q2 A] q2 A)
    (hp : p ∈ (object A).tests) : ∀ q ∈ (unit (R := q2 A)).tests,
      q.comp p ∈ (object A).tests := by
  intro q hq
  have hq' : q.comp p = q 1 • p := by
    apply LinearMap.ext
    intro x
    change q (p x) = q 1 * p x
    rw [mul_comm]
    have h := map_smul q (p x) (1 : q2 A)
    change q (p x * 1) = p x * q 1 at h
    simpa only [mul_one] using h
  rw [hq']
  exact (object A).tests.smul_mem _ hp

lemma qu (f : object A ⟶ unit) : lin f ∈ (object A).tests := by
  have h := f.property (LinearMap.id : q2 A →ₗ[q2 A] q2 A) Submodule.mem_top
  simpa only [LinearMap.id_comp] using h

def form : tensor (object A) (object A) ⟶ unit := by
  let p := TensorProduct.lift (q1 : q0 A →ₗ[q2 A] q0 A →ₗ[q2 A] q2 A)
  refine ⟨p, ?_⟩
  intro q hq
  constructor
  · intro y
    have h : q5 (q.comp p) y = q.comp (q1 y) := LinearMap.ext (by
      intro x
      change q (p (x ⊗ₜ[q2 A] y)) = q (q1 y x)
      simp [p, qa x y])
    rw [h]
    exact qt _ (ql y) q hq
  · intro x
    have h : q4 (q.comp p) x = q.comp (q1 x) := LinearMap.ext (by
      intro y
      change q (p (x ⊗ₜ[q2 A] y)) = q (q1 x y)
      simp [p])
    rw [h]
    exact qt _ (ql x) q hq

@[simp] lemma qL (x y : q0 A) :
    lin (form (A := A)) (x ⊗ₜ[q2 A] y) = TrivSqZeroExt.inr (pair x y) :=
  rfl

lemma qm : Function.Injective (q1 (A := A)) := by
  intro x y h
  funext i
  have h' : pair x (vec (next i)) i = pair y (vec (next i)) i :=
    congrFun (TrivSqZeroExt.inr_injective (congrArg (fun f : q0 A →ₗ[q2 A] q2 A =>
      f (vec (next i))) h)) i
  have hs : star (x i) = star (y i) := by simpa [pair, vec, Ne.symm (qc i)] using h'
  simpa using congrArg star hs

def qf : (object A).M →ₗ[q2 A] (internal (object A) unit).M :=
  lin (curry (form (A := A)))

lemma q3 (x y : q0 A) :
    lin (X := object A) (Y := unit) (qf (A := A) x) y = q1 x y := by
  change lin (lin (curry (form (A := A))) x) y = _
  rw [qo, qL]
  exact qa _ _

lemma qg : Function.Bijective (qf (A := A)) := by
  constructor
  · intro x y h
    apply qm
    apply LinearMap.ext
    intro z
    have hz := congrArg (fun f : (internal (object A) unit).M => lin f z) h
    exact (q3 x z).symm.trans (hz.trans (q3 y z))
  · intro f
    obtain ⟨x, hx⟩ := qu f
    refine ⟨x, q7 _ _ (fun y => ?_)⟩
    rw [q3, hx]

def qy : object A ≅ internal (object A) unit := by
  let e := LinearEquiv.ofBijective (qf (A := A)) qg
  apply q9 e (curry (form (A := A))).property
  intro p hp
  obtain ⟨x, rfl⟩ := hp
  have heq : (q1 x).comp e.symm.toLinearMap =
      qn (Y := unit) x ⟨LinearMap.id, Submodule.mem_top⟩ := by
    apply LinearMap.ext
    intro f
    change q1 x (e.symm f) = lin f x
    rw [qa, ← q3]
    change lin (e (e.symm f)) x = _
    rw [e.apply_symm_apply]
  rw [heq]
  exact qi _ _

lemma qF : IsIso (MonoidalClosed.curry (form (A := A))) := by
  rw [qS]
  have h : curry (form (A := A)) = (qy (A := A)).hom := by
    apply q7
    intro x
    rfl
  rw [h]
  change IsIso ((qy (A := A)).hom)
  infer_instance

end
end MO362353
namespace MO362353
noncomputable section

open Paired

variable {A : Type u} [Ring A] [StarRing A]

def q8 (a : A) (x : q0 A) : q0 A := fun i => a * x i

lemma qd (a : A) (x y : q0 A) :
    pair (q8 a x) y = pair x (q8 (star a) y) := by
  funext i
  simp [pair, q8, star_mul, mul_assoc]

def qK (a : A) : (object A).M →ₗ[q2 A] (object A).M where
  toFun := q8 a
  map_add' x y := funext (fun i => mul_add a (x i) (y i))
  map_smul' r x := by
    funext i
    change a * (r.fst • x i) = r.fst • (a * x i)
    exact (AddMonoidHom.mulLeft a).map_zsmul r.fst (x i)

def rep (a : A) : End (object A) :=
  ⟨qK a, by
    intro p hp
    obtain ⟨x, rfl⟩ := hp
    refine ⟨q8 (star a) x, LinearMap.ext (fun y => ?_)⟩
    change TrivSqZeroExt.inr (pair (q8 (star a) x) y) =
      TrivSqZeroExt.inr (pair x (q8 a y))
    rw [qd, star_star]⟩

lemma qj {f g : q0 A → q0 A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∀ x y, pair (g x) y = pair x (f y) := by
  intro x y
  rw [q6, ← h, q6 (f y)]

lemma qE {f g : q0 A → q0 A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) (i : Fin 3) :
    f (vec i) (next i) = 0 ∧ f (vec i) (next (next i)) = 0 := by
  have h₁ := congrFun (h (vec i) (vec (next (next i)))) (next i)
  have h₂ := congrFun (h (vec i) (vec (next i))) (next i)
  have h₁' : star (f (vec i) (next i)) = 0 := by
    simpa [pair, vec, qc, qh, Ne.symm (qc (next i))] using h₁
  exact ⟨by simpa using congrArg star h₁',
    by simpa [pair, vec, qc, qh] using h₂⟩

lemma qJ {f g : q0 A → q0 A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∃ c : Fin 3 → A, ∀ x i, f x i = c i * x i := by
  refine ⟨fun i => star (g (vec (next (next i))) (next (next i))), ?_⟩
  intro x i
  let j := next (next i)
  have hj : next j = i := qx i
  have hn : i ≠ j := Ne.symm (qh i)
  have hz : g (vec j) i = 0 := hj ▸ (qE (qj h) j).1
  have h' := congrFun (h x (vec j)) j
  simpa [pair, vec, hj, hn, hz] using h'

lemma qr {f g : q0 A → q0 A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∃ a : A, ∀ x i, f x i = a * x i := by
  obtain ⟨c, hc⟩ := qJ h
  obtain ⟨d, hd⟩ := qJ (qj h)
  have hcd (i : Fin 3) : star (c i) = d (next i) := by
    have hi := congrFun (h (vec i) (vec (next i))) i
    simpa [pair, hc, hd, vec, qc, Ne.symm (qc i)] using hi
  have hdc (i : Fin 3) : star (d i) = c (next i) := by
    have hi := congrFun (qj h (vec i) (vec (next i))) i
    simpa [pair, hc, hd, vec, qc, Ne.symm (qc i)] using hi
  have htwo (i : Fin 3) : c (next (next i)) = c i := by
    rw [← hdc, ← hcd, star_star]
  have hstep (i : Fin 3) : c (next i) = c i := by
    calc
      c (next i) = c (next (next (next (next i)))) := by rw [qx]
      _ = c (next (next i)) := htwo _
      _ = c i := htwo _
  refine ⟨c 0, fun x i => ?_⟩
  rw [hc]
  congr 1
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)

lemma qw : Function.Surjective (rep (A := A)) := by
  intro f
  have hex (y : q0 A) : ∃ z, q1 z = (q1 y).comp (lin f) :=
    f.property _ (ql y)
  let g : q0 A → q0 A := fun y => Classical.choose (hex y)
  have h (x y : q0 A) : pair (lin f x) y = pair x (g y) := by
    rw [q6 (lin f x) y, q6 x (g y)]
    apply TrivSqZeroExt.inr_injective (R := ℤ)
    have hs := Classical.choose_spec (hex y)
    exact (congrArg (fun φ : q0 A →ₗ[q2 A] q2 A => φ x) hs).symm
  obtain ⟨a, ha⟩ := qr h
  exact ⟨a, q7 _ _ (fun x => funext (fun i => (ha x i).symm))⟩

lemma qC : Function.Injective (rep (A := A)) := by
  intro a b h
  have h' := congrArg (fun f : End (object A) => lin f (vec 0) 0) h
  change a * vec 0 0 = b * vec 0 0 at h'
  simpa [vec] using h'

def equiv : A ≃+* End (object A) where
  toEquiv := Equiv.ofBijective rep ⟨qC, qw⟩
  map_add' a b := q7 _ _ (fun x => funext (fun i => add_mul a b (x i)))
  map_mul' a b := q7 _ _ (fun x => funext (fun i => mul_assoc a b (x i)))

lemma qG (a : A) :
    ((rep a : object A ⟶ object A) ▷ object A) ≫ form =
      (object A ◁ (rep (star a) : object A ⟶ object A)) ≫ form := by
  apply qe
  intro x y
  change lin (form (A := A)) (TensorProduct.map (qK a) LinearMap.id (x ⊗ₜ[q2 A] y)) =
    lin (form (A := A)) (TensorProduct.map LinearMap.id (qK (star a)) (x ⊗ₜ[q2 A] y))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg TrivSqZeroExt.inr (qd a x y)

end
end MO362353

theorem OMA.solution : type_of% @OMA.S_mo_362353.main := by
  intro A ring involution
  exact ⟨{ C := MO362353.Paired (MO362353.q2 A)
           category := inferInstance
           preadditive := inferInstance
           monoidal := inferInstance
           enrichedTensor := inferInstance
           closed := inferInstance
           V := MO362353.object A
           form := MO362353.form
           perfect := MO362353.qF
           equiv := MO362353.equiv
           adjoint := MO362353.qG }⟩
