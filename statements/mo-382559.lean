import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace OMA.S_mo_382559

/-- A braided fusion category over `C`: a `C`-linear finite semisimple rigid monoidal category
with finite-dimensional morphism spaces, simple tensor unit, finitely many isomorphism classes of
simple objects, and a natural braiding satisfying both hexagon identities. -/
structure BraidedFusionCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  homAddCommGroup : ∀ X Y : Obj, AddCommGroup (Hom X Y)
  homModule : ∀ X Y : Obj, @Module ℂ (Hom X Y) _ (homAddCommGroup X Y).toAddCommMonoid
  homFiniteDimensional :
    ∀ X Y : Obj, @FiniteDimensional ℂ (Hom X Y) _ (homAddCommGroup X Y) (homModule X Y)
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  comp_add_left : ∀ {X Y Z : Obj} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup X Y; let _ := homAddCommGroup X Z
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g
  comp_add_right : ∀ {X Y Z : Obj} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    let _ := homAddCommGroup Y Z; let _ := homAddCommGroup X Z
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂
  comp_smul_left : ∀ {X Y Z : Obj} (c : ℂ) (f : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup X Y; let _ := homModule X Y
    let _ := homAddCommGroup X Z; let _ := homModule X Z
    comp (c • f) g = c • comp f g
  comp_smul_right : ∀ {X Y Z : Obj} (c : ℂ) (f : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup Y Z; let _ := homModule Y Z
    let _ := homAddCommGroup X Z; let _ := homModule X Z
    comp f (c • g) = c • comp f g
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj}, Hom X₁ X₂ → Hom Y₁ Y₂ → Hom (tensor X₁ Y₁) (tensor X₂ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensor X Y)
  tensor_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (f₁ : Hom X₁ X₂) (f₂ : Hom X₂ X₃) (g₁ : Hom Y₁ Y₂) (g₂ : Hom Y₂ Y₃),
    tensorHom (comp f₁ f₂) (comp g₁ g₂) = comp (tensorHom f₁ g₁) (tensorHom f₂ g₂)
  tensor_add_left : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f₁ f₂ : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup X₁ X₂; let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom (f₁ + f₂) g = tensorHom f₁ g + tensorHom f₂ g
  tensor_add_right : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ X₂) (g₁ g₂ : Hom Y₁ Y₂),
    let _ := homAddCommGroup Y₁ Y₂; let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom f (g₁ + g₂) = tensorHom f g₁ + tensorHom f g₂
  tensor_smul_left : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (c : ℂ) (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup X₁ X₂; let _ := homModule X₁ X₂
    let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    let _ := homModule (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom (c • f) g = c • tensorHom f g
  tensor_smul_right : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (c : ℂ) (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup Y₁ Y₂; let _ := homModule Y₁ Y₂
    let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    let _ := homModule (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom f (c • g) = c • tensorHom f g
  unit : Obj
  assoc : ∀ X Y Z : Obj, Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assocInv : ∀ X Y Z : Obj, Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_inv : ∀ X Y Z : Obj, comp (assoc X Y Z) (assocInv X Y Z) = id (tensor (tensor X Y) Z)
  inv_assoc : ∀ X Y Z : Obj, comp (assocInv X Y Z) (assoc X Y Z) = id (tensor X (tensor Y Z))
  assoc_natural : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
    comp (tensorHom (tensorHom f g) h) (assoc X₂ Y₂ Z₂) =
      comp (assoc X₁ Y₁ Z₁) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Hom (tensor unit X) X
  leftUnitorInv : ∀ X : Obj, Hom X (tensor unit X)
  leftUnitor_inv : ∀ X : Obj, comp (leftUnitor X) (leftUnitorInv X) = id (tensor unit X)
  inv_leftUnitor : ∀ X : Obj, comp (leftUnitorInv X) (leftUnitor X) = id X
  leftUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y) = comp (leftUnitor X) f
  rightUnitor : ∀ X : Obj, Hom (tensor X unit) X
  rightUnitorInv : ∀ X : Obj, Hom X (tensor X unit)
  rightUnitor_inv : ∀ X : Obj, comp (rightUnitor X) (rightUnitorInv X) = id (tensor X unit)
  inv_rightUnitor : ∀ X : Obj, comp (rightUnitorInv X) (rightUnitor X) = id X
  rightUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id unit)) (rightUnitor Y) = comp (rightUnitor X) f
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y) (id Z))
      (comp (assoc W (tensor X Y) Z) (tensorHom (id W) (assoc X Y Z))) =
      comp (assoc (tensor W X) Y Z) (assoc W X (tensor Y Z))
  triangle : ∀ X Y : Obj,
    comp (assoc X unit Y) (tensorHom (id X) (leftUnitor Y)) = tensorHom (rightUnitor X) (id Y)
  leftDual : Obj → Obj
  lev : ∀ X : Obj, Hom (tensor (leftDual X) X) unit
  lcoev : ∀ X : Obj, Hom unit (tensor X (leftDual X))
  lzigzag_left : ∀ X : Obj,
    comp (leftUnitorInv X)
      (comp (tensorHom (lcoev X) (id X))
        (comp (assoc X (leftDual X) X)
          (comp (tensorHom (id X) (lev X)) (rightUnitor X)))) = id X
  lzigzag_right : ∀ X : Obj,
    comp (rightUnitorInv (leftDual X))
      (comp (tensorHom (id (leftDual X)) (lcoev X))
        (comp (assocInv (leftDual X) X (leftDual X))
          (comp (tensorHom (lev X) (id (leftDual X))) (leftUnitor (leftDual X))))) =
      id (leftDual X)
  rightDual : Obj → Obj
  rev : ∀ X : Obj, Hom (tensor X (rightDual X)) unit
  rcoev : ∀ X : Obj, Hom unit (tensor (rightDual X) X)
  rzigzag_left : ∀ X : Obj,
    comp (rightUnitorInv X)
      (comp (tensorHom (id X) (rcoev X))
        (comp (assocInv X (rightDual X) X)
          (comp (tensorHom (rev X) (id X)) (leftUnitor X)))) = id X
  rzigzag_right : ∀ X : Obj,
    comp (leftUnitorInv (rightDual X))
      (comp (tensorHom (rcoev X) (id (rightDual X)))
        (comp (assoc (rightDual X) X (rightDual X))
          (comp (tensorHom (id (rightDual X)) (rev X)) (rightUnitor (rightDual X))))) =
      id (rightDual X)
  zero : Obj
  zero_initial : ∀ X : Obj, Subsingleton (Hom zero X)
  zero_terminal : ∀ X : Obj, Subsingleton (Hom X zero)
  biproduct : Obj → Obj → Obj
  inl : ∀ X Y : Obj, Hom X (biproduct X Y)
  inr : ∀ X Y : Obj, Hom Y (biproduct X Y)
  fst : ∀ X Y : Obj, Hom (biproduct X Y) X
  snd : ∀ X Y : Obj, Hom (biproduct X Y) Y
  inl_fst : ∀ X Y : Obj, comp (inl X Y) (fst X Y) = id X
  inr_snd : ∀ X Y : Obj, comp (inr X Y) (snd X Y) = id Y
  inl_snd : ∀ X Y : Obj,
    let _ := homAddCommGroup X Y
    comp (inl X Y) (snd X Y) = 0
  inr_fst : ∀ X Y : Obj,
    let _ := homAddCommGroup Y X
    comp (inr X Y) (fst X Y) = 0
  biproduct_total : ∀ X Y : Obj,
    let _ := homAddCommGroup (biproduct X Y) (biproduct X Y)
    comp (fst X Y) (inl X Y) + comp (snd X Y) (inr X Y) = id (biproduct X Y)
  SimpleIdx : Type
  simpleFintype : Fintype SimpleIdx
  simple : SimpleIdx → Obj
  simple_end_finrank : ∀ i : SimpleIdx,
    @Module.finrank ℂ (Hom (simple i) (simple i)) _
      (homAddCommGroup (simple i) (simple i)).toAddCommMonoid
      (homModule (simple i) (simple i)) = 1
  simple_hom_subsingleton : ∀ i j : SimpleIdx, i ≠ j → Subsingleton (Hom (simple i) (simple j))
  semisimple : ∀ X : Obj,
    let _ := homAddCommGroup X X
    ∃ (n : ℕ) (idx : Fin n → SimpleIdx)
      (inj : ∀ k : Fin n, Hom (simple (idx k)) X)
      (proj : ∀ k : Fin n, Hom X (simple (idx k))),
      (∀ k : Fin n, comp (inj k) (proj k) = id (simple (idx k))) ∧
      (∀ j k : Fin n, j ≠ k →
        @Eq (Hom (simple (idx j)) (simple (idx k))) (comp (inj j) (proj k))
          (@Zero.zero _ (homAddCommGroup (simple (idx j)) (simple (idx k))).toZero)) ∧
      ∑ k : Fin n, comp (proj k) (inj k) = id X
  unit_simple :
    @Module.finrank ℂ (Hom unit unit) _
      (homAddCommGroup unit unit).toAddCommMonoid (homModule unit unit) = 1
  braid : ∀ X Y : Obj, Hom (tensor X Y) (tensor Y X)
  braidInv : ∀ X Y : Obj, Hom (tensor Y X) (tensor X Y)
  braid_inv : ∀ X Y : Obj, comp (braid X Y) (braidInv X Y) = id (tensor X Y)
  inv_braid : ∀ X Y : Obj, comp (braidInv X Y) (braid X Y) = id (tensor Y X)
  braid_natural : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    comp (tensorHom f g) (braid X₂ Y₂) = comp (braid X₁ Y₁) (tensorHom g f)
  hexagon_forward : ∀ X Y Z : Obj,
    comp (assoc X Y Z) (comp (braid X (tensor Y Z)) (assoc Y Z X)) =
      comp (tensorHom (braid X Y) (id Z))
        (comp (assoc Y X Z) (tensorHom (id Y) (braid X Z)))
  hexagon_reverse : ∀ X Y Z : Obj,
    comp (assocInv X Y Z) (comp (braid (tensor X Y) Z) (assocInv Z X Y)) =
      comp (tensorHom (id X) (braid Y Z))
        (comp (assocInv X Z Y) (tensorHom (braid X Z) (id Y)))

/-- Canonical additive group instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomAddCommGroup (B : BraidedFusionCat) (X Y : B.Obj) :
    AddCommGroup (B.Hom X Y) :=
  B.homAddCommGroup X Y

/-- Canonical complex vector space instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomModule (B : BraidedFusionCat) (X Y : B.Obj) :
    Module ℂ (B.Hom X Y) :=
  B.homModule X Y

/-- Canonical finite-dimensionality instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomFiniteDimensional (B : BraidedFusionCat) (X Y : B.Obj) :
    FiniteDimensional ℂ (B.Hom X Y) :=
  B.homFiniteDimensional X Y

/-- Canonical `Fintype` instance on the simple-object index set of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instSimpleFintype (B : BraidedFusionCat) : Fintype B.SimpleIdx :=
  B.simpleFintype

/-- An isomorphism between two objects in a `BraidedFusionCat`. -/
structure BraidedFusionCat.Iso (B : BraidedFusionCat) (X Y : B.Obj) where
  hom : B.Hom X Y
  inv : B.Hom Y X
  hom_inv : B.comp hom inv = B.id X
  inv_hom : B.comp inv hom = B.id Y

/-- A unital associative algebra object `(A, mu, eta)` in a braided fusion category `B`. -/
structure AlgObj (B : BraidedFusionCat) where
  carrier : B.Obj
  mul : B.Hom (B.tensor carrier carrier) carrier
  one : B.Hom B.unit carrier
  mul_assoc :
    B.comp (B.tensorHom mul (B.id carrier)) mul =
      B.comp (B.assoc carrier carrier carrier) (B.comp (B.tensorHom (B.id carrier) mul) mul)
  one_mul : B.comp (B.tensorHom one (B.id carrier)) mul = B.leftUnitor carrier
  mul_one : B.comp (B.tensorHom (B.id carrier) one) mul = B.rightUnitor carrier

/-- An isomorphism of unital associative algebra objects in `B`. -/
structure AlgIso {B : BraidedFusionCat} (A C : AlgObj B) where
  toIso : B.Iso A.carrier C.carrier
  map_mul : B.comp A.mul toIso.hom = B.comp (B.tensorHom toIso.hom toIso.hom) C.mul
  map_one : B.comp A.one toIso.hom = C.one

/-- Predicate asserting that `U in Alg(B)` is isomorphic to the trivial unit algebra `(1,
lambda_1, id_1)` forming the multiplicative identity of the Morita monoid `Mor(B)`. -/
def IsUnitAlg {B : BraidedFusionCat} (U : AlgObj B) : Prop :=
  ∃ e : B.Iso U.carrier B.unit,
    B.comp U.one e.hom = B.id B.unit ∧
    B.comp U.mul e.hom = B.comp (B.tensorHom e.hom e.hom) (B.leftUnitor B.unit)

/-- Braided opposite multiplication `mu^{op} = mu o c_{A,A} : A (x) A -> A` of an algebra object
`A`. -/
def AlgObj.opMul {B : BraidedFusionCat} (A : AlgObj B) :
    B.Hom (B.tensor A.carrier A.carrier) A.carrier :=
  B.comp (B.braid A.carrier A.carrier) A.mul

/-- Predicate asserting that `Aop in Alg(B)` is isomorphic to the braided opposite algebra `A^{op} =
(A, mu_A o c_{A,A}, eta_A)` of `A`. -/
def IsOppositeAlg {B : BraidedFusionCat} (A Aop : AlgObj B) : Prop :=
  ∃ e : B.Iso Aop.carrier A.carrier,
    B.comp Aop.one e.hom = A.one ∧
    B.comp Aop.mul e.hom = B.comp (B.tensorHom e.hom e.hom) A.opMul

/-- An algebra object `A in Alg(B)` is antiautomorphic if it is isomorphic in `Alg(B)` to its
braided opposite algebra `A^{op}`. -/
def AlgObj.IsAntiautomorphic {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ Aop : AlgObj B, IsOppositeAlg A Aop ∧ Nonempty (AlgIso A Aop)

/-- An algebra object `A in Alg(B)` is connected (haploid) if the tensor unit `1` appears in `A`
with multiplicity `1`, i.e. `dim_C Hom_B(1, A) = 1`. -/
def AlgObj.IsConnected {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  Module.finrank ℂ (B.Hom B.unit A.carrier) = 1

/-- An algebra object `A in Alg(B)` is separable if its multiplication `mu : A (x) A -> A` splits
via an `(A, A)`-bimodule section `s : A -> A (x) A`. -/
def AlgObj.IsSeparable {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ s : B.Hom A.carrier (B.tensor A.carrier A.carrier),
    B.comp s A.mul = B.id A.carrier ∧
    B.comp A.mul s =
      B.comp (B.tensorHom (B.id A.carrier) s)
        (B.comp (B.assocInv A.carrier A.carrier A.carrier)
          (B.tensorHom A.mul (B.id A.carrier))) ∧
    B.comp A.mul s =
      B.comp (B.tensorHom s (B.id A.carrier))
        (B.comp (B.assoc A.carrier A.carrier A.carrier)
          (B.tensorHom (B.id A.carrier) A.mul))

/-- Middle-interchange multiplication on the braided tensor product `A (x)_B C` of two algebra
objects `A, C in Alg(B)`, formed using the braiding `c_{C,A} : C (x) A -> A (x) C`. -/
def braidedTensorMul {B : BraidedFusionCat} (A C : AlgObj B) :
    B.Hom (B.tensor (B.tensor A.carrier C.carrier) (B.tensor A.carrier C.carrier))
      (B.tensor A.carrier C.carrier) :=
  B.comp (B.assoc A.carrier C.carrier (B.tensor A.carrier C.carrier))
    (B.comp
      (B.tensorHom (B.id A.carrier)
        (B.comp (B.assocInv C.carrier A.carrier C.carrier)
          (B.comp (B.tensorHom (B.braid C.carrier A.carrier) (B.id C.carrier))
            (B.assoc A.carrier C.carrier C.carrier))))
      (B.comp (B.assocInv A.carrier A.carrier (B.tensor C.carrier C.carrier))
        (B.tensorHom A.mul C.mul)))

/-- Unit morphism `1 -> 1 (x) 1 -> A (x) C` of the braided tensor product `A (x)_B C`. -/
def braidedTensorOne {B : BraidedFusionCat} (A C : AlgObj B) :
    B.Hom B.unit (B.tensor A.carrier C.carrier) :=
  B.comp (B.leftUnitorInv B.unit) (B.tensorHom A.one C.one)

/-- Predicate asserting that `T in Alg(B)` is isomorphic to the braided tensor product algebra
`A (x)_B C` of `A` and `C`. -/
def IsTensorAlg {B : BraidedFusionCat} (A C T : AlgObj B) : Prop :=
  ∃ e : B.Iso T.carrier (B.tensor A.carrier C.carrier),
    B.comp T.one e.hom = braidedTensorOne A C ∧
    B.comp T.mul e.hom = B.comp (B.tensorHom e.hom e.hom) (braidedTensorMul A C)

/-- A right `A`-module object in `B`. -/
structure RightMod {B : BraidedFusionCat} (A : AlgObj B) where
  carrier : B.Obj
  act : B.Hom (B.tensor carrier A.carrier) carrier
  act_assoc :
    B.comp (B.tensorHom act (B.id A.carrier)) act =
      B.comp (B.assoc carrier A.carrier A.carrier)
        (B.comp (B.tensorHom (B.id carrier) A.mul) act)
  act_one : B.comp (B.tensorHom (B.id carrier) A.one) act = B.rightUnitor carrier

/-- A morphism of right `A`-modules in `B`. -/
structure RightModHom {B : BraidedFusionCat} {A : AlgObj B} (M N : RightMod A) where
  hom : B.Hom M.carrier N.carrier
  comm : B.comp (B.tensorHom hom (B.id A.carrier)) N.act = B.comp M.act hom

/-- Identity morphism of a right `A`-module. -/
def RightModHom.id {B : BraidedFusionCat} {A : AlgObj B} (M : RightMod A) : RightModHom M M where
  hom := B.id M.carrier
  comm := Eq.trans (congrArg (fun h => B.comp h M.act) (B.tensor_id M.carrier A.carrier))
    (Eq.trans (B.id_comp M.act) (Eq.symm (B.comp_id M.act)))

/-- Diagrammatic composition of right `A`-module morphisms. -/
def RightModHom.comp {B : BraidedFusionCat} {A : AlgObj B} {L M N : RightMod A}
    (f : RightModHom L M) (g : RightModHom M N) : RightModHom L N where
  hom := B.comp f.hom g.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act)
      (Eq.trans
        (congrArg (B.tensorHom (B.comp f.hom g.hom)) (Eq.symm (B.id_comp (B.id A.carrier))))
        (B.tensor_comp f.hom g.hom (B.id A.carrier) (B.id A.carrier))))
    (Eq.trans (B.comp_assoc _ _ N.act)
      (Eq.trans (congrArg (B.comp _) g.comm)
        (Eq.trans (Eq.symm (B.comp_assoc _ M.act g.hom))
          (Eq.trans (congrArg (fun h => B.comp h g.hom) f.comm)
            (B.comp_assoc L.act f.hom g.hom)))))

/-- Sum of two right `A`-module morphisms. -/
def RightModHom.add {B : BraidedFusionCat} {A : AlgObj B} {M N : RightMod A}
    (f g : RightModHom M N) : RightModHom M N where
  hom := f.hom + g.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act) (B.tensor_add_left f.hom g.hom (B.id A.carrier)))
    (Eq.trans (B.comp_add_left _ _ N.act)
      (Eq.trans (congrArg₂ (· + ·) f.comm g.comm)
        (Eq.symm (B.comp_add_right M.act f.hom g.hom))))

/-- Complex scalar multiple of a right `A`-module morphism. -/
def RightModHom.smul {B : BraidedFusionCat} {A : AlgObj B} {M N : RightMod A}
    (c : ℂ) (f : RightModHom M N) : RightModHom M N where
  hom := c • f.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act) (B.tensor_smul_left c f.hom (B.id A.carrier)))
    (Eq.trans (B.comp_smul_left c _ N.act)
      (Eq.trans (congrArg (c • ·) f.comm) (Eq.symm (B.comp_smul_right c M.act f.hom))))

/-- An isomorphism of right `A`-modules in `B`. -/
structure RightModIso {B : BraidedFusionCat} {A : AlgObj B} (M N : RightMod A) where
  hom : RightModHom M N
  inv : RightModHom N M
  hom_inv : (hom.comp inv).hom = B.id M.carrier
  inv_hom : (inv.comp hom).hom = B.id N.carrier

/-- Right `A`-action morphism `(V (x) M) (x) A -> V (x) (M (x) A) -> V (x) M` defining the left
`B`-module category action `(V, M) |-> V (x) M` on `Mod_B(A)`. -/
def leftTensorAct {B : BraidedFusionCat} {A : AlgObj B} (V : B.Obj) (M : RightMod A) :
    B.Hom (B.tensor (B.tensor V M.carrier) A.carrier) (B.tensor V M.carrier) :=
  B.comp (B.assoc V M.carrier A.carrier) (B.tensorHom (B.id V) M.act)

/-- Predicate asserting that `VM : RightMod A` carries the left `B`-action tensor product `V (x) M`.
Up to canonical isomorphism, such a right `A`-module exists uniquely for all `V` and `M`. -/
structure LeftTensorData {B : BraidedFusionCat} {A : AlgObj B} (V : B.Obj) (M : RightMod A) where
  mod : RightMod A
  iso : B.Iso mod.carrier (B.tensor V M.carrier)
  act_eq : B.comp mod.act iso.hom =
    B.comp (B.tensorHom iso.hom (B.id A.carrier)) (leftTensorAct V M)

/-- A `C`-linear equivalence `Mod_B(A) ~= Mod_B(C)` of right module categories as left `B`-module
categories, equipped with coherent natural isomorphisms `F(V (x) M) ~= V (x) F(M)`. -/
structure ModuleCatEquiv {B : BraidedFusionCat} (A C : AlgObj B) where
  toFun : RightMod A → RightMod C
  invFun : RightMod C → RightMod A
  mapHom : ∀ {M N : RightMod A}, RightModHom M N → RightModHom (toFun M) (toFun N)
  invMapHom : ∀ {P Q : RightMod C}, RightModHom P Q → RightModHom (invFun P) (invFun Q)
  mapHom_id : ∀ M : RightMod A, mapHom (RightModHom.id M) = RightModHom.id (toFun M)
  mapHom_comp : ∀ {L M N : RightMod A} (f : RightModHom L M) (g : RightModHom M N),
    mapHom (f.comp g) = (mapHom f).comp (mapHom g)
  mapHom_add : ∀ {M N : RightMod A} (f g : RightModHom M N),
    mapHom (f.add g) = (mapHom f).add (mapHom g)
  mapHom_smul : ∀ {M N : RightMod A} (c : ℂ) (f : RightModHom M N),
    mapHom (f.smul c) = (mapHom f).smul c
  invMapHom_id : ∀ P : RightMod C, invMapHom (RightModHom.id P) = RightModHom.id (invFun P)
  invMapHom_comp : ∀ {P Q R : RightMod C} (f : RightModHom P Q) (g : RightModHom Q R),
    invMapHom (f.comp g) = (invMapHom f).comp (invMapHom g)
  invMapHom_add : ∀ {P Q : RightMod C} (f g : RightModHom P Q),
    invMapHom (f.add g) = (invMapHom f).add (invMapHom g)
  invMapHom_smul : ∀ {P Q : RightMod C} (c : ℂ) (f : RightModHom P Q),
    invMapHom (f.smul c) = (invMapHom f).smul c
  unitIso : ∀ M : RightMod A, RightModIso M (invFun (toFun M))
  unitIso_natural : ∀ {M N : RightMod A} (f : RightModHom M N),
    f.comp (unitIso N).hom = (unitIso M).hom.comp (invMapHom (mapHom f))
  counitIso : ∀ P : RightMod C, RightModIso (toFun (invFun P)) P
  counitIso_natural : ∀ {P Q : RightMod C} (f : RightModHom P Q),
    (mapHom (invMapHom f)).comp (counitIso Q).hom = (counitIso P).hom.comp f
  actIso : ∀ {V : B.Obj} {M : RightMod A}
    (dA : LeftTensorData V M) (dC : LeftTensorData V (toFun M)),
    RightModIso (toFun dA.mod) dC.mod
  actIso_natural : ∀ {V₁ V₂ : B.Obj} {M₁ M₂ : RightMod A}
    (dA₁ : LeftTensorData V₁ M₁) (dA₂ : LeftTensorData V₂ M₂)
    (dC₁ : LeftTensorData V₁ (toFun M₁)) (dC₂ : LeftTensorData V₂ (toFun M₂))
    (f : B.Hom V₁ V₂) (g : RightModHom M₁ M₂)
    (fgA : RightModHom dA₁.mod dA₂.mod) (fgC : RightModHom dC₁.mod dC₂.mod),
    B.comp fgA.hom dA₂.iso.hom = B.comp dA₁.iso.hom (B.tensorHom f g.hom) →
    B.comp fgC.hom dC₂.iso.hom = B.comp dC₁.iso.hom (B.tensorHom f (mapHom g).hom) →
    (mapHom fgA).comp (actIso dA₂ dC₂).hom = (actIso dA₁ dC₁).hom.comp fgC
  actIso_assoc : ∀ {V W : B.Obj} {M : RightMod A}
    (dWM_A : LeftTensorData W M) (dVWM_A : LeftTensorData V dWM_A.mod)
    (dT_A : LeftTensorData (B.tensor V W) M)
    (dWM_C : LeftTensorData W (toFun M)) (dVWM_C : LeftTensorData V dWM_C.mod)
    (dVFM_C : LeftTensorData V (toFun dWM_A.mod))
    (dT_C : LeftTensorData (B.tensor V W) (toFun M))
    (aA : RightModHom dT_A.mod dVWM_A.mod) (aC : RightModHom dT_C.mod dVWM_C.mod)
    (sC : RightModHom dVFM_C.mod dVWM_C.mod),
    B.comp aA.hom (B.comp dVWM_A.iso.hom (B.tensorHom (B.id V) dWM_A.iso.hom)) =
      B.comp dT_A.iso.hom (B.assoc V W M.carrier) →
    B.comp aC.hom (B.comp dVWM_C.iso.hom (B.tensorHom (B.id V) dWM_C.iso.hom)) =
      B.comp dT_C.iso.hom (B.assoc V W (toFun M).carrier) →
    B.comp sC.hom dVWM_C.iso.hom =
      B.comp dVFM_C.iso.hom (B.tensorHom (B.id V) (actIso dWM_A dWM_C).hom.hom) →
    ((mapHom aA).comp ((actIso dVWM_A dVFM_C).hom.comp sC)) =
      (actIso dT_A dT_C).hom.comp aC
  actIso_unit : ∀ {M : RightMod A}
    (dA : LeftTensorData B.unit M) (dC : LeftTensorData B.unit (toFun M))
    (uA : RightModHom dA.mod M) (uC : RightModHom dC.mod (toFun M)),
    uA.hom = B.comp dA.iso.hom (B.leftUnitor M.carrier) →
    uC.hom = B.comp dC.iso.hom (B.leftUnitor (toFun M).carrier) →
    (actIso dA dC).hom.comp uC = mapHom uA

/-- Two algebra objects `A, C in Alg(B)` are Morita equivalent (`A ~_M C`) if their categories of
right modules in `B` are equivalent as `C`-linear left `B`-module categories. -/
def MoritaEquiv {B : BraidedFusionCat} (A C : AlgObj B) : Prop :=
  Nonempty (ModuleCatEquiv A C)

/-- An algebra object `A in Alg(B)` represents an order-2 element `[A]` of the Morita monoid
`Mor(B) = Alg(B) / ~_M`: `A (x)_B A` is Morita equivalent to the unit algebra `1`, whereas `A`
itself is not Morita equivalent to `1`. -/
def AlgObj.HasMoritaOrderTwo {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  (∃ T U : AlgObj B, IsTensorAlg A A T ∧ IsUnitAlg U ∧ MoritaEquiv T U) ∧
  ∀ U : AlgObj B, IsUnitAlg U → ¬ MoritaEquiv A U

/-- Affirmative answer to MathOverflow 382559 (Theo Johnson-Freyd,
https://mathoverflow.net/questions/382559): there exist a braided fusion category `B` over `C`
and a separable algebra object `X in Alg(B)` whose Morita equivalence class `[X] in Mor(B)` has
order `2` yet admits no representative simultaneously connected and isomorphic to its opposite
algebra. -/
theorem main :
    ∃ (B : BraidedFusionCat) (X : AlgObj B),
      X.IsSeparable ∧
      X.HasMoritaOrderTwo ∧
      ∀ Y : AlgObj B, MoritaEquiv X Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic) := by
  sorry

end OMA.S_mo_382559
