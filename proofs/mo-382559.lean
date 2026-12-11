import OMAStatements.S_mo_382559
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

namespace Mathoverflow382559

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

/-- Rank (cardinality of simple isomorphism classes) of a braided fusion category. -/
def BraidedFusionCat.rank (B : BraidedFusionCat) : ℕ :=
  Fintype.card B.SimpleIdx

/-- Symmetry `c_{Y,X} o c_{X,Y} = id_{X (x) Y}` for all `X, Y in B`. -/
def BraidedFusionCat.IsSymmetric (B : BraidedFusionCat) : Prop :=
  ∀ X Y : B.Obj, B.comp (B.braid X Y) (B.braid Y X) = B.id (B.tensor X Y)

/-- Muger transparency of `X in B`: `c_{Y,X} o c_{X,Y} = id_{X (x) Y}` for every `Y in B`. -/
def BraidedFusionCat.IsTransparent (B : BraidedFusionCat) (X : B.Obj) : Prop :=
  ∀ Y : B.Obj, B.comp (B.braid X Y) (B.braid Y X) = B.id (B.tensor X Y)

/-- Predicate that `X in B` decomposes as a finite direct sum of copies of the tensor unit `1`. -/
def BraidedFusionCat.IsUnitSum (B : BraidedFusionCat) (X : B.Obj) : Prop :=
  ∃ (n : ℕ) (inj : Fin n → B.Hom B.unit X) (proj : Fin n → B.Hom X B.unit),
    (∀ k : Fin n, B.comp (inj k) (proj k) = B.id B.unit) ∧
    (∀ j k : Fin n, j ≠ k → B.comp (inj j) (proj k) = 0) ∧
    ∑ k : Fin n, B.comp (proj k) (inj k) = B.id X

/-- Nondegeneracy of a braided fusion category `B`: every transparent object lies in `Vec_C`. -/
def BraidedFusionCat.IsNondegenerate (B : BraidedFusionCat) : Prop :=
  ∀ X : B.Obj, B.IsTransparent X → B.IsUnitSum X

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

/-- An algebra object `A in Alg(B)` is antiautomorphic if `A ~= A^{op}` in `Alg(B)`. -/
def AlgObj.IsAntiautomorphic {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ Aop : AlgObj B, IsOppositeAlg A Aop ∧ Nonempty (AlgIso A Aop)

/-- Inverse-braiding opposite multiplication `mu^{revOp} = mu o c_{A,A}^{-1} : A (x) A -> A`. -/
def AlgObj.revOpMul {B : BraidedFusionCat} (A : AlgObj B) :
    B.Hom (B.tensor A.carrier A.carrier) A.carrier :=
  B.comp (B.braidInv A.carrier A.carrier) A.mul

/-- Predicate asserting that `Arop in Alg(B)` is isomorphic to `A^{revOp} = (A, mu_A o c^{-1},
eta_A)`. -/
def IsRevOppositeAlg {B : BraidedFusionCat} (A Arop : AlgObj B) : Prop :=
  ∃ e : B.Iso Arop.carrier A.carrier,
    B.comp Arop.one e.hom = A.one ∧
    B.comp Arop.mul e.hom = B.comp (B.tensorHom e.hom e.hom) A.revOpMul

/-- An algebra object `A in Alg(B)` is reverse-antiautomorphic if `A ~= A^{revOp}` in `Alg(B)`. -/
def AlgObj.IsRevAntiautomorphic {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ Arop : AlgObj B, IsRevOppositeAlg A Arop ∧ Nonempty (AlgIso A Arop)

/-- Multiplicity `dim_C Hom_B(1, A)` of the tensor unit `1` in an algebra object `A in Alg(B)`. -/
noncomputable def AlgObj.unitMultiplicity {B : BraidedFusionCat} (A : AlgObj B) : ℕ :=
  Module.finrank ℂ (B.Hom B.unit A.carrier)

/-- Connectedness (haploidy) `dim_C Hom_B(1, A) = 1` of an algebra object `A in Alg(B)`. -/
def AlgObj.IsConnected {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  Module.finrank ℂ (B.Hom B.unit A.carrier) = 1

/-- Separability of `A in Alg(B)`: `mu : A (x) A -> A` splits via an `(A, A)`-bimodule section. -/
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

/-- Middle-interchange multiplication on the braided tensor product `A (x)_B C`. -/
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

/-- Predicate asserting that `T in Alg(B)` is isomorphic to the braided tensor product `A (x)_B
C`. -/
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

/-- Right `A`-action morphism `(V (x) M) (x) A -> V (x) M` of the left `B`-action on `Mod_B(A)`. -/
def leftTensorAct {B : BraidedFusionCat} {A : AlgObj B} (V : B.Obj) (M : RightMod A) :
    B.Hom (B.tensor (B.tensor V M.carrier) A.carrier) (B.tensor V M.carrier) :=
  B.comp (B.assoc V M.carrier A.carrier) (B.tensorHom (B.id V) M.act)

/-- Witness that `mod : RightMod A` carries the left `B`-action tensor product `V (x) M`. -/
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

/-- Morita equivalence `A ~_M C`: equivalence of `Mod_B(A)` and `Mod_B(C)` as left `B`-modules. -/
def MoritaEquiv {B : BraidedFusionCat} (A C : AlgObj B) : Prop :=
  Nonempty (ModuleCatEquiv A C)

/-- Two-sided invertibility of `[A]` in the Morita monoid `Mor(B)`. -/
def AlgObj.IsMoritaInvertible {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ (C T₁ T₂ U : AlgObj B),
    IsTensorAlg A C T₁ ∧ IsTensorAlg C A T₂ ∧ IsUnitAlg U ∧ MoritaEquiv T₁ U ∧ MoritaEquiv T₂ U

/-- Azumaya invertibility of `A in Alg(B)`: `A^{op} (x)_B A ~_M 1` and `A (x)_B A^{revOp} ~_M 1`. -/
def AlgObj.IsAzumaya {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ (Aop Arop T₁ T₂ U : AlgObj B),
    IsOppositeAlg A Aop ∧ IsRevOppositeAlg A Arop ∧
    IsTensorAlg Aop A T₁ ∧ IsTensorAlg A Arop T₂ ∧
    IsUnitAlg U ∧ MoritaEquiv T₁ U ∧ MoritaEquiv T₂ U

/-- Exact order `2` of `[A]` in `Mor(B)`: `A (x)_B A ~_M 1` and `A !~_M 1`. -/
def AlgObj.HasMoritaOrderTwo {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  (∃ T U : AlgObj B, IsTensorAlg A A T ∧ IsUnitAlg U ∧ MoritaEquiv T U) ∧
  ∀ U : AlgObj B, IsUnitAlg U → ¬ MoritaEquiv A U

/-- A normalized complex 2-cocycle `beta in Z^2(G, C^*)` on a group `G`. -/
def IsNormTwoCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  (∀ g h : G, β g h ≠ 0) ∧
  (∀ g : G, β 1 g = 1 ∧ β g 1 = 1) ∧
  ∀ g h k : G, β g h * β (g * h) k = β h k * β g (h * k)

/-- A normalized `{+1, -1}`-valued 2-cocycle `beta in Z^2(G, {+-1}) <= Z^2(G, C^*)`. -/
def IsSignCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  IsNormTwoCocycle β ∧ ∀ g h : G, β g h * β g h = 1

/-- A complex 2-coboundary `beta(g, h) = c(g) c(h) c(g h)^{-1} in B^2(G, C^*)`. -/
def IsCoboundary {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  ∃ c : G → ℂ, (∀ g : G, c g ≠ 0) ∧ ∀ g h : G, β g h = c g * c h * (c (g * h))⁻¹

/-- A normalized 2-cocycle `beta in Z^2(G, C^*)` whose class in `H^2(G, C^*)` satisfies `[beta]^2
= 1`. -/
def IsTwoTorsionCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  IsNormTwoCocycle β ∧ IsCoboundary (fun g h => β g h * β g h)

/-- A finite-dimensional complex `beta`-projective representation `(V, rho)` of a group `G`. -/
structure ProjRep (G : Type) [Group G] (β : G → G → ℂ) where
  V : Type
  addCommGroup : AddCommGroup V
  module : @Module ℂ V _ addCommGroup.toAddCommMonoid
  finiteDimensional : @FiniteDimensional ℂ V _ addCommGroup module
  ρ : G → @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) V V
    addCommGroup.toAddCommMonoid addCommGroup.toAddCommMonoid module module
  map_one : ρ 1 = @LinearMap.id ℂ V _ addCommGroup.toAddCommMonoid module
  map_mul : ∀ g h : G,
    let _ := addCommGroup; let _ := module
    (ρ g).comp (ρ h) = β g h • ρ (g * h)

/-- Canonical `AddCommGroup` instance on `ProjRep.V`. -/
instance ProjRep.instAddCommGroup {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    AddCommGroup R.V :=
  R.addCommGroup

/-- Canonical `Module C` instance on `ProjRep.V`. -/
instance ProjRep.instModule {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    Module ℂ R.V :=
  R.module

/-- Canonical `FiniteDimensional C` instance on `ProjRep.V`. -/
instance ProjRep.instFiniteDimensional {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    FiniteDimensional ℂ R.V :=
  R.finiteDimensional

/-- Nonvanishing `dim_C R.V > 0` of a projective representation `R`. -/
def ProjRep.IsNonzero {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  0 < Module.finrank ℂ R.V

/-- Irreducibility of a finite-dimensional `beta`-projective representation `R`. -/
def ProjRep.IsIrreducible {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  R.IsNonzero ∧
    ∀ W : Submodule ℂ R.V, (∀ (g : G) (v : R.V), v ∈ W → R.ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `chi`-twisted self-duality `R* ~= chi (x) R` for a 1-dimensional character `chi : G ->* C^*`. -/
def ProjRep.IsTwistedSelfDual {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  ∃ (χ : G →* ℂˣ) (T : R.V ≃ₗ[ℂ] Module.Dual ℂ R.V),
    ∀ (g : G) (v w : R.V), T (R.ρ g v) (R.ρ g w) = (χ g : ℂ) * T v w

/-- Existence of a nondegenerate `eps`-symmetric (`eps in {1, -1}`) `chi`-equivariant bilinear
form. -/
def ProjRep.HasSignedTwistedForm {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  ∃ (χ : G →* ℂˣ) (ε : ℂ) (Φ : R.V →ₗ[ℂ] R.V →ₗ[ℂ] ℂ),
    (ε = 1 ∨ ε = -1) ∧
    (∀ v : R.V, (∀ w : R.V, Φ v w = 0) → v = 0) ∧
    (∀ v w : R.V, Φ w v = ε * Φ v w) ∧
    ∀ (g : G) (v w : R.V), Φ (R.ρ g v) (R.ρ g w) = (χ g : ℂ) * Φ v w

/-- Canonical symmetric braided fusion category realization of `Rep_C(G)` for a finite group `G`,
identifying objects with `ProjRep G 1`, morphisms with `G`-equivariant linear maps, braiding with
the standard flip, and `endAlg hbeta R hR` with the conjugation matrix algebra `End_C(R.V)`. -/
structure RepModel (G : Type) [Group G] [Fintype G] where
  cat : BraidedFusionCat
  isSymmetric : cat.IsSymmetric
  endAlg : ∀ {β : G → G → ℂ}, IsNormTwoCocycle β → ∀ R : ProjRep G β, R.IsNonzero → AlgObj cat
  toRep : cat.Obj → ProjRep G (fun _ _ => 1)
  hom_unit_iff : ∀ X : cat.Obj,
    (0 < Module.finrank ℂ (cat.Hom cat.unit X) ↔
      ∃ v : (toRep X).V, v ≠ 0 ∧ ∀ g : G, (toRep X).ρ g v = v)
  endAlg_carrier_equiv : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    ∃ e : (toRep (endAlg hβ R hR).carrier).V ≃ₗ[ℂ] (R.V →ₗ[ℂ] R.V),
      ∀ (g : G) (f : (toRep (endAlg hβ R hR).carrier).V),
        (e ((toRep (endAlg hβ R hR).carrier).ρ g f)).comp (R.ρ g) = (R.ρ g).comp (e f)
  endAlg_sep_azumaya : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    (endAlg hβ R hR).IsSeparable ∧ (endAlg hβ R hR).IsAzumaya
  endAlg_morita : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R₁ R₂ : ProjRep G β) (h₁ : R₁.IsNonzero) (h₂ : R₂.IsNonzero),
    MoritaEquiv (endAlg hβ R₁ h₁) (endAlg hβ R₂ h₂)
  endAlg_trivial_iff : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (U : AlgObj cat),
    IsUnitAlg U → (MoritaEquiv (endAlg hβ R hR) U ↔ IsCoboundary β)
  endAlg_classify : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (Y : AlgObj cat),
    MoritaEquiv (endAlg hβ R hR) Y →
    ∃ (S : ProjRep G β) (hS : S.IsNonzero), Nonempty (AlgIso Y (endAlg hβ S hS))
  endAlg_dict : ∀ {β : G → G → ℂ} (hβ : IsSignCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    ((endAlg hβ.1 R hR).IsConnected ↔ R.IsIrreducible) ∧
    (R.IsIrreducible → ((endAlg hβ.1 R hR).IsAntiautomorphic ↔ R.IsTwistedSelfDual))

/-- Canonical nondegenerate braided fusion category realization of the Drinfeld center `Z(Vec_G)`
of a finite group `G` as finite-dimensional complex Yetter-Drinfeld modules over `G`, together with
the grade-`1` matrix Azumaya algebra constructor `gradeOneEndAlg hbeta R hR`. -/
structure DrinfeldCenterModel (G : Type) [Group G] [Fintype G] where
  cat : BraidedFusionCat
  isNondegenerate : cat.IsNondegenerate
  toRep : cat.Obj → ProjRep G (fun _ _ => 1)
  gradeProj : ∀ (X : cat.Obj), G → ((toRep X).V →ₗ[ℂ] (toRep X).V)
  gradeProj_spec : ∀ X : cat.Obj,
    (∀ g : G, (gradeProj X g).comp (gradeProj X g) = gradeProj X g) ∧
    (∀ g h : G, g ≠ h → (gradeProj X g).comp (gradeProj X h) = 0) ∧
    (∑ g : G, gradeProj X g = LinearMap.id) ∧
    ∀ (k g : G) (v : (toRep X).V),
      (toRep X).ρ k (gradeProj X g v) = gradeProj X (k * g * k⁻¹) ((toRep X).ρ k v)
  gradeOneEndAlg : ∀ {β : G → G → ℂ}, IsNormTwoCocycle β → ∀ R : ProjRep G β, R.IsNonzero →
    AlgObj cat
  endAlg_sep_azumaya : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    (gradeOneEndAlg hβ R hR).IsSeparable ∧ (gradeOneEndAlg hβ R hR).IsAzumaya
  endAlg_trivial_iff : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (U : AlgObj cat),
    IsUnitAlg U → (MoritaEquiv (gradeOneEndAlg hβ R hR) U ↔ IsCoboundary β)

/-- Carrier `(Z / 2kZ) x (Z / 2kZ) x (Z / kZ)` of the Heisenberg central quotient `K(k)` of order
`4 k^3` (`k >= 1`). -/
structure HeisenbergQuot (k : ℕ) where
  a : ZMod (2 * k)
  b : ZMod (2 * k)
  d : ZMod k

/-- Central commutator generator `c_k = (0, 0, 1) = [(1, 0, 0), (0, 1, 0)]`
of `HeisenbergQuot k`. -/
def HeisenbergQuot.centralGen (k : ℕ) : HeisenbergQuot k :=
  ⟨0, 0, 1⟩

/-- Group multiplication `(a_1, b_1, d_1) * (a_2, b_2, d_2) = (a_1 + a_2, b_1 + b_2, d_1 + d_2 +
a_1 b_2)` on `HeisenbergQuot k`. -/
def HeisenbergQuot.mulOp {k : ℕ} (p q : HeisenbergQuot k) : HeisenbergQuot k :=
  ⟨p.a + q.a, p.b + q.b, p.d + q.d + ((p.a.val * q.b.val : ℕ) : ZMod k)⟩

/-- Normalized `{+1, -1}`-valued 2-cocycle `beta_k` on `HeisenbergQuot k` classifying the stem
extension `1 -> {+-1} -> Heis(Z / 2kZ) -> K(k) -> 1`. -/
def heisenbergSignCocycle (k : ℕ) (p q : HeisenbergQuot k) : ℂ :=
  if (p.d.val + q.d.val + p.a.val * q.b.val) % (2 * k) < k then 1 else -1

/-- The sharp minimum-order (`32`) finite group `K32 = HeisenbergQuot 2`. -/
def K32 : Type :=
  HeisenbergQuot 2

/-- The order-`512` two-mode Heisenberg central quotient `K512 = (Z/4Z)^4 x (Z/2Z)`. -/
structure K512 where
  a : ZMod 4
  b : ZMod 4
  u : ZMod 4
  v : ZMod 4
  d : ZMod 2

/-- Central commutator involution `c = (0, 0, 0, 0, 1)` of `K512`. -/
def K512.centralInv : K512 :=
  ⟨0, 0, 0, 0, 1⟩

/-- Group multiplication on `K512`. -/
def K512.mulOp (p q : K512) : K512 :=
  ⟨p.a + q.a, p.b + q.b, p.u + q.u, p.v + q.v,
    p.d + q.d + ((p.a.val * q.b.val + p.u.val * q.v.val : ℕ) : ZMod 2)⟩

/-- Normalized `{+1, -1}`-valued 2-cocycle on `K512` with `beta(c, c) = -1`. -/
def k512SignCocycle (p q : K512) : ℂ :=
  if (p.d.val + q.d.val + p.a.val * q.b.val + p.u.val * q.v.val) % 4 < 2 then 1 else -1

/-- A pointed connected algebra datum `(H, psi)` in a finite abelian group `A` with bimultiplicative
braiding `c : A x A -> C^*` (`q(a) = c(a, a)`, `b_q(a, b) = c(a, b) c(b, a)`). -/
structure PointedConnectedAlg (A : Type) [CommGroup A] [Fintype A] where
  braidChar : A → A → ℂˣ
  braid_mul_left : ∀ a₁ a₂ b : A, braidChar (a₁ * a₂) b = braidChar a₁ b * braidChar a₂ b
  braid_mul_right : ∀ a b₁ b₂ : A, braidChar a (b₁ * b₂) = braidChar a b₁ * braidChar a b₂
  support : Subgroup A
  cocycle : support → support → ℂˣ
  cocycle_assoc : ∀ x y z : support,
    cocycle x y * cocycle (x * y) z = cocycle y z * cocycle x (y * z)

/-- Opposite-ratio skew pairing `r_P(x, y) = c(x, y) psi(y, x) psi(x, y)^{-1}` on `H =
P.support`. -/
def PointedConnectedAlg.skewPairing {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) (x y : P.support) : ℂˣ :=
  P.braidChar x.1 y.1 * P.cocycle y x * (P.cocycle x y)⁻¹

/-- An involutive Davydov-Nikshych orthogonal reflection `sigma in O(A, q)` attached to `P`:
`sigma(a) = a * f(a)` with `r_P(f(a), k) = b_q(a, k)^{-1}` for all `k in H` and `sigma(sigma(a))
= a`. -/
def PointedConnectedAlg.InducesOrderTwoReflection {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) : Prop :=
  (∀ a : A, (∀ b : A, P.braidChar a b * P.braidChar b a = 1) → a = 1) ∧
  (∀ x : P.support, (∀ y : P.support, P.skewPairing x y = 1) → x = 1) ∧
  ∃ f : A → P.support,
    (∀ (a : A) (k : P.support),
      P.skewPairing (f a) k = (P.braidChar a k.1 * P.braidChar k.1 a)⁻¹) ∧
    ∀ a : A, a * (f a).1 * (f (a * (f a).1)).1 = a

/-- Diagonal-gauge algebra isomorphism `X_{H, psi} ~= X_{H, psi}^{op}` in `Vec_A^{(1, c)}`. -/
def PointedConnectedAlg.IsGaugeAntiautomorphic {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) : Prop :=
  ∃ u : P.support → ℂˣ, ∀ x y : P.support,
    P.cocycle x y = P.braidChar x.1 y.1 * P.cocycle y x * u x * u y * (u (x * y))⁻¹

section
open CategoryTheory MonoidalCategory BraidedCategory
open Category (assoc)
open RightModHom RightModIso
variable {B : BraidedFusionCat}
private structure bg1_O (B : BraidedFusionCat) where
 obj : B.Obj
private instance instBCat (B : BraidedFusionCat) : Category.{0, 1} (bg1_O B) where
 Hom X Y := B.Hom X.obj Y.obj
 id X := B.id X.obj
 comp := B.comp
 id_comp := B.id_comp
 comp_id := B.comp_id
 assoc := B.comp_assoc
private instance instBMonStruct (B : BraidedFusionCat) : MonoidalCategoryStruct (bg1_O B) where
 tensorObj X Y := ⟨B.tensor X.obj Y.obj⟩
 whiskerLeft X _ _ g := B.tensorHom (B.id X.obj) g
 whiskerRight f Y := B.tensorHom f (B.id Y.obj)
 tensorHom := B.tensorHom
 tensorUnit := ⟨B.unit⟩
 associator X Y Z := ⟨B.assoc X.obj Y.obj Z.obj, B.assocInv _ _ _, B.assoc_inv _ _ _,
  B.inv_assoc _ _ _⟩
 leftUnitor X := ⟨B.leftUnitor X.obj, B.leftUnitorInv _, B.leftUnitor_inv _, B.inv_leftUnitor _⟩
 rightUnitor X := ⟨B.rightUnitor X.obj, B.rightUnitorInv _, B.rightUnitor_inv _,
  B.inv_rightUnitor _⟩
private instance instBMon (B : BraidedFusionCat) : MonoidalCategory (bg1_O B) where
 tensorHom_def f g := by
  change B.tensorHom f g = B.comp (B.tensorHom f _) (B.tensorHom _ g)
  rw [← B.tensor_comp, B.comp_id, B.id_comp]
 id_tensorHom_id _ _ := B.tensor_id _ _
 tensorHom_comp_tensorHom _ _ _ _ := (B.tensor_comp _ _ _ _).symm
 whiskerLeft_id _ _ := B.tensor_id _ _
 id_whiskerRight _ _ := B.tensor_id _ _
 associator_naturality := B.assoc_natural
 leftUnitor_naturality := B.leftUnitor_natural
 rightUnitor_naturality := B.rightUnitor_natural
 pentagon _ _ _ _ := B.pentagon _ _ _ _
 triangle _ _ := B.triangle _ _
private instance instBBraid (B : BraidedFusionCat) : BraidedCategory (bg1_O B) where
 braiding X Y := ⟨B.braid X.obj Y.obj, B.braidInv _ _, B.braid_inv _ _, B.inv_braid _ _⟩
 braiding_naturality_right _ {_ _} f := B.braid_natural (B.id _) f
 braiding_naturality_left {_ _} f _ := B.braid_natural f (B.id _)
 hexagon_forward _ _ _ := B.hexagon_forward _ _ _
 hexagon_reverse _ _ _ := B.hexagon_reverse _ _ _
private def bg1_h {X Y : B.Obj} (f : B.Hom X Y) : (bg1_O.mk X) ⟶ ⟨Y⟩ := f
private def bg1_x (B : BraidedFusionCat) : BraidedFusionCat :=
 let r := reverseBraiding (bg1_O B)
 { B with
   braid X Y := B.braidInv Y X
   braidInv X Y := B.braid Y X
   braid_inv X Y := B.inv_braid Y X
   inv_braid X Y := B.braid_inv Y X
   braid_natural f g := @BraidedCategory.braiding_naturality (bg1_O B) _ _ r _ _ _ _
    (bg1_h f) (bg1_h g)
   hexagon_forward X Y Z := r.hexagon_forward ⟨X⟩ ⟨Y⟩ ⟨Z⟩
   hexagon_reverse X Y Z := r.hexagon_reverse ⟨X⟩ ⟨Y⟩ ⟨Z⟩ }
private def bg1_W (M : Mon (bg1_O B)) : AlgObj B :=
 ⟨M.X.1, M.mon.mul, M.mon.one, M.mon.mul_assoc, M.mon.one_mul, M.mon.mul_one⟩
private def bg1_e (A : AlgObj B) : Mon (bg1_O B) :=
 @Mon.mk (bg1_O B) _ _ ⟨A.carrier⟩ ⟨A.one, A.mul, A.one_mul, A.mul_one, A.mul_assoc⟩
private def bg1_t {A C : AlgObj B} (e : bg1_e A ≅ bg1_e C) : AlgIso A C :=
 let u := (Mon.forget _).mapIso e; ⟨⟨u.hom, u.inv, u.3, u.4⟩, e.hom.2.2, e.hom.2.1⟩
private def bg1_D {A C : AlgObj B} (e : AlgIso A C) : bg1_e A ≅ bg1_e C :=
 @Mon.mkIso' _ _ _ _ _ (bg1_e A).2 (bg1_e C).2 ⟨e.1.1, e.1.2, e.1.3, e.1.4⟩ ⟨e.3, e.2⟩
private lemma bg1_z {X Y Z : B.Obj} (f : B.Hom (B.tensor X Y) Z) :
 B.comp f (B.id Z) = B.comp (B.tensorHom (B.id X) (B.id Y)) f := by
 rw [B.comp_id, B.tensor_id, B.id_comp]
private lemma bg1_k {X Y : B.Obj} (f : B.Hom X Y) :
 B.comp f (B.id Y) = B.comp (B.id X) f := (B.comp_id f).trans (B.id_comp f).symm
private lemma bg1_A (V W X : B.Obj) :
 B.comp (B.assoc V W X) (B.comp (B.id _) (B.tensorHom (B.id V) (B.id _))) =
  B.comp (B.id _) (B.assoc V W X) := by
 rw [B.tensor_id, B.id_comp, B.comp_id, B.id_comp]
private def BraidedFusionCat.Iso.refl (B : BraidedFusionCat) (X : B.Obj) : B.Iso X X :=
 ⟨B.id X, B.id X, B.id_comp _, B.id_comp _⟩
private def AlgIso.refl (A : AlgObj B) : AlgIso A A := bg1_t (Iso.refl (bg1_e A))
private def AlgIso.symm {A C : AlgObj B} (e : AlgIso A C) : AlgIso C A := bg1_t (bg1_D e).symm
private def AlgIso.trans {A C D : AlgObj B}
 (e₁ : AlgIso A C) (e₂ : AlgIso C D) : AlgIso A D := bg1_t ((bg1_D e₁).trans (bg1_D e₂))
private def unitAlg (B : BraidedFusionCat) : AlgObj B := bg1_W (𝟙_ (Mon (bg1_O B)))
private lemma isUA_uA (B : BraidedFusionCat) : IsUnitAlg (unitAlg B) :=
 ⟨.refl B _, B.comp_id _, bg1_z _⟩
private lemma isUA_iff (U : AlgObj B) : IsUnitAlg U ↔ Nonempty (AlgIso U (unitAlg B)) :=
 ⟨fun ⟨e, u, m⟩ => ⟨⟨e, m, u⟩⟩, fun ⟨e⟩ => ⟨e.1, e.3, e.2⟩⟩
private def tensorAlg (A C : AlgObj B) : AlgObj B := bg1_W (bg1_e A ⊗ bg1_e C)
private lemma bg1_L (A C : AlgObj B) : (tensorAlg A C).mul = braidedTensorMul A C := by
 let X := bg1_O.mk A.carrier; let Y := bg1_O.mk C.carrier
 change tensorμ X Y X Y ≫ (bg1_h A.mul ⊗ₘ bg1_h C.mul) =
  (α_ X Y (X ⊗ Y)).hom ≫ (X ◁ ((α_ Y X Y).inv ≫ ((β_ Y X).hom ▷ Y) ≫ (α_ X Y Y).hom)) ≫
   (α_ X X (Y ⊗ Y)).inv ≫ (bg1_h A.mul ⊗ₘ bg1_h C.mul)
 simp only [tensorμ, whiskerLeft_comp, assoc]
private lemma isTA_tA (A C : AlgObj B) : IsTensorAlg A C (tensorAlg A C) :=
 ⟨.refl B _, B.comp_id _, bg1_L A C ▸ bg1_z _⟩
private lemma isTA_iff (A C T : AlgObj B) :
 IsTensorAlg A C T ↔ Nonempty (AlgIso T (tensorAlg A C)) :=
 ⟨fun ⟨e, u, m⟩ => ⟨⟨e, (bg1_L A C).symm ▸ m, u⟩⟩,
  fun ⟨e⟩ => ⟨e.1, e.3, bg1_L A C ▸ e.2⟩⟩
private def tAlgCgr {A₁ A₂ C₁ C₂ : AlgObj B}
 (eA : AlgIso A₁ A₂) (eC : AlgIso C₁ C₂) : AlgIso (tensorAlg A₁ C₁) (tensorAlg A₂ C₂) :=
 bg1_t (tensorIso (bg1_D eA) (bg1_D eC))
private def tAlgUL (A : AlgObj B) : AlgIso (tensorAlg (unitAlg B) A) A := bg1_t (λ_ (bg1_e A))
private def tAlgUR (A : AlgObj B) : AlgIso (tensorAlg A (unitAlg B)) A := bg1_t (ρ_ (bg1_e A))
private def tAlgAsc (A C D : AlgObj B) :
 AlgIso (tensorAlg (tensorAlg A C) D) (tensorAlg A (tensorAlg C D)) :=
 bg1_t (α_ (bg1_e A) (bg1_e C) (bg1_e D))
private lemma bg1_3 (c m : bg1_O B) : ((β_ c c).hom ▷ m) ≫ (β_ (c ⊗ c) m).hom =
  (α_ c c m).hom ≫ (c ◁ (β_ c m).hom) ≫ (β_ c (m ⊗ c)).hom ≫ (α_ m c c).hom := by
 rw [braiding_tensor_left_hom, braiding_tensor_right_hom, ← Iso.inv_comp_eq]
 simpa only [assoc, Iso.inv_hom_id, Category.comp_id] using yang_baxter c c m
private lemma bg1_K {c m : bg1_O B} (η : 𝟙_ (bg1_O B) ⟶ c)
 (f : m ⊗ c ⟶ m) : (η ▷ m) ≫ (β_ c m).hom ≫ f = (λ_ m).hom ↔ (m ◁ η) ≫ f = (ρ_ m).hom := by
 rw [braiding_naturality_left_assoc, braiding_tensorUnit_left, assoc, ← Iso.eq_inv_comp,
  Iso.inv_hom_id, Iso.inv_comp_eq, Category.comp_id]
private def opAlg (A : AlgObj B) : AlgObj B where
 carrier := A.carrier
 mul := A.opMul
 one := A.one
 mul_assoc := by
  let X := bg1_O.mk A.1; let μ : X ⊗ X ⟶ X := A.mul
  have hμ : (μ ▷ X) ≫ μ = (α_ X X X).hom ≫ (X ◁ μ) ≫ μ := A.mul_assoc
  change (((β_ X X).hom ≫ μ) ▷ X) ≫ (β_ X X).hom ≫ μ =
   (α_ X X X).hom ≫ (X ◁ ((β_ X X).hom ≫ μ)) ≫ (β_ X X).hom ≫ μ
  simp only [comp_whiskerRight, whiskerLeft_comp, assoc]
  rw [braiding_naturality_left_assoc, ← assoc ((β_ X X).hom ▷ X), bg1_3,
   braiding_naturality_right_assoc X μ, hμ]
  simp only [assoc]
 one_mul := (bg1_K (c := ⟨A.1⟩) (m := ⟨A.1⟩) A.one A.mul).2 A.mul_one
 mul_one := by
  let X := bg1_O.mk A.1; let η : 𝟙_ (bg1_O B) ⟶ X := A.one
  have h : (η ▷ X) ≫ bg1_h A.mul = (λ_ X).hom := A.one_mul
  change (X ◁ η) ≫ (β_ X X).hom ≫ bg1_h A.mul = (ρ_ X).hom
  rw [braiding_naturality_right_assoc, h, braiding_tensorUnit_right, assoc, Iso.inv_hom_id,
   Category.comp_id]
private lemma isOp_op (A : AlgObj B) : IsOppositeAlg A (opAlg A) :=
 ⟨.refl B _, B.comp_id _, bg1_z _⟩
private lemma bg1_M {A P : AlgObj B} (h : IsOppositeAlg A P) : Nonempty (AlgIso P (opAlg A)) :=
 let ⟨e, u, m⟩ := h; ⟨⟨e, m, u⟩⟩
private noncomputable def isoUnit {U₁ U₂ : AlgObj B}
 (h₁ : IsUnitAlg U₁) (h₂ : IsUnitAlg U₂) : AlgIso U₁ U₂ :=
 (Classical.choice ((isUA_iff U₁).1 h₁)).trans (Classical.choice ((isUA_iff U₂).1 h₂)).symm
private noncomputable def isoOp {A P₁ P₂ : AlgObj B}
 (h₁ : IsOppositeAlg A P₁) (h₂ : IsOppositeAlg A P₂) : AlgIso P₁ P₂ :=
 (Classical.choice (bg1_M h₁)).trans (Classical.choice (bg1_M h₂)).symm
private def opCgr {A C : AlgObj B} (e : AlgIso A C) : AlgIso (opAlg A) (opAlg C) := ⟨e.1, by
  change B.comp (B.comp (B.braid _ _) A.mul) e.1.hom =
   B.comp (B.tensorHom e.1.hom e.1.hom) (B.comp (B.braid _ _) C.mul)
  rw [B.comp_assoc, e.2, ← B.comp_assoc, ← B.braid_natural, B.comp_assoc], e.3⟩
private def bg1_f (A : AlgObj B) : AlgObj (bg1_x B) := ⟨A.1, A.2, A.3, A.4, A.5, A.6⟩
private def bg1_H (A : AlgObj (bg1_x B)) : AlgObj B := ⟨A.1, A.2, A.3, A.4, A.5, A.6⟩
private def revOpAlg (A : AlgObj B) : AlgObj B := bg1_H (opAlg (bg1_f A))
private lemma isROp_rOp (A : AlgObj B) : IsRevOppositeAlg A (revOpAlg A) :=
 ⟨.refl B _, B.comp_id _, bg1_z _⟩
private lemma bg1_Q {A P : AlgObj B} (h : IsRevOppositeAlg A P) :
 Nonempty (AlgIso P (revOpAlg A)) :=
 let ⟨e, u, m⟩ := h; ⟨⟨e, m, u⟩⟩
private noncomputable def isoROp {A P₁ P₂ : AlgObj B}
 (h₁ : IsRevOppositeAlg A P₁) (h₂ : IsRevOppositeAlg A P₂) : AlgIso P₁ P₂ :=
 (Classical.choice (bg1_Q h₁)).trans (Classical.choice (bg1_Q h₂)).symm
private def rOpCgr {A C : AlgObj B} (e : AlgIso A C) : AlgIso (revOpAlg A) (revOpAlg C) :=
 ⟨e.1, (opCgr (B := bg1_x B) (A := bg1_f A) (C := bg1_f C)
  ⟨⟨e.1.1, e.1.2, e.1.3, e.1.4⟩, e.2, e.3⟩).2, e.3⟩
private def bg1_Z (A C : AlgObj B) :
 AlgIso (bg1_H (tensorAlg (bg1_f C) (bg1_f A))) (tensorAlg A C) where
 toIso := ⟨B.braid C.1 A.1, B.braidInv _ _, B.braid_inv _ _, B.inv_braid _ _⟩
 map_mul := by
  let X := bg1_O.mk A.1; let Y := bg1_O.mk C.1
  change B.comp (tensorAlg (bg1_f C) (bg1_f A)).mul _ = _
  rw [bg1_L (bg1_f C) (bg1_f A)]
  change ((α_ Y X (Y ⊗ X)).hom ≫ (Y ◁ ((α_ X Y X).inv ≫ ((β_ Y X).inv ▷ X) ≫ (α_ Y X X).hom)) ≫
    (α_ Y Y (X ⊗ X)).inv ≫ (bg1_h C.mul ⊗ₘ bg1_h A.mul)) ≫ (β_ Y X).hom =
   ((β_ Y X).hom ⊗ₘ (β_ Y X).hom) ≫ tensorμ X Y X Y ≫ (bg1_h A.mul ⊗ₘ bg1_h C.mul)
  simp only [assoc]; rw [braiding_naturality]; simp only [← assoc]; congr 1; dsimp only [tensorμ]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc Y (α_ Y X X).hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
   ← whiskerLeft_comp_assoc Y ((β_ Y X).inv ▷ X), ← comp_whiskerRight, Iso.inv_hom_id,
   id_whiskerRight, whiskerLeft_id, Category.id_comp,
   ← whiskerLeft_comp_assoc Y (α_ X Y X).inv, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
   tensorHom_def']; monoidal
 map_one := by
  let X := bg1_O.mk A.1; let Y := bg1_O.mk C.1
  change ((λ_ (𝟙_ (bg1_O B))).inv ≫ (bg1_h C.one ⊗ₘ bg1_h A.one)) ≫ (β_ Y X).hom =
   (λ_ (𝟙_ (bg1_O B))).inv ≫ (bg1_h A.one ⊗ₘ bg1_h C.one)
  rw [assoc, braiding_naturality, ← assoc, braiding_tensorUnit_left]; congr 1; monoidal
private lemma RightModHom.ext {A : AlgObj B} {M N : RightMod A}
 {f g : RightModHom M N} (h : f.hom = g.hom) : f = g := by cases f; cases g; cases h; rfl
private lemma RightModHom.comp_assoc {A : AlgObj B}
 {K L M N : RightMod A} (f : RightModHom K L) (g : RightModHom L M) (h : RightModHom M N) :
 (f.comp g).comp h = f.comp (g.comp h) := ext (B.comp_assoc _ _ _)
private lemma RightModHom.id_comp {A : AlgObj B} {M N : RightMod A}
 (f : RightModHom M N) : (RightModHom.id M).comp f = f := ext (B.id_comp _)
private lemma RightModHom.comp_id {A : AlgObj B} {M N : RightMod A}
 (f : RightModHom M N) : f.comp (RightModHom.id N) = f := ext (B.comp_id _)
private def RightModIso.refl {A : AlgObj B} (M : RightMod A) :
 RightModIso M M := ⟨.id M, .id M, B.id_comp _, B.id_comp _⟩
private def RightModIso.symm {A : AlgObj B} {M N : RightMod A}
 (e : RightModIso M N) : RightModIso N M := ⟨e.inv, e.hom, e.4, e.3⟩
private def RightModIso.trans {A : AlgObj B} {L M N : RightMod A}
 (e₁ : RightModIso L M) (e₂ : RightModIso M N) : RightModIso L N :=
 ⟨e₁.hom.comp e₂.hom, e₂.inv.comp e₁.inv,
  by have h : B.comp e₂.hom.hom e₂.inv.hom = _ := e₂.3
     change B.comp (B.comp _ _) (B.comp _ _) = _
     rw [B.comp_assoc, ← B.comp_assoc e₂.hom.hom, h, B.id_comp]; exact e₁.3,
  by have h : B.comp e₁.inv.hom e₁.hom.hom = _ := e₁.4
     change B.comp (B.comp _ _) (B.comp _ _) = _
     rw [B.comp_assoc, ← B.comp_assoc e₁.inv.hom, h, B.id_comp]; exact e₂.4⟩
private lemma RightModIso.hom_comp_inv {A : AlgObj B} {M N : RightMod A}
 (e : RightModIso M N) : e.hom.comp e.inv = .id M := ext e.3
private lemma RightModIso.inv_comp_hom {A : AlgObj B} {M N : RightMod A}
 (e : RightModIso M N) : e.inv.comp e.hom = .id N := ext e.4
private lemma bg1_r {A : AlgObj B} {L M N : RightMod A}
 (e : RightModIso L M) (f : RightModHom L N) : e.hom.comp (e.inv.comp f) = f := by
 rw [← comp_assoc, e.hom_comp_inv, id_comp]
private lemma bg1_n {A : AlgObj B} {L M N : RightMod A}
 (e : RightModIso L M) (f : RightModHom M N) : e.inv.comp (e.hom.comp f) = f := by
 rw [← comp_assoc, e.inv_comp_hom, id_comp]
private lemma RightModIso.cancel_right {A : AlgObj B} {L M N : RightMod A}
 {f g : RightModHom L M} (e : RightModIso M N) (h : f.comp e.hom = g.comp e.hom) : f = g := by
 simpa only [comp_assoc, e.hom_comp_inv, comp_id] using congrArg (·.comp e.inv) h
private lemma RightModIso.cancel_left {A : AlgObj B} {L M N : RightMod A}
 (e : RightModIso L M) {f g : RightModHom M N} (h : e.hom.comp f = e.hom.comp g) : f = g := by
 simpa only [bg1_n] using congrArg (e.inv.comp ·) h
private def bg1_v {A : AlgObj B} {M N : RightMod A}
 (h : B.Hom M.carrier N.carrier) (i : B.Hom N.carrier M.carrier)
 (hi : B.comp h i = B.id _) (ih : B.comp i h = B.id _)
 (c : B.comp (B.tensorHom h (B.id _)) N.act = B.comp M.act h) : RightModIso M N := ⟨⟨h, c⟩, ⟨i, by
  let e : (bg1_O.mk M.carrier) ≅ ⟨N.carrier⟩ := ⟨h, i, hi, ih⟩
  have c' : (e.hom ▷ ⟨A.carrier⟩) ≫ bg1_h N.act = bg1_h M.act ≫ e.hom := c
  change (e.inv ▷ ⟨A.carrier⟩) ≫ bg1_h M.act = bg1_h N.act ≫ e.inv
  rw [← Iso.cancel_iso_hom_right _ _ e, assoc, ← c', ← comp_whiskerRight_assoc, e.inv_hom_id,
   id_whiskerRight, Category.id_comp, assoc, e.inv_hom_id, Category.comp_id]⟩, hi, ih⟩
private def bg1_B {A : AlgObj B} {x : B.Obj}
 {a b : B.Hom (B.tensor x A.carrier) x} {p q r s} (h : a = b) :
 RightModIso (⟨x, a, p, q⟩ : RightMod A) ⟨x, b, r, s⟩ :=
 bg1_v (B.id x) (B.id x) (B.id_comp _) (B.id_comp _) (h ▸ (bg1_z a).symm)
private def cLMod {A : AlgObj B} (V : B.Obj) (M : RightMod A) : RightMod A where
 carrier := B.tensor V M.carrier
 act := leftTensorAct V M
 act_assoc := by
  let v := bg1_O.mk V; let m := bg1_O.mk M.1; let a := bg1_O.mk A.1
  have h : (bg1_h M.act ▷ a) ≫ bg1_h M.act = (α_ m a a).hom ≫ (m ◁ bg1_h A.mul) ≫ bg1_h M.act :=
   M.act_assoc
  change (((α_ v m a).hom ≫ (v ◁ bg1_h M.act)) ▷ a) ≫ (α_ v m a).hom ≫ (v ◁ bg1_h M.act) =
   (α_ (v ⊗ m) a a).hom ≫ ((v ⊗ m) ◁ bg1_h A.mul) ≫ (α_ v m a).hom ≫ (v ◁ bg1_h M.act)
  simp only [comp_whiskerRight, assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, h, whiskerLeft_comp, whiskerLeft_comp,
   pentagon_assoc, ← associator_naturality_right_assoc]
 act_one := by
  let v := bg1_O.mk V; let m := bg1_O.mk M.1
  let η : 𝟙_ (bg1_O B) ⟶ ⟨A.1⟩ := A.one
  change ((v ⊗ m) ◁ η) ≫ (α_ v m _).hom ≫ (v ◁ bg1_h M.act) = (ρ_ (v ⊗ m)).hom
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
   show (m ◁ η) ≫ bg1_h M.act = (ρ_ m).hom from M.act_one, rightUnitor_tensor_hom]
private def cLData {A : AlgObj B} (V : B.Obj) (M : RightMod A) :
 LeftTensorData V M := ⟨cLMod V M, .refl B _, bg1_z _⟩
private def cLHom {A : AlgObj B} {V₁ V₂ : B.Obj} {M₁ M₂ : RightMod A}
 (f : B.Hom V₁ V₂) (g : RightModHom M₁ M₂) : RightModHom (cLMod V₁ M₁) (cLMod V₂ M₂) :=
 ⟨B.tensorHom f g.hom, by
  let a := bg1_O.mk A.carrier
  have h : (bg1_h g.hom ▷ a) ≫ bg1_h M₂.act = bg1_h M₁.act ≫ bg1_h g.hom := g.comm
  change ((bg1_h f ⊗ₘ bg1_h g.hom) ▷ a) ≫ (α_ ⟨V₂⟩ _ a).hom ≫ (⟨V₂⟩ ◁ bg1_h M₂.act) =
   ((α_ ⟨V₁⟩ _ a).hom ≫ (⟨V₁⟩ ◁ bg1_h M₁.act)) ≫ (bg1_h f ⊗ₘ bg1_h g.hom)
  rw [tensorHom_def, comp_whiskerRight, assoc, associator_naturality_middle_assoc,
   ← whiskerLeft_comp, h, whiskerLeft_comp, associator_naturality_left_assoc]
  simp only [assoc]; rw [← whisker_exchange_assoc]⟩
private lemma bg1_s (V : B.Obj) {X Y Z : B.Obj} (f : B.Hom X Y) (g : B.Hom Y Z) :
 B.tensorHom (B.id V) (B.comp f g) = B.comp (B.tensorHom (B.id V) f) (B.tensorHom (B.id V) g) := by
 rw [← B.tensor_comp, B.id_comp]
private lemma bg1_m {A : AlgObj B} (V : B.Obj) {L M N : RightMod A}
 (f : RightModHom L M) (g : RightModHom M N) :
 (cLHom (B.id V) f).comp (cLHom (B.id V) g) = cLHom (B.id V) (f.comp g) := ext (bg1_s V _ _).symm
private def cLIso {A : AlgObj B} (V : B.Obj) {M₁ M₂ : RightMod A}
 (e : RightModIso M₁ M₂) : RightModIso (cLMod V M₁) (cLMod V M₂) :=
 ⟨cLHom (B.id V) e.hom, cLHom (B.id V) e.inv,
  by change B.comp (B.tensorHom _ _) (B.tensorHom _ _) = _
     rw [← bg1_s, show B.comp e.hom.hom e.inv.hom = B.id _ from e.3, B.tensor_id]; rfl,
  by change B.comp (B.tensorHom _ _) (B.tensorHom _ _) = _
     rw [← bg1_s, show B.comp e.inv.hom e.hom.hom = B.id _ from e.4, B.tensor_id]; rfl⟩
private lemma bg1_2 {A : AlgObj B} (V : B.Obj) {M N : RightMod A}
 (e : RightModIso M N) : (cLHom (B.id V) e.hom).comp (cLHom (B.id V) e.inv) = .id _ :=
 (cLIso V e).hom_comp_inv
private lemma bg1_F {A : AlgObj B} (V : B.Obj) {M N : RightMod A}
 (e : RightModIso M N) : (cLHom (B.id V) e.inv).comp (cLHom (B.id V) e.hom) = .id _ :=
 (cLIso V e).inv_comp_hom
private lemma bg1_R {A : AlgObj B} (V : B.Obj) {L M : RightMod A}
 (e : RightModIso L M) {N} (f : RightModHom (cLMod V L) N) :
 (cLHom (B.id V) e.hom).comp ((cLHom (B.id V) e.inv).comp f) = f := bg1_r (cLIso V e) f
private def cLAsc {A : AlgObj B} (V W : B.Obj) (M : RightMod A) :
 RightModHom (cLMod (B.tensor V W) M) (cLMod V (cLMod W M)) := ⟨B.assoc V W M.carrier, by
  let v := bg1_O.mk V; let w := bg1_O.mk W; let m := bg1_O.mk M.carrier
  change ((α_ v w m).hom ▷ ⟨A.carrier⟩) ≫ (α_ v (w ⊗ m) _).hom ≫
    (v ◁ ((α_ w m _).hom ≫ (w ◁ bg1_h M.act))) =
   ((α_ (v ⊗ w) m _).hom ≫ ((v ⊗ w) ◁ bg1_h M.act)) ≫ (α_ v w m).hom
  simp only [whiskerLeft_comp, assoc]; rw [pentagon_assoc, associator_naturality_right]⟩
private def cLUnit {A : AlgObj B} (M : RightMod A) :
 RightModHom (cLMod B.unit M) M := ⟨B.leftUnitor M.carrier, by
  let m := bg1_O.mk M.carrier
  change ((λ_ m).hom ▷ ⟨A.carrier⟩) ≫ bg1_h M.act =
   ((α_ (𝟙_ (bg1_O B)) m _).hom ≫ (_ ◁ bg1_h M.act)) ≫ (λ_ m).hom
  rw [assoc, leftUnitor_naturality, leftUnitor_tensor_hom_assoc, Iso.hom_inv_id_assoc]⟩
private def bg1_d {A : AlgObj B} {V : B.Obj} {M : RightMod A}
 (d : LeftTensorData V M) : RightModIso d.mod (cLMod V M) :=
 bg1_v d.iso.hom d.iso.inv d.iso.3 d.iso.4 d.act_eq.symm
private lemma bg1_l {A : AlgObj B} {M N : RightMod A}
 {f g : RightModHom M N} (h : f = g) : f.hom = g.hom := congrArg RightModHom.hom h
private lemma rmext {B₁ B₂ : BraidedFusionCat} {A₁ : AlgObj B₁} {A₂ : AlgObj B₂}
 {M₁ N₁ : RightMod A₁} {M₂ N₂ : RightMod A₂}
 {f₁ g₁ : RightModHom M₁ N₁} {f₂ g₂ : RightModHom M₂ N₂}
 (h : f₁ = g₁) (he : (f₁.hom = g₁.hom) = (f₂.hom = g₂.hom) := by rfl) : f₂ = g₂ :=
 ext (he.mp (bg1_l h))
private def mkMCE {A C : AlgObj B}
 (toFun : RightMod A → RightMod C) (invFun : RightMod C → RightMod A)
 (mapHom : ∀ {M N}, RightModHom M N → RightModHom (toFun M) (toFun N))
 (invMapHom : ∀ {P Q}, RightModHom P Q → RightModHom (invFun P) (invFun Q))
 (mapHom_id : ∀ M, mapHom (.id M) = .id (toFun M))
 (mapHom_comp : ∀ {L M N} (f : RightModHom L M) (g : RightModHom M N),
  mapHom (f.comp g) = (mapHom f).comp (mapHom g))
 (mapHom_add : ∀ {M N} (f g : RightModHom M N), mapHom (f.add g) = (mapHom f).add (mapHom g))
 (mapHom_smul : ∀ {M N} (c : ℂ) (f : RightModHom M N), mapHom (f.smul c) = (mapHom f).smul c)
 (invMapHom_id : ∀ P, invMapHom (.id P) = .id (invFun P))
 (invMapHom_comp : ∀ {P Q R} (f : RightModHom P Q) (g : RightModHom Q R),
  invMapHom (f.comp g) = (invMapHom f).comp (invMapHom g))
 (invMapHom_add : ∀ {P Q} (f g : RightModHom P Q),
  invMapHom (f.add g) = (invMapHom f).add (invMapHom g))
 (invMapHom_smul : ∀ {P Q} (c : ℂ) (f : RightModHom P Q),
  invMapHom (f.smul c) = (invMapHom f).smul c)
 (unitIso : ∀ M, RightModIso M (invFun (toFun M))) (unitIso_nat : ∀ {M N} (f : RightModHom M N),
  f.comp (unitIso N).hom = (unitIso M).hom.comp (invMapHom (mapHom f)))
 (counitIso : ∀ P, RightModIso (toFun (invFun P)) P)
 (counitIso_nat : ∀ {P Q} (f : RightModHom P Q),
  (mapHom (invMapHom f)).comp (counitIso Q).hom = (counitIso P).hom.comp f)
 (s : ∀ V M, RightModIso (toFun (cLMod V M)) (cLMod V (toFun M)))
 (s_nat : ∀ {V₁ V₂ M₁ M₂} (f : B.Hom V₁ V₂) (g : RightModHom M₁ M₂),
  (mapHom (cLHom f g)).comp (s V₂ M₂).hom = (s V₁ M₁).hom.comp (cLHom f (mapHom g)))
 (s_assoc : ∀ V W M,
  (mapHom (cLAsc V W M)).comp ((s V (cLMod W M)).hom.comp (cLHom (B.id V) (s W M).hom)) =
   (s (B.tensor V W) M).hom.comp (cLAsc V W (toFun M)))
 (s_unit : ∀ M, (s B.unit M).hom.comp (cLUnit (toFun M)) = mapHom (cLUnit M)) :
 ModuleCatEquiv A C :=
 let mI : ∀ {M N}, RightModIso M N → RightModIso (toFun M) (toFun N) := fun e =>
  ⟨mapHom e.hom, mapHom e.inv, by rw [← mapHom_comp, e.hom_comp_inv, mapHom_id]; rfl,
   by rw [← mapHom_comp, e.inv_comp_hom, mapHom_id]; rfl⟩
 let aI : ∀ {V M} (d : LeftTensorData V M) (e : LeftTensorData V (toFun M)),
   RightModIso (toFun d.mod) e.mod :=
  fun d e => (mI (bg1_d d)).trans ((s _ _).trans (bg1_d e).symm)
 { toFun, invFun, mapHom, invMapHom, mapHom_id, mapHom_comp, mapHom_add, mapHom_smul,
   invMapHom_id, invMapHom_comp, invMapHom_add, invMapHom_smul, unitIso, counitIso,
   unitIso_natural := unitIso_nat, counitIso_natural := counitIso_nat, actIso := aI,
   actIso_natural := fun d1 d2 e1 e2 f g p q hA hC => cancel_right (bg1_d e2) (by
    dsimp only [aI, RightModIso.trans, RightModIso.symm, mI]
    simp only [comp_assoc, (bg1_d e2).inv_comp_hom, comp_id,
     (ext hC : q.comp (bg1_d e2).1 = (bg1_d e1).1.comp (cLHom f (mapHom g))), bg1_n]
    rw [← comp_assoc (mapHom p), ← mapHom_comp,
     (ext hA : p.comp (bg1_d d2).1 = (bg1_d d1).1.comp (cLHom f g)),
     mapHom_comp, comp_assoc, s_nat])
   actIso_assoc := fun {V W M} d1 d2 d3 e1 e2 e3 e4 aA aC sC hA hC hS =>
    cancel_right (bg1_d e2) (cancel_right (cLIso V (bg1_d e1)) (by
     have hA' : aA.comp (bg1_d d2).1 = (bg1_d d3).1.comp ((cLAsc V W M).comp
       (cLHom (B.id V) (bg1_d d1).2)) := cancel_right (cLIso V (bg1_d d1)) (by
      dsimp only [cLIso]; simp only [comp_assoc, bg1_F, comp_id]; exact ext hA)
     dsimp only [aI, RightModIso.trans, RightModIso.symm, mI, cLIso]
     have hS' : sC.comp (bg1_d e2).1 =
      (bg1_d e3).1.comp (cLHom (B.id V) (aI d1 e1).1) := ext hS
     have hC' : aC.comp ((bg1_d e2).1.comp (cLHom (B.id V) (bg1_d e1).1)) =
      (bg1_d e4).1.comp (cLAsc V W (toFun M)) := ext hC
     dsimp only [aI, RightModIso.trans, RightModIso.symm, mI] at hS'
     simp only [comp_assoc]; rw [← comp_assoc sC, hS']
     simp only [comp_assoc, bg1_n, bg1_m, (bg1_d e1).inv_comp_hom, comp_id]
     rw [← bg1_m, ← comp_assoc (s V _).1, ← s_nat, ← comp_assoc (mapHom aA), ← mapHom_comp, hA']
     simp only [mapHom_comp, comp_assoc]
     rw [← comp_assoc (mapHom (cLHom _ (bg1_d d1).2)), ← mapHom_comp, bg1_F, mapHom_id,
      id_comp, s_assoc, hC', bg1_n]))
   actIso_unit := fun d e uA uC hA hC => by
    dsimp only [aI, RightModIso.trans, RightModIso.symm, mI]
    rw [(ext hA : uA = (bg1_d d).1.comp (cLUnit _)),
     (ext hC : uC = (bg1_d e).1.comp (cLUnit _)), mapHom_comp]
    simp only [comp_assoc, bg1_n, s_unit] }
private def bg1_a {A C : AlgObj B} (F : ModuleCatEquiv A C) (V : B.Obj)
 (M : RightMod A) : RightModIso (F.toFun (cLMod V M)) (cLMod V (F.toFun M)) :=
 F.actIso (cLData V M) (cLData V (F.toFun M))
private lemma bg1_i {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {V W : B.Obj} {M N : RightMod A} (f : B.Hom V W) (g : RightModHom M N) :
 (F.mapHom (cLHom f g)).comp (bg1_a F W N).hom = (bg1_a F V M).hom.comp (cLHom f (F.mapHom g)) :=
 F.actIso_natural (cLData _ _) (cLData _ _) (cLData _ _) (cLData _ _) f g _ _ (bg1_k _) (bg1_k _)
private lemma bg1_G {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {V W : B.Obj} {M N : RightMod A} (f : B.Hom V W) (g : RightModHom M N) :
 (cLHom f (F.mapHom g)).comp (bg1_a F W N).inv = (bg1_a F V M).inv.comp (F.mapHom (cLHom f g)) :=
 cancel_left (bg1_a F V M) (cancel_right (bg1_a F W N) (by
  simp only [comp_assoc, (bg1_a F W N).inv_comp_hom, comp_id, bg1_r, bg1_i]))
private lemma bg1_q {A C : AlgObj B} (F : ModuleCatEquiv A C)
 (V W : B.Obj) (M : RightMod A) : (F.mapHom (cLAsc V W M)).comp ((bg1_a F V (cLMod W M)).hom.comp
   (cLHom (B.id V) (bg1_a F W M).hom)) =
  (bg1_a F (B.tensor V W) M).hom.comp (cLAsc V W (F.toFun M)) :=
 F.actIso_assoc (cLData _ _) (cLData _ _) (cLData _ _) (cLData _ _) (cLData _ _) (cLData _ _)
  (cLData _ _) _ _ _ (bg1_A _ _ _) (bg1_A _ _ _) (bg1_k _)
private lemma bg1_u {A C : AlgObj B} (F : ModuleCatEquiv A C)
 (M : RightMod A) : (bg1_a F B.unit M).hom.comp (cLUnit (F.toFun M)) = F.mapHom (cLUnit M) :=
 F.actIso_unit (cLData _ _) (cLData _ _) _ _ (B.id_comp _).symm (B.id_comp _).symm
private lemma ModuleCatEquiv.mapHom_inj {A C : AlgObj B}
 (F : ModuleCatEquiv A C) {M N : RightMod A} : Function.Injective (@F.mapHom M N) :=
 fun f g h => cancel_right (F.unitIso N)
  ((F.unitIso_natural f).trans (h ▸ (F.unitIso_natural g).symm))
private def bg1_p {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {M N : RightMod A} (h : RightModHom (F.toFun M) (F.toFun N)) : RightModHom M N :=
 (F.unitIso M).hom.comp ((F.invMapHom h).comp (F.unitIso N).inv)
private lemma bg1_E {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {M N : RightMod A} (h : RightModHom (F.toFun M) (F.toFun N)) : F.mapHom (bg1_p F h) = h := by
 refine (fun {P Q} {f g : RightModHom P Q} (e : F.invMapHom f = F.invMapHom g) =>
  cancel_left (F.counitIso P) ((F.counitIso_natural f).symm.trans
   (e ▸ F.counitIso_natural g))) (cancel_left (F.unitIso M) ?_)
 simp only [← F.unitIso_natural, bg1_p, comp_assoc, (F.unitIso N).inv_comp_hom, comp_id]
private def ModuleCatEquiv.mapIso {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {M N : RightMod A} (e : RightModIso M N) : RightModIso (F.toFun M) (F.toFun N) :=
 ⟨F.mapHom e.hom, F.mapHom e.inv, by rw [← F.mapHom_comp, e.hom_comp_inv, F.mapHom_id]; rfl,
  by rw [← F.mapHom_comp, e.inv_comp_hom, F.mapHom_id]; rfl⟩
private def bg1_J {A C : AlgObj B} (F : ModuleCatEquiv A C)
 {P Q : RightMod C} (e : RightModIso P Q) : RightModIso (F.invFun P) (F.invFun Q) :=
 ⟨F.invMapHom e.hom, F.invMapHom e.inv,
  by rw [← F.invMapHom_comp, e.hom_comp_inv, F.invMapHom_id]; rfl,
  by rw [← F.invMapHom_comp, e.inv_comp_hom, F.invMapHom_id]; rfl⟩
private def ModuleCatEquiv.refl (A : AlgObj B) : ModuleCatEquiv A A :=
 mkMCE id id id id (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  .refl (fun _ => ext (bg1_k _)) .refl (fun _ => ext (bg1_k _)) (fun V M => .refl (cLMod V M))
  (fun _ _ => ext (bg1_k _)) (fun _ _ _ => ext (bg1_A _ _ _)) (fun _ => id_comp _)
private def ModuleCatEquiv.trans {A C D : AlgObj B}
 (F : ModuleCatEquiv A C) (G : ModuleCatEquiv C D) : ModuleCatEquiv A D :=
 mkMCE (fun M => G.toFun (F.toFun M)) (fun P => F.invFun (G.invFun P))
  (fun f => G.mapHom (F.mapHom f)) (fun f => F.invMapHom (G.invMapHom f))
  (fun _ => by rw [F.mapHom_id, G.mapHom_id]) (fun _ _ => by rw [F.mapHom_comp, G.mapHom_comp])
  (fun _ _ => by rw [F.mapHom_add, G.mapHom_add]) (fun _ _ => by rw [F.mapHom_smul, G.mapHom_smul])
  (fun _ => by rw [G.invMapHom_id, F.invMapHom_id])
  (fun _ _ => by rw [G.invMapHom_comp, F.invMapHom_comp])
  (fun _ _ => by rw [G.invMapHom_add, F.invMapHom_add])
  (fun _ _ => by rw [G.invMapHom_smul, F.invMapHom_smul])
  (fun M => (F.unitIso M).trans (bg1_J F (G.unitIso (F.toFun M)))) (fun f => by
   dsimp only [RightModIso.trans, bg1_J]
   rw [← comp_assoc, F.unitIso_natural, comp_assoc, ← F.invMapHom_comp, G.unitIso_natural,
    F.invMapHom_comp, comp_assoc])
  (fun P => (G.mapIso (F.counitIso (G.invFun P))).trans (G.counitIso P)) (fun f => by
   dsimp only [RightModIso.trans, ModuleCatEquiv.mapIso]
   rw [← comp_assoc, ← G.mapHom_comp, F.counitIso_natural, G.mapHom_comp, comp_assoc,
    G.counitIso_natural, ← comp_assoc])
  (fun V M => (G.mapIso (bg1_a F V M)).trans (bg1_a G V (F.toFun M))) (fun f g => by
   dsimp only [RightModIso.trans, ModuleCatEquiv.mapIso]
   rw [← comp_assoc, ← G.mapHom_comp, bg1_i, G.mapHom_comp, comp_assoc, bg1_i, ← comp_assoc])
  (fun V W M => by
   dsimp only [RightModIso.trans, ModuleCatEquiv.mapIso]
   rw [← bg1_m, comp_assoc (G.mapHom _), ← comp_assoc (bg1_a G V _).1, ← bg1_i]
   simp only [← comp_assoc, ← G.mapHom_comp]; rw [comp_assoc (F.mapHom _), bg1_q, G.mapHom_comp]
   simp only [comp_assoc, ← bg1_q G V W (F.toFun M)])
  (fun M => by
   dsimp only [RightModIso.trans, ModuleCatEquiv.mapIso]
   rw [comp_assoc, bg1_u, ← G.mapHom_comp, bg1_u])
private def ModuleCatEquiv.symm {A C : AlgObj B} (F : ModuleCatEquiv A C) : ModuleCatEquiv C A :=
 let eI V P := (F.counitIso (cLMod V P)).trans
  ((cLIso V (F.counitIso P).symm).trans (bg1_a F V (F.invFun P)).symm)
 let sI : ∀ V P, RightModIso (F.invFun (cLMod V P)) (cLMod V (F.invFun P)) := fun V P =>
  ⟨bg1_p F (eI V P).hom, bg1_p F (eI V P).inv,
   bg1_l (F.mapHom_inj (show F.mapHom ((bg1_p F _).comp (bg1_p F _)) = F.mapHom (.id _) by
    simp only [F.mapHom_comp, bg1_E, (eI V P).hom_comp_inv, F.mapHom_id])),
   bg1_l (F.mapHom_inj (show F.mapHom ((bg1_p F _).comp (bg1_p F _)) = F.mapHom (.id _) by
    simp only [F.mapHom_comp, bg1_E, (eI V P).inv_comp_hom, F.mapHom_id]))⟩
 have ch : ∀ V P, (F.mapHom (sI V P).1).comp ((bg1_a F V (F.invFun P)).1.comp
   (cLHom (B.id V) (F.counitIso P).1)) = (F.counitIso (cLMod V P)).1 := fun V P => by
  dsimp only [sI, eI, RightModIso.trans, RightModIso.symm, cLIso]
  simp only [bg1_E, comp_assoc, bg1_n, bg1_F, comp_id]
 mkMCE F.invFun F.toFun F.invMapHom F.mapHom
  F.invMapHom_id F.invMapHom_comp F.invMapHom_add F.invMapHom_smul
  F.mapHom_id F.mapHom_comp F.mapHom_add F.mapHom_smul (fun P => (F.counitIso P).symm)
  (fun {P Q} f => cancel_left (F.counitIso P) (cancel_right (F.counitIso Q) (by
   dsimp only [RightModIso.symm]; simp only [comp_assoc, (F.counitIso Q).inv_comp_hom, comp_id,
    F.counitIso_natural, bg1_r]))) (fun M => (F.unitIso M).symm)
  (fun {M N} f => cancel_left (F.unitIso M) (cancel_right (F.unitIso N) (by
   dsimp only [RightModIso.symm]
   simp only [comp_assoc, (F.unitIso N).inv_comp_hom, comp_id, ← F.unitIso_natural, bg1_r]))) sI
  (fun {V W P Q} f g => F.mapHom_inj (cancel_right (bg1_a F W (F.invFun Q))
   (cancel_right (cLIso W (F.counitIso Q)) (by
    have t : (cLHom f (F.mapHom (F.invMapHom g))).comp (cLHom (B.id W) (F.counitIso Q).1) =
      (cLHom (B.id V) (F.counitIso P).1).comp (cLHom f g) := ext (by
     change B.comp (B.tensorHom _ _) (B.tensorHom _ _) = B.comp (B.tensorHom _ _) (B.tensorHom _ _)
     rw [← B.tensor_comp, ← B.tensor_comp, B.comp_id, B.id_comp]
     exact congrArg (B.tensorHom f) (bg1_l (F.counitIso_natural g)))
    dsimp only [cLIso]; simp only [F.mapHom_comp, comp_assoc, ch, F.counitIso_natural, bg1_i, t]
    rw [← comp_assoc (bg1_a F V _).1, ← comp_assoc (F.mapHom _), ch]))))
  (fun V W P => F.mapHom_inj (cancel_right (bg1_a F V (cLMod W (F.invFun P)))
   (cancel_right (cLIso V (bg1_a F W (F.invFun P)))
    (cancel_right (cLIso V (cLIso W (F.counitIso P))) (by
     dsimp only [cLIso]; simp only [F.mapHom_comp, comp_assoc]
     rw [← comp_assoc (F.mapHom (cLHom _ (sI W P).1)), bg1_i,
      comp_assoc (bg1_a F V _).1, ← comp_assoc (cLHom _ (F.mapHom _)), bg1_m, bg1_m,
      comp_assoc (F.mapHom (sI W P).1), ch W P,
      ← comp_assoc (bg1_a F V _).1, ← comp_assoc (F.mapHom (sI V _).1),
      (comp_assoc _ _ _).trans (ch V _), F.counitIso_natural]
     have h := congrArg (·.comp (cLHom (B.id V) (cLHom (B.id W) (F.counitIso P).1)))
      (bg1_q F V W (F.invFun P))
     have t : (cLAsc V W (F.toFun (F.invFun P))).comp
       (cLHom (B.id V) (cLHom (B.id W) (F.counitIso P).1)) =
       (cLHom (B.id _) (F.counitIso P).1).comp (cLAsc V W P) := ext (by
      change B.comp (B.assoc V W _) (B.tensorHom _ (B.tensorHom _ _)) =
       B.comp (B.tensorHom _ _) (B.assoc V W _)
      rw [← B.assoc_natural (B.id V) (B.id W), B.tensor_id])
     simp only [comp_assoc, t, bg1_m] at h ⊢
     rw [h, ← comp_assoc (bg1_a F _ _).1, ← comp_assoc (F.mapHom _), ch])))))
  (fun P => F.mapHom_inj (cancel_right (F.counitIso P) (by
   simp only [F.mapHom_comp, comp_assoc, F.counitIso_natural, ← bg1_u,
    show (cLUnit (F.toFun (F.invFun P))).comp (F.counitIso P).1 =
     (cLHom (B.id B.unit) (F.counitIso P).1).comp (cLUnit P) from
     ext (B.leftUnitor_natural _).symm]
   rw [← comp_assoc (bg1_a F B.unit _).1, ← comp_assoc (F.mapHom _), ch])))
private lemma bg1_Y {A C : AlgObj B} (F : ModuleCatEquiv A C) (V : B.Obj) (P : RightMod C) :
 (F.mapHom (bg1_a F.symm V P).hom).comp ((bg1_a F V (F.invFun P)).hom.comp
  (cLHom (B.id V) (F.counitIso P).hom)) = (F.counitIso (cLMod V P)).hom := by
 have h : (bg1_a F.symm V P).hom = bg1_p F (((F.counitIso (cLMod V P)).trans
   ((cLIso V (F.counitIso P).symm).trans (bg1_a F V (F.invFun P)).symm)).hom) := ext (by
  dsimp only [bg1_a, ModuleCatEquiv.symm, mkMCE, cLData, bg1_d, bg1_v,
   BraidedFusionCat.Iso.refl, RightModIso.trans, RightModIso.symm, RightModHom.comp]
  exact (congrArg (B.comp · _) (bg1_l (F.invMapHom_id (cLMod V P)))).trans
   ((B.id_comp _).trans (B.comp_id _)))
 rw [(congrArg F.mapHom h).trans (bg1_E F _)]
 change ((F.counitIso _).hom.comp ((cLHom _ (F.counitIso P).inv).comp (bg1_a F V _).inv)).comp
  _ = _; simp only [comp_assoc, bg1_n, bg1_F, comp_id]
private lemma bg1_P {M N P Q : B.Obj} (f : B.Hom M N) (g : B.Hom P Q)
 (a : B.Hom (B.tensor M Q) M) (b : B.Hom (B.tensor N Q) N)
 (h : B.comp (B.tensorHom f (B.id Q)) b = B.comp a f) :
 B.comp (B.tensorHom f (B.id P)) (B.comp (B.tensorHom (B.id N) g) b) =
  B.comp (B.comp (B.tensorHom (B.id M) g) a) f := by
 rw [← B.comp_assoc, ← B.tensor_comp, B.comp_id, B.id_comp,
  show B.tensorHom f g = B.comp (B.tensorHom (B.id M) g) (B.tensorHom f (B.id Q)) by
   rw [← B.tensor_comp, B.id_comp, B.comp_id], B.comp_assoc, h, ← B.comp_assoc]
private def bg1_w {A C : AlgObj B} (e : AlgIso A C) (P : RightMod C) : RightMod A where
 carrier := P.1
 act := B.comp (B.tensorHom (B.id P.1) e.1.hom) P.act
 act_assoc := by
  let p := bg1_O.mk P.1; let a := bg1_O.mk A.1; let c := bg1_O.mk C.1
  let f : a ⟶ c := e.1.hom
  have hm : (f ⊗ₘ f) ≫ bg1_h C.mul = bg1_h A.mul ≫ f := e.2.symm
  have ha : (bg1_h P.act ▷ c) ≫ bg1_h P.act = (α_ p c c).hom ≫ (p ◁ bg1_h C.mul) ≫ bg1_h P.act :=
   P.act_assoc
  change (((p ◁ f) ≫ bg1_h P.act) ▷ a) ≫ (p ◁ f) ≫ bg1_h P.act =
   (α_ p a a).hom ≫ (p ◁ bg1_h A.mul) ≫ (p ◁ f) ≫ bg1_h P.act
  simp only [comp_whiskerRight, assoc]
  rw [← whisker_exchange_assoc, ha, associator_naturality_right_assoc,
   associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← tensorHom_def,
   ← whiskerLeft_comp_assoc, hm, whiskerLeft_comp_assoc]
 act_one := by rw [← B.comp_assoc, ← bg1_s, e.3, P.act_one]
private lemma bg1_N {X Y : B.Obj} (V : B.Obj) (f : B.Hom X Y)
 {M : B.Obj} (a : B.Hom (B.tensor M Y) M) :
 B.comp (B.tensorHom (B.id (B.tensor V M)) f) (B.comp (B.assoc V M Y) (B.tensorHom (B.id V) a)) =
  B.comp (B.assoc V M X) (B.tensorHom (B.id V) (B.comp (B.tensorHom (B.id M) f) a)) := by
 rw [← B.tensor_id, ← B.comp_assoc, B.assoc_natural, B.comp_assoc, ← B.tensor_comp, B.id_comp]
private def bg1_4 {A C : AlgObj B} (e : AlgIso A C) : ModuleCatEquiv A C :=
 let h : ∀ {D E : AlgObj B} (i : AlgIso D E) {M N}, RightModHom M N →
  RightModHom (bg1_w i M) (bg1_w i N) := fun {_ _} i {_ _} f => ⟨f.hom, bg1_P _ _ _ _ f.comm⟩
 have ia : ∀ {D E : AlgObj B} (i : AlgIso D E) (M : RightMod D),
   (bg1_w i (bg1_w i.symm M)).act = M.act := fun i M => by
  change B.comp (B.tensorHom (B.id M.1) i.1.hom)
   (B.comp (B.tensorHom (B.id M.1) i.1.inv) M.act) = M.act
  rw [← B.comp_assoc, ← bg1_s, i.1.3, B.tensor_id, B.id_comp]
 mkMCE (bg1_w e.symm) (bg1_w e) (h e.symm) (h e)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  (fun M => bg1_B (ia e M).symm) (fun _ => ext (bg1_k _))
  (fun P => bg1_B (ia e.symm P)) (fun _ => ext (bg1_k _))
  (fun V M => bg1_B (bg1_N V e.1.inv M.act)) (fun _ _ => ext (bg1_k _))
  (fun _ _ _ => ext (bg1_A _ _ _)) (fun _ => ext (B.id_comp _))
private lemma meqRefl (A : AlgObj B) : MoritaEquiv A A := ⟨.refl A⟩
private lemma meqSymm {A C : AlgObj B} (h : MoritaEquiv A C) : MoritaEquiv C A :=
 let ⟨F⟩ := h; ⟨F.symm⟩
private lemma meqTrans {A C D : AlgObj B} (h₁ : MoritaEquiv A C)
 (h₂ : MoritaEquiv C D) : MoritaEquiv A D :=
 let ⟨F⟩ := h₁; let ⟨G⟩ := h₂; ⟨F.trans G⟩
private lemma meqIso {A C : AlgObj B} (e : AlgIso A C) : MoritaEquiv A C := ⟨bg1_4 e⟩
private structure bg1_I (A C : AlgObj B) where
 b : RightMod A
 l : RightModHom (cLMod C.carrier b) b
 lo : (cLHom C.one (.id b)).comp l = cLUnit b
 la : (cLHom C.opMul (.id b)).comp l = (cLAsc C.carrier C.carrier b).comp
  ((cLHom (B.id C.carrier) l).comp l)
private def bg1_o (A C : AlgObj B) : B.Hom A.1 (tensorAlg A C).1 :=
 B.comp (B.rightUnitorInv A.1) (B.tensorHom (B.id A.1) C.3)
private def bg1_j (A C : AlgObj B) : B.Hom C.1 (tensorAlg A C).1 :=
 B.comp (B.leftUnitorInv C.1) (B.tensorHom A.3 (B.id C.1))
private lemma bg1_S (A C : AlgObj B) : B.comp A.3 (bg1_o A C) = (tensorAlg A C).one ∧
 B.comp C.3 (bg1_j A C) = (tensorAlg A C).one ∧
 B.comp (B.tensorHom (bg1_o A C) (bg1_j A C)) (tensorAlg A C).mul = B.id _ ∧
 B.comp (B.tensorHom (bg1_j A C) (bg1_o A C)) (tensorAlg A C).mul = B.braid C.1 A.1 ∧
 B.comp (B.tensorHom (bg1_o A C) (bg1_o A C)) (tensorAlg A C).mul = B.comp A.2 (bg1_o A C) ∧
 B.comp (B.tensorHom (bg1_j A C) (bg1_j A C)) (tensorAlg A C).mul =
  B.comp C.2 (bg1_j A C) := by
 let X := bg1_O.mk A.1; let Y := bg1_O.mk C.1
 let u : 𝟙_ (bg1_O B) ⟶ X := A.3; let v : 𝟙_ (bg1_O B) ⟶ Y := C.3
 let p : X ⊗ X ⟶ X := A.2; let q : Y ⊗ Y ⟶ Y := C.2
 have uM : ∀ D : AlgObj B, @IsMonHom (bg1_O B) _ _ (𝟙_ (bg1_O B)) _ _ (bg1_e D).mon D.one :=
  fun D => let η : 𝟙_ (bg1_O B) ⟶ ⟨D.1⟩ := D.one; ⟨Category.id_comp η, by
   change (λ_ _).hom ≫ η = (η ⊗ₘ η) ≫ bg1_h D.mul
   rw [tensorHom_def', assoc, show (η ▷ _) ≫ bg1_h D.mul = (λ_ _).hom from D.one_mul,
    leftUnitor_naturality]⟩
 let mH D : 𝟙_ (Mon (bg1_O B)) ⟶ bg1_e D := @Mon.Hom.mk _ _ _ (𝟙_ _) (bg1_e D) D.one (uM D)
 refine ⟨?_, ?_, ?_, ?_, ((ρ_ (bg1_e A)).inv ≫ (bg1_e A ◁ mH C)).2.2.symm,
  ((λ_ (bg1_e C)).inv ≫ (mH A ▷ bg1_e C)).2.2.symm⟩
 · change u ≫ (ρ_ X).inv ≫ (X ◁ v) = (λ_ _).inv ≫ (u ⊗ₘ v); rw [tensorHom_def]; monoidal
 · change v ≫ (λ_ Y).inv ≫ (u ▷ Y) = (λ_ _).inv ≫ (u ⊗ₘ v); rw [tensorHom_def']; monoidal
 · change (((ρ_ X).inv ≫ (X ◁ v)) ⊗ₘ ((λ_ Y).inv ≫ (u ▷ Y))) ≫ tensorμ X Y X Y ≫
    (p ⊗ₘ q) = 𝟙 (X ⊗ Y)
   rw [← tensorHom_comp_tensorHom_assoc, ← id_tensorHom X v, ← tensorHom_id u Y,
    tensorμ_natural_assoc, id_tensorHom, tensorHom_id, tensorHom_comp_tensorHom,
    show (X ◁ u) ≫ p = (ρ_ X).hom from A.6, show (v ▷ Y) ≫ q = (λ_ Y).hom from C.5]
   simp only [tensorμ, braiding_tensorUnit_left, assoc]; monoidal
 · change (((λ_ Y).inv ≫ (u ▷ Y)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ v))) ≫ tensorμ X Y X Y ≫
    (p ⊗ₘ q) = (β_ Y X).hom
   rw [← tensorHom_comp_tensorHom_assoc, ← id_tensorHom X v, ← tensorHom_id u Y,
    tensorμ_natural_assoc, id_tensorHom, tensorHom_id, tensorHom_comp_tensorHom,
    show (u ▷ X) ≫ p = (λ_ X).hom from A.5, show (Y ◁ v) ≫ q = (ρ_ Y).hom from C.6]
   dsimp only [tensorμ]; monoidal
private lemma bg1_U {c m : bg1_O B} (μ : c ⊗ c ⟶ c) (f : m ⊗ c ⟶ m) :
 (((β_ c c).hom ≫ μ) ▷ m) ≫ (β_ c m).hom ≫ f =
  (α_ c c m).hom ≫ (c ◁ ((β_ c m).hom ≫ f)) ≫ (β_ c m).hom ≫ f ↔
 (f ▷ c) ≫ f = (α_ m c c).hom ≫ (m ◁ μ) ≫ f := by
 simp only [comp_whiskerRight, whiskerLeft_comp, assoc, braiding_naturality_left_assoc μ m,
  braiding_naturality_right_assoc c f]
 rw [← assoc ((β_ c c).hom ▷ m), bg1_3]
 simp only [braiding_tensor_right_hom, assoc, Iso.inv_hom_id_assoc]
 rw [Iso.cancel_iso_hom_left, ← whiskerLeftIso_hom, Iso.cancel_iso_hom_left,
  Iso.cancel_iso_inv_left, ← whiskerRightIso_hom, Iso.cancel_iso_hom_left,
  Iso.cancel_iso_hom_left, ← whiskerLeftIso_hom, Iso.cancel_iso_hom_left]
 exact ⟨fun h => by simpa only [Iso.hom_inv_id_assoc] using ((α_ m c c).hom ≫= h).symm,
  fun h => by rw [h, Iso.inv_hom_id_assoc]⟩
private lemma bg1_V {a c m : bg1_O B} (f : m ⊗ a ⟶ m) (g : m ⊗ c ⟶ m) :
 (((β_ c m).hom ≫ g) ▷ a) ≫ f = ((α_ c m a).hom ≫ (c ◁ f)) ≫ (β_ c m).hom ≫ g ↔
 (g ▷ a) ≫ f = (α_ m c a).hom ≫ (m ◁ (β_ c a).hom) ≫ (α_ m a c).inv ≫ (f ▷ c) ≫ g := by
 rw [comp_whiskerRight, assoc, assoc, braiding_naturality_right_assoc, braiding_tensor_right_hom]
 simp only [assoc, Iso.hom_inv_id_assoc, ← whiskerRightIso_hom (β_ c m) a, Iso.cancel_iso_hom_left]
private lemma bg1_C {T : AlgObj B} (M : RightMod T) {P Q : B.Obj}
 (p : B.Hom P T.1) (q : B.Hom Q T.1) :
 B.comp (B.tensorHom (B.comp (B.tensorHom (B.id M.1) p) M.2) (B.id Q))
  (B.comp (B.tensorHom (B.id M.1) q) M.2) = B.comp (B.assoc M.1 P Q)
  (B.comp (B.tensorHom (B.id M.1) (B.comp (B.tensorHom p q) T.mul)) M.2) := by
 let m := bg1_O.mk M.1; let t := bg1_O.mk T.1
 have h : (bg1_h M.2 ▷ t) ≫ bg1_h M.2 = (α_ m t t).hom ≫ (m ◁ bg1_h T.mul) ≫ bg1_h M.2 :=
  M.3
 change (((m ◁ bg1_h p) ≫ bg1_h M.2) ▷ ⟨Q⟩) ≫ (m ◁ bg1_h q) ≫ bg1_h M.2 =
  (α_ m _ _).hom ≫ (m ◁ ((bg1_h p ⊗ₘ bg1_h q) ≫ bg1_h T.mul)) ≫ bg1_h M.2
 rw [comp_whiskerRight, assoc, ← whisker_exchange_assoc, h, associator_naturality_right_assoc,
  associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← tensorHom_def,
  whiskerLeft_comp_assoc]
private def bg1_b {A C : AlgObj B} (M : RightMod (tensorAlg A C)) : bg1_I A C :=
 have w := bg1_S A C
 let aA := B.comp (B.tensorHom (B.id M.1) (bg1_o A C)) M.2
 let aC := B.comp (B.tensorHom (B.id M.1) (bg1_j A C)) M.2
 ⟨⟨M.1, aA, (bg1_C M _ _).trans (by rw [w.2.2.2.2.1, bg1_s, B.comp_assoc]),
   by dsimp only [aA]; rw [← B.comp_assoc, ← bg1_s, w.1, M.4]⟩,
  ⟨B.comp (B.braid C.1 M.1) aC, (bg1_V (a := ⟨A.1⟩) (c := ⟨C.1⟩)
    (m := ⟨M.1⟩) aA aC).2 (by
    have p1 := (bg1_C M (bg1_j A C) (bg1_o A C)).trans (by rw [w.2.2.2.1])
    have p2 := (bg1_C M (bg1_o A C) (bg1_j A C)).trans (congrArg (B.comp _)
     ((congrArg (fun k => B.comp (B.tensorHom _ k) _) w.2.2.1).trans
      ((congrArg (B.comp · _) (B.tensor_id _ _)).trans (B.id_comp _))))
    exact p1.trans (congrArg (fun k => B.comp _ (B.comp _ k))
     ((Iso.inv_hom_id_assoc (α_ (bg1_O.mk M.1) ⟨A.1⟩ ⟨C.1⟩)
      (bg1_h M.2)).symm.trans (congrArg _ p2.symm))))⟩,
  ext ((bg1_K (c := ⟨C.1⟩) (m := ⟨M.1⟩) C.3 aC).2
   (by change B.comp (B.tensorHom (B.id M.1) C.3) (B.comp _ _) = B.rightUnitor _
       rw [← B.comp_assoc, ← bg1_s, w.2.1, M.4])),
  ext ((bg1_U (c := ⟨C.1⟩) (m := ⟨M.1⟩) C.2 aC).2
   ((bg1_C M (bg1_j A C) (bg1_j A C)).trans (by rw [w.2.2.2.2.2, bg1_s, B.comp_assoc]; rfl)))⟩
private def bg1_g {A C : AlgObj B} (I : bg1_I A C) : RightMod (tensorAlg A C) :=
 let aC := B.comp (B.braidInv C.1 I.b.1) I.l.hom
 { carrier := I.b.1, act := B.comp (B.assocInv I.b.1 A.1 C.1)
    (B.comp (B.tensorHom I.b.act (B.id C.1)) aC)
   act_assoc := by
    let m := bg1_O.mk I.b.1; let a := bg1_O.mk A.1; let c := bg1_O.mk C.1
    let p : m ⊗ a ⟶ m := I.b.act; let q : m ⊗ c ⟶ m := aC
    let u : a ⊗ a ⟶ a := A.2; let v : c ⊗ c ⟶ c := C.2
    have ha : (p ▷ a) ≫ p = (α_ m a a).hom ≫ (m ◁ u) ≫ p := I.b.act_assoc
    let r : c ⊗ m ⟶ m := I.l.hom
    have he : (β_ c m).hom ≫ q = r := Iso.hom_inv_id_assoc (β_ c m) r
    have hc : (q ▷ c) ≫ q = (α_ m c c).hom ≫ (m ◁ v) ≫ q :=
     (bg1_U v q).1 (by rw [he]; exact bg1_l I.la)
    have k : (q ▷ a) ≫ p =
      (α_ m c a).hom ≫ (m ◁ (β_ c a).hom) ≫ (α_ m a c).inv ≫ (p ▷ c) ≫ q :=
     (bg1_V p q).1 (by rw [he]; exact I.l.comm)
    change (((α_ m a c).inv ≫ (p ▷ c) ≫ q) ▷ (a ⊗ c)) ≫ (α_ m a c).inv ≫ (p ▷ c) ≫ q =
     (α_ m (a ⊗ c) (a ⊗ c)).hom ≫ (m ◁ (tensorμ a c a c ≫ (u ⊗ₘ v))) ≫
      (α_ m a c).inv ≫ (p ▷ c) ≫ q
    simp only [comp_whiskerRight, whiskerLeft_comp, assoc, associator_inv_naturality_left_assoc]
    rw [← comp_whiskerRight_assoc (q ▷ a) p c, k]; simp only [comp_whiskerRight, assoc, hc]
    rw [← assoc (α_ m c c).hom, ← assoc (p ▷ c ▷ c),
     show (p ▷ c ▷ c) ≫ (α_ m c c).hom ≫ (m ◁ v) =
      (α_ (m ⊗ a) c c).hom ≫ ((m ⊗ a) ◁ v) ≫ (p ▷ c) by
      rw [associator_naturality_left_assoc, ← whisker_exchange]]
    simp only [assoc]
    rw [← assoc ((m ◁ (β_ c a).hom) ▷ c), ← assoc ((α_ m c a).hom ▷ c), ← assoc (p ▷ c ▷ a ▷ c),
     show (p ▷ c ▷ a ▷ c) ≫ ((α_ m c a).hom ▷ c) ≫ ((m ◁ (β_ c a).hom) ▷ c) ≫
       ((α_ m a c).inv ▷ c) = ((α_ (m ⊗ a) c a).hom ▷ c) ≫ (((m ⊗ a) ◁ (β_ c a).hom) ▷ c) ≫
       ((α_ (m ⊗ a) a c).inv ▷ c) ≫ ((p ▷ a) ▷ c ▷ c) by
      simp only [← comp_whiskerRight]; congr 1
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
       associator_inv_naturality_left]]
    simp only [assoc]
    rw [associator_naturality_left_assoc (p ▷ a), ← whisker_exchange_assoc (p ▷ a) v,
     ← comp_whiskerRight_assoc (p ▷ a) p, ha]
    simp only [comp_whiskerRight, assoc]
    rw [whisker_exchange_assoc (α_ m a a).hom v,
     show ((m ⊗ (a ⊗ a)) ◁ v) ≫ (m ◁ u) ▷ c ≫ p ▷ c ≫ q =
      (α_ m (a ⊗ a) (c ⊗ c)).hom ≫ (m ◁ (u ⊗ₘ v)) ≫ (α_ m a c).inv ≫ p ▷ c ≫ q by
      rw [tensorHom_def', whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
       ← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc]]
    simp only [tensorμ, whiskerLeft_comp, assoc]; monoidal
   act_one := by
    let m := bg1_O.mk I.b.1; let a := bg1_O.mk A.1; let c := bg1_O.mk C.1
    let p : m ⊗ a ⟶ m := I.b.act; let q : m ⊗ c ⟶ m := aC
    let u : 𝟙_ (bg1_O B) ⟶ a := A.3; let v : 𝟙_ (bg1_O B) ⟶ c := C.3
    have ha : (m ◁ u) ≫ p = (ρ_ m).hom := I.b.act_one
    let r : c ⊗ m ⟶ m := I.l.hom
    have hc : (m ◁ v) ≫ q = (ρ_ m).hom := (bg1_K v q).1 (by
     rw [show (β_ c m).hom ≫ q = r from Iso.hom_inv_id_assoc _ r]; exact bg1_l I.lo)
    change (m ◁ ((λ_ (𝟙_ (bg1_O B))).inv ≫ (u ⊗ₘ v))) ≫ (α_ m a c).inv ≫ (p ▷ c) ≫ q =
     (ρ_ m).hom
    rw [tensorHom_def, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
     associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
     ← whisker_exchange_assoc (m ◁ u) v, ← comp_whiskerRight_assoc, ha,
     whisker_exchange_assoc, hc]
    monoidal }
private lemma bg1_5 {A C : AlgObj B} (M : RightMod (tensorAlg A C)) :
 (bg1_g (bg1_b M)).act = M.2 := by
 dsimp only [bg1_g, bg1_b]
 refine (congrArg (B.comp _) (congrArg (B.comp _)
  ((B.comp_assoc _ _ _).symm.trans (by rw [B.inv_braid, B.id_comp])))).trans ?_
 rw [bg1_C, (bg1_S A C).2.2.1]
 refine (congrArg (B.comp _) (congrArg (B.comp _)
  ((congrArg (B.comp · _) (B.tensor_id _ _)).trans (B.id_comp _)))).trans ?_
 exact Iso.inv_hom_id_assoc (α_ (bg1_O.mk M.1) ⟨A.1⟩ ⟨C.1⟩) (bg1_h M.2)
private lemma bg1_1 {A C : AlgObj B} (I : bg1_I A C) : bg1_b (bg1_g I) = I := by
 rcases I with ⟨b, l, lo, la⟩
 let m := bg1_O.mk b.1; let a := bg1_O.mk A.1; let c := bg1_O.mk C.1
 let p : m ⊗ a ⟶ m := b.act; let q : c ⊗ m ⟶ m := l.hom
 let u : 𝟙_ (bg1_O B) ⟶ a := A.3; let v : 𝟙_ (bg1_O B) ⟶ c := C.3
 have ha : (bg1_b (bg1_g ⟨b, l, lo, la⟩)).b.act = b.act := by
  have hc : (m ◁ v) ≫ (β_ c m).inv ≫ q = (ρ_ m).hom := (bg1_K v ((β_ c m).inv ≫ q)).1
   (by rw [Iso.hom_inv_id_assoc]; exact bg1_l lo)
  change (m ◁ ((ρ_ a).inv ≫ (a ◁ v))) ≫ (α_ m a c).inv ≫ (p ▷ c) ≫ (β_ c m).inv ≫ q = p
  rw [whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc, hc]
  monoidal
 have hl : (bg1_b (bg1_g ⟨b, l, lo, la⟩)).l.hom = l.hom := by
  have h1 : (m ◁ u) ≫ p = (ρ_ m).hom := b.act_one
  change (β_ c m).hom ≫ (m ◁ ((λ_ c).inv ≫ (u ▷ c))) ≫ (α_ m a c).inv ≫ (p ▷ c) ≫
   (β_ c m).inv ≫ q = q
  rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h1]
  rw [show (m ◁ (λ_ c).inv) ≫ (α_ m _ c).inv ≫ ((ρ_ m).hom ▷ c) ≫ (β_ c m).inv ≫ q =
   (β_ c m).inv ≫ q by monoidal, Iso.hom_inv_id_assoc]
 have k : ∀ {x} {a1 a2 : B.Hom (B.tensor x A.1) x} {p1 q1 p2 q2}
   {l1 l2 : B.Hom (B.tensor C.1 x) x} {r1 r2 u1 v1 u2 v2}, a1 = a2 → l1 = l2 →
   (⟨⟨x, a1, p1, q1⟩, ⟨l1, r1⟩, u1, v1⟩ : bg1_I A C) = ⟨⟨x, a2, p2, q2⟩, ⟨l2, r2⟩, u2, v2⟩
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl => rfl
 exact k ha hl
private def bg1_c {A₁ A₂ C : AlgObj B} (F : ModuleCatEquiv A₁ A₂)
 (I : bg1_I A₁ C) : bg1_I A₂ C where
 b := F.toFun I.b
 l := (bg1_a F C.1 I.b).inv.comp (F.mapHom I.l)
 lo := by
  rw [← comp_assoc, ← F.mapHom_id I.b, bg1_G, comp_assoc, ← F.mapHom_comp, I.lo, ← bg1_u, bg1_n]
 la := cancel_left (bg1_a F (B.tensor C.1 C.1) I.b) (by
  rw [← comp_assoc (cLHom C.opMul _), ← F.mapHom_id I.b, bg1_G, comp_assoc, bg1_r,
   ← F.mapHom_comp, I.la, ← bg1_m]
  simp only [comp_assoc]
  rw [← comp_assoc (cLHom _ (F.mapHom I.l)), bg1_G, ← comp_assoc (bg1_a F _ I.b).hom, ← bg1_q]
  simp only [F.mapHom_comp, comp_assoc, bg1_R, bg1_r])
private def bg1_y {A : AlgObj B} (C V : B.Obj) (N : RightMod A) :
 RightModHom (cLMod C (cLMod V N)) (cLMod V (cLMod C N)) := ⟨B.comp (B.assocInv C V N.1)
  (B.comp (B.tensorHom (B.braid C V) (B.id N.1)) (B.assoc V C N.1)), by
  let c := bg1_O.mk C; let v := bg1_O.mk V
  let m := bg1_O.mk N.1; let a := bg1_O.mk A.1; let g : m ⊗ a ⟶ m := N.act
  change (((α_ c v m).inv ≫ ((β_ c v).hom ▷ m) ≫ (α_ v c m).hom) ▷ a) ≫
    (α_ v (c ⊗ m) a).hom ≫ (v ◁ ((α_ c m a).hom ≫ (c ◁ g))) =
   ((α_ c (v ⊗ m) a).hom ≫ (c ◁ ((α_ v m a).hom ≫ (v ◁ g)))) ≫
    (α_ c v m).inv ≫ ((β_ c v).hom ▷ m) ≫ (α_ v c m).hom
  simp only [comp_whiskerRight, whiskerLeft_comp, assoc]
  rw [pentagon_assoc, ← associator_naturality_right v c g, associator_naturality_left_assoc,
   ← whisker_exchange_assoc]; monoidal⟩
private lemma bg1_6 {A₁ A₂ : AlgObj B} (F : ModuleCatEquiv A₁ A₂) (C V : B.Obj) (N : RightMod A₁) :
 (cLHom (B.id C) (bg1_a F V N).1).comp (bg1_y C V (F.toFun N)) =
  (bg1_a F C (cLMod V N)).2.comp ((F.mapHom (bg1_y C V N)).comp
   ((bg1_a F V (cLMod C N)).1.comp (cLHom (B.id V) (bg1_a F C N).1))) := by
 have e1 : ∀ {D} (P : RightMod D), (cLAsc C V P).comp (bg1_y C V P) =
   (cLHom (B.braid C V) (.id P)).comp (cLAsc V C P) := fun P => ext (by
  change B.comp (B.assoc _ _ _) (B.comp (B.assocInv _ _ _) _) = _
  rw [← B.comp_assoc, B.assoc_inv, B.id_comp]; rfl)
 refine cancel_left (bg1_a F C (cLMod V N)) (cancel_left (F.mapIso
  (bg1_v _ _ (B.assoc_inv C V N.1) (B.inv_assoc _ _ _) (cLAsc C V N).comm))
  (cancel_right (cLIso V (bg1_a F C N)).symm ?_))
 dsimp only [ModuleCatEquiv.mapIso, bg1_v, RightModIso.symm, cLIso]
 simp only [comp_assoc, bg1_r, bg1_2, comp_id]
 have st := congrArg (·.comp ((bg1_y C V (F.toFun N)).comp (cLHom (B.id V) (bg1_a F C N).2)))
  (bg1_q F C V N)
 simp only [comp_assoc] at st; rw [st, ← comp_assoc (cLAsc C V _), e1, comp_assoc,
  ← comp_assoc (bg1_a F _ N).1, ← F.mapHom_id N, ← bg1_i, comp_assoc,
  ← comp_assoc (bg1_a F (B.tensor V C) N).1, ← bg1_q]
 simp only [comp_assoc, bg1_2, comp_id]
 rw [← comp_assoc (F.mapHom (cLHom _ _)), ← F.mapHom_comp, ← e1]
 simp only [F.mapHom_comp, comp_assoc]
private lemma bg1_X {A C : AlgObj B} (I J : bg1_I A C)
 (f : RightModHom I.b J.b) (hf : (cLHom (B.id C.1) f).comp J.l = I.l.comp f) :
 B.comp (B.tensorHom f.hom (B.id _)) (bg1_g J).act = B.comp (bg1_g I).act f.hom := by
 let c := bg1_O.mk C.1; let d := bg1_O.mk A.1
 let lI : c ⊗ ⟨I.b.1⟩ ⟶ ⟨I.b.1⟩ := I.l.hom
 let lJ : c ⊗ ⟨J.b.1⟩ ⟶ ⟨J.b.1⟩ := J.l.hom
 change (bg1_h f.hom ▷ (d ⊗ c)) ≫ (α_ _ d c).inv ≫ (bg1_h J.b.act ▷ c) ≫ (β_ c _).inv ≫ lJ =
  ((α_ _ d c).inv ≫ (bg1_h I.b.act ▷ c) ≫ (β_ c _).inv ≫ lI) ≫ bg1_h f.hom
 rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
  show (bg1_h f.hom ▷ d) ≫ bg1_h J.b.act = bg1_h I.b.act ≫ bg1_h f.hom from f.comm,
  comp_whiskerRight_assoc, braiding_inv_naturality_left_assoc,
  show (c ◁ bg1_h f.hom) ≫ lJ = lI ≫ bg1_h f.hom from bg1_l hf]
 simp only [assoc]
private def bg1_0 {A₁ A₂ : AlgObj B} (F : ModuleCatEquiv A₁ A₂)
 (C : AlgObj B) : ModuleCatEquiv (tensorAlg A₁ C) (tensorAlg A₂ C) :=
 let tF M := bg1_g (bg1_c F (bg1_b M)); let iF P := bg1_g (bg1_c F.symm (bg1_b P))
 let bH : ∀ {D} {M N : RightMod (tensorAlg D C)}, RightModHom M N →
  RightModHom (bg1_b M).b (bg1_b N).b := fun {_ _ _} f => ⟨f.1, bg1_P _ _ _ _ f.comm⟩
 let cM : ∀ {D E} (G : ModuleCatEquiv D E) {M N : RightMod (tensorAlg D C)}, RightModHom M N →
   RightModHom (bg1_g (bg1_c G (bg1_b M))) (bg1_g (bg1_c G (bg1_b N))) :=
  fun {_ _} G {_ _} f => ⟨(G.mapHom (bH f)).1,
   bg1_X (bg1_c G _) (bg1_c G _) (G.mapHom (bH f)) (by
   dsimp only [bg1_c]; rw [← comp_assoc, bg1_G, comp_assoc, ← G.mapHom_comp,
    show (cLHom (B.id C.1) (bH f)).comp _ = (bg1_b _).l.comp (bH f) from ext (by
     change B.comp (B.tensorHom _ f.1) (B.comp _ (B.comp _ _)) = B.comp (B.comp _ _) f.1
     rw [← B.comp_assoc, B.braid_natural, B.comp_assoc, bg1_P _ _ _ _ f.comm, ← B.comp_assoc]),
    G.mapHom_comp, comp_assoc])⟩
 let eG : ∀ {D E} (G : ModuleCatEquiv D E) (M : RightMod (tensorAlg D C)),
  RightModIso (G.toFun (bg1_b M).b) (bg1_b (bg1_g (bg1_c G (bg1_b M)))).b :=
  fun {_ _} G M => bg1_B (eq_of_heq ((by rintro _ rfl; rfl :
   ∀ K, bg1_b (bg1_g (bg1_c G (bg1_b M))) = K → HEq K.b.2 _) _ (bg1_1 _)))
 let lU : ∀ {D E} (G : ModuleCatEquiv D E) (H : ModuleCatEquiv E D)
  (u : ∀ N, RightModIso N (H.toFun (G.toFun N)))
  (hu : ∀ {M N} (g : RightModHom M N), g.comp (u N).1 = (u M).1.comp (H.mapHom (G.mapHom g)))
  (hs : ∀ V N, (cLHom (B.id V) (u N).1).comp
   ((bg1_a H V (G.toFun N)).2.comp (H.mapHom (bg1_a G V N).2)) = (u (cLMod V N)).1)
  (M : RightMod (tensorAlg D C)),
  RightModIso M (bg1_g (bg1_c H (bg1_b (bg1_g (bg1_c G (bg1_b M)))))) :=
  fun {_ _} G H u hu hs M =>
   let I := bg1_b M; let w := (u I.b).trans (H.mapIso (eG G M))
   bg1_v w.1.1 w.2.1 w.3 w.4 (by
    have c0 : B.comp (B.tensorHom (u I.b).1.1 (B.id _))
      (bg1_g (bg1_c H (bg1_c G I))).act = B.comp M.act (u I.b).1.1 :=
     bg1_5 M ▸ bg1_X I (bg1_c H (bg1_c G I)) (u I.b).1 (by
      dsimp only [bg1_c]
      rw [H.mapHom_comp, ← comp_assoc (bg1_a H _ _).2, ← comp_assoc, hs, ← hu])
    have : ∀ J, bg1_c G I = J → ∀ q : RightModHom (G.toFun I.b) J.b,
      HEq q.1 (B.id (G.toFun I.b).1) →
      B.comp (B.tensorHom (B.comp (u I.b).1.1 (H.mapHom q).1) (B.id _))
       (bg1_g (bg1_c H J)).act = B.comp M.act (B.comp (u I.b).1.1 (H.mapHom q).1) := by
     rintro _ rfl q hq; have e : B.comp (u I.b).1.1 (H.mapHom q).1 = (u I.b).1.1 :=
      (congrArg (B.comp (u I.b).1.1) (bg1_l ((congrArg H.mapHom
       (ext (eq_of_heq hq) : q = .id _)).trans (H.mapHom_id _)))).trans (B.comp_id _)
     exact (congrArg (fun k => B.comp (B.tensorHom k _) _) e).trans (c0.trans (congrArg _ e.symm))
    exact this _ (bg1_1 _).symm (eG G M).1 .rfl)
 let α M := (F.mapIso (F.unitIso M)).trans (F.counitIso (F.toFun M))
 let uA M := (F.unitIso M).trans (bg1_J F (α M).symm)
 have coh : ∀ M, (F.mapHom (uA M).1).comp (F.counitIso (F.toFun M)).1 = .id _ := fun M => by
  change (F.mapHom ((F.unitIso M).hom.comp (F.invMapHom (α M).inv))).comp _ = _
  rw [F.mapHom_comp, comp_assoc, F.counitIso_natural, ← comp_assoc]; exact (α M).hom_comp_inv
 have un : ∀ {M N} (g : RightModHom M N),
   g.comp (uA N).1 = (uA M).1.comp (F.invMapHom (F.mapHom g)) := fun {M N} g => by
  have hα : (α M).inv.comp (F.mapHom g) = (F.mapHom g).comp (α N).inv :=
   cancel_left (α M) (cancel_right (α N) (by
    simp only [comp_assoc, bg1_r, (α N).inv_comp_hom, comp_id]
    dsimp only [α, RightModIso.trans, ModuleCatEquiv.mapIso]
    rw [comp_assoc, ← F.counitIso_natural, ← comp_assoc, ← F.mapHom_comp, F.unitIso_natural,
     F.mapHom_comp, comp_assoc]))
  dsimp only [uA, RightModIso.trans, bg1_J, RightModIso.symm]
  rw [← comp_assoc, F.unitIso_natural, comp_assoc, comp_assoc, ← F.invMapHom_comp,
   ← F.invMapHom_comp, hα]
 have s1 : ∀ V N, (cLHom (B.id V) (uA N).1).comp
   ((bg1_a F.symm V (F.toFun N)).2.comp (F.symm.mapHom (bg1_a F V N).2)) =
   (uA (cLMod V N)).1 := fun V N =>
  F.mapHom_inj (cancel_right (F.counitIso (F.toFun (cLMod V N))) (by
   have sc : F.mapHom (bg1_a F.symm V (F.toFun N)).2 =
     (bg1_a F V _).1.comp ((cLHom (B.id V) (F.counitIso (F.toFun N)).1).comp
      (F.counitIso (cLMod V (F.toFun N))).2) :=
    cancel_left (F.mapIso (bg1_a F.symm V (F.toFun N))) (by
     dsimp only [ModuleCatEquiv.mapIso]
     rw [← F.mapHom_comp, (bg1_a F.symm V _).hom_comp_inv, F.mapHom_id]
     symm
     exact (congrArg (RightModHom.comp _) (comp_assoc _ _ _).symm).trans
      ((comp_assoc _ _ _).symm.trans ((congrArg (fun k => RightModHom.comp k _)
       (bg1_Y F V (F.toFun N))).trans (F.counitIso _).hom_comp_inv)))
   refine Eq.trans ?_ (coh (cLMod V N)).symm
   refine (congrArg (fun k => RightModHom.comp k (F.counitIso _).1)
    ((F.mapHom_comp _ _).trans (congrArg _ (F.mapHom_comp _ _)))).trans
    (((comp_assoc _ _ _).trans (congrArg _ (comp_assoc _ _ _))).trans
     ((congrArg (RightModHom.comp _) (congrArg (RightModHom.comp _)
      (F.counitIso_natural (bg1_a F V N).2))).trans ?_))
   refine (congrArg (RightModHom.comp _) (congrArg (fun k => RightModHom.comp k _) sc)).trans ?_
   dsimp only [ModuleCatEquiv.symm, mkMCE]; simp only [comp_assoc, bg1_n]
   rw [← comp_assoc (F.mapHom _), bg1_i, comp_assoc, ← comp_assoc (cLHom _ _), bg1_m, coh,
    show cLHom (B.id V) (.id (F.toFun N)) = .id _ from ext (B.tensor_id _ _),
    id_comp, (bg1_a F V N).hom_comp_inv]))
 have s2 : ∀ V P, (cLHom (B.id V) (F.counitIso P).2).comp
   ((bg1_a F V (F.invFun P)).2.comp (F.mapHom (bg1_a F.symm V P).2)) =
   (F.counitIso (cLMod V P)).2 := fun V P => cancel_right (F.counitIso (cLMod V P)) (by
  let r := (bg1_a F V (F.invFun P)).1.comp (cLHom (B.id V) (F.counitIso P).1)
  have e : (F.mapHom (bg1_a F.symm V P).2).comp ((F.mapHom (bg1_a F.symm V P).1).comp r) = r :=
   (comp_assoc _ _ _).symm.trans ((congrArg (fun k : RightModHom _ _ => k.comp r) (by
    rw [← F.mapHom_comp, (bg1_a F.symm V P).inv_comp_hom, F.mapHom_id]; rfl)).trans (id_comp r))
  refine Eq.trans ?_ (F.counitIso (cLMod V P)).inv_comp_hom.symm
  rw [← bg1_Y F V P, comp_assoc, comp_assoc (bg1_a F V _).2]
  exact (congrArg ((cLHom _ _).comp ·) (congrArg ((bg1_a F V _).2.comp ·) e)).trans
   (by dsimp only [r, ModuleCatEquiv.symm, mkMCE]; rw [bg1_n, bg1_F]))
 let sE : ∀ V (M : RightMod (tensorAlg A₁ C)),
  RightModIso (bg1_b (cLMod V M)).b (cLMod V (bg1_b M).b) :=
  fun V M => bg1_B (bg1_N V (bg1_o A₁ C) M.act)
 let sM : ∀ V M, RightModIso (tF (cLMod V M)) (cLMod V (tF M)) := fun V M =>
  let I := bg1_b M; let e := bg1_a F V I.b; let sb := (F.mapIso (sE V M)).trans e
  bg1_v sb.1.1 sb.2.1 sb.3 sb.4 (by
   let l0 := (bg1_y C.1 V I.b).comp (cLHom (B.id V) I.l)
   let lF (b : RightMod A₁) (l : RightModHom (cLMod C.1 b) b) :
    B.Hom (B.tensor (F.toFun b).1 (tensorAlg A₂ C).1) (F.toFun b).1 :=
    B.comp (B.assocInv (F.toFun b).1 A₂.1 C.1) (B.comp (B.tensorHom (F.toFun b).2 (B.id C.1))
     (B.comp (B.braidInv C.1 (F.toFun b).1) ((bg1_a F C.1 b).2.comp (F.mapHom l)).1))
   have hh : (bg1_b (cLMod V M)).l.1 = l0.1 := by
    let c := bg1_O.mk C.1; let v := bg1_O.mk V; let m := bg1_O.mk M.1
    change (β_ c (v ⊗ m)).hom ≫ ((v ⊗ m) ◁ bg1_h (bg1_j A₁ C)) ≫ (α_ v m _).hom ≫
      (v ◁ bg1_h M.act) = ((α_ c v m).inv ≫ ((β_ c v).hom ▷ m) ≫ (α_ v c m).hom) ≫
      (v ◁ ((β_ c m).hom ≫ (m ◁ bg1_h (bg1_j A₁ C)) ≫ bg1_h M.act))
    simp only [braiding_tensor_right_hom, associator_naturality_right_assoc, whiskerLeft_comp,
     assoc, Iso.inv_hom_id_assoc]
   have c2 : B.comp (B.tensorHom e.1.1 (B.id _)) (cLMod V (tF M)).act =
     B.comp (lF (cLMod V I.b) l0) e.1.1 := by
    let c := bg1_O.mk C.1; let v := bg1_O.mk V; let a := bg1_O.mk A₂.1
    let n := bg1_O.mk (F.toFun I.b).1; let q := bg1_O.mk (F.toFun (cLMod V I.b)).1
    let k : q ⟶ v ⊗ n := e.1.1; let l1 : c ⊗ n ⟶ n := (bg1_c F I).l.1
    let l2 : c ⊗ q ⟶ q := ((bg1_a F C.1 (cLMod V I.b)).2.comp (F.mapHom l0)).1
    have cA : (k ▷ c) ≫ (α_ v n c).hom ≫ (v ◁ ((β_ c n).inv ≫ l1)) = ((β_ c q).inv ≫ l2) ≫ k := by
     rw [← Iso.cancel_iso_hom_left (β_ c q), ← braiding_naturality_right_assoc,
      braiding_tensor_right_hom]
     simp only [whiskerLeft_comp, assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
     rw [← whiskerLeft_comp_assoc v (β_ c n).hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
     exact (congrArg (B.comp (B.tensorHom (B.id C.1) k))
      ((B.comp_assoc (B.assocInv C.1 V n.1) _ (B.tensorHom (B.id V) l1)).trans
       (congrArg (B.comp _) (B.comp_assoc _ _ _)))).symm.trans (bg1_l (show
       (cLHom (B.id C.1) e.1).comp ((bg1_y C.1 V _).comp (cLHom (B.id V) (bg1_c F I).l)) =
       ((bg1_a F C.1 (cLMod V I.b)).2.comp (F.mapHom l0)).comp e.1 by
      dsimp only [bg1_c, l0]; rw [← comp_assoc, bg1_6, F.mapHom_comp]
      simp only [comp_assoc, ← bg1_m, bg1_R]; rw [← bg1_i]))
    have ea : (k ▷ a) ≫ (α_ v n a).hom ≫ (v ◁ bg1_h (F.toFun I.b).2) =
     bg1_h (F.toFun (cLMod V I.b)).2 ≫ k := e.1.2
    change (k ▷ (a ⊗ c)) ≫ (α_ v n (a ⊗ c)).hom ≫
      (v ◁ ((α_ n a c).inv ≫ (bg1_h (F.toFun I.b).2 ▷ c) ≫ (β_ c n).inv ≫ l1)) =
     ((α_ q a c).inv ≫ (bg1_h (F.toFun (cLMod V I.b)).2 ▷ c) ≫ (β_ c q).inv ≫ l2) ≫ k
    rw [← Iso.cancel_iso_hom_left (α_ q a c)]
    simp only [whiskerLeft_comp, assoc, Iso.hom_inv_id_assoc, ← cA]
    rw [← comp_whiskerRight_assoc, ← ea]
    simp only [comp_whiskerRight, assoc]
    rw [← associator_naturality_left_assoc, ← pentagon_assoc, ← whiskerLeft_comp_assoc v
     (α_ n a c).hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
     ← associator_naturality_middle_assoc]
   have hb : cLMod V I.b = (bg1_b (cLMod V M)).b :=
    (by rintro _ _ _ _ _ _ rfl; rfl : ∀ {a1 a2} {p1 q1 p2 q2}, a1 = a2 →
     (⟨B.tensor V M.1, a1, p1, q1⟩ : RightMod A₁) = ⟨B.tensor V M.1, a2, p2, q2⟩)
    (bg1_N V _ M.act).symm
   exact (by
    rintro _ rfl l hl q hq
    rw [(ext (eq_of_heq hl) : l = l0), (ext (eq_of_heq hq) : q = .id _), F.mapHom_id]
    exact (congrArg (fun k => B.comp (B.tensorHom k _) _) (B.id_comp e.1.1)).trans
     (c2.trans (congrArg _ (B.id_comp e.1.1).symm)) :
    ∀ b, cLMod V I.b = b → ∀ l : RightModHom (cLMod C.1 b) b, HEq l.1 l0.1 →
     ∀ q : RightModHom b (cLMod V I.b), HEq q.1 (B.id (B.tensor V M.1)) →
     B.comp (B.tensorHom (B.comp (F.mapHom q).1 e.1.1) (B.id _)) (cLMod V (tF M)).act =
      B.comp (lF b l) (B.comp (F.mapHom q).1 e.1.1))
    _ hb (bg1_b (cLMod V M)).l (heq_of_eq hh) (sE V M).1 .rfl)
 mkMCE tF iF (cM F) (cM F.symm)
  (fun M => rmext (F.mapHom_id (bg1_b M).b)) (fun f g => rmext (F.mapHom_comp (bH f) (bH g)))
  (fun f g => rmext (F.mapHom_add (bH f) (bH g))) (fun c f => rmext (F.mapHom_smul c (bH f)))
  (fun P => rmext (F.invMapHom_id (bg1_b P).b)) (fun f g => rmext (F.invMapHom_comp (bH f) (bH g)))
  (fun f g => rmext (F.invMapHom_add (bH f) (bH g))) (fun c f => rmext (F.invMapHom_smul c (bH f)))
  (lU F F.symm uA un s1) (fun {M N} f => by
   have h := congrArg (fun k => (uA (bg1_b M).b).1.comp (F.invMapHom k))
    (ext (bg1_k _) : (F.mapHom (bH f)).comp (eG F N).1 = (eG F M).1.comp (bH (cM F f)))
   rw [F.invMapHom_comp, F.invMapHom_comp, ← comp_assoc, ← un, comp_assoc,
    ← comp_assoc (uA _).1] at h; exact rmext h)
  (fun P => (lU F.symm F F.symm.unitIso F.symm.unitIso_natural s2 P).symm) (fun {P Q} f => by
   have h' := ((F.mapHom_comp _ _).symm.trans (congrArg F.mapHom
    (ext (bg1_k _) : (bH (cM F.symm f)).comp (eG F.symm Q).2 =
     (eG F.symm P).2.comp (F.invMapHom (bH f))))).trans (F.mapHom_comp _ _)
   exact rmext ((comp_assoc _ _ _).symm.trans ((congrArg (fun k => RightModHom.comp k _) h').trans
    ((comp_assoc _ _ _).trans ((congrArg (RightModHom.comp _)
     (F.counitIso_natural (bH f))).trans (comp_assoc _ _ _).symm))))) sM
  (fun {V W M N} f g => by
   have h := congrArg (fun k => (F.mapHom k).comp (bg1_a F W _).1)
    (ext (bg1_k _) : (bH (cLHom f g)).comp (sE W N).1 = (sE V M).1.comp (cLHom f (bH g)))
   rw [F.mapHom_comp, F.mapHom_comp, comp_assoc, comp_assoc (F.mapHom (sE V M).1), bg1_i,
    ← comp_assoc (F.mapHom (sE V M).1)] at h
   exact rmext h)
  (fun V W M => by
   have h := congrArg (fun k => (F.mapHom k).comp ((bg1_a F V _).1.comp
     (cLHom (B.id V) (bg1_a F W _).1))) (ext (bg1_A _ _ _) :
     (bH (cLAsc V W M)).comp ((sE V _).1.comp (cLHom (B.id V) (sE W M).1)) =
     (sE (B.tensor V W) M).1.comp (cLAsc V W _))
   simp only [F.mapHom_comp, comp_assoc, bg1_q] at h
   rw [← comp_assoc (F.mapHom (cLHom _ _)), bg1_i, comp_assoc, bg1_m,
    ← comp_assoc (F.mapHom (sE V _).1), ← comp_assoc (F.mapHom (sE _ M).1)] at h
   exact rmext h)
  (fun M => by
   have h := congrArg F.mapHom
    (ext (B.id_comp _) : (sE B.unit M).1.comp (cLUnit _) = bH (cLUnit M))
   rw [F.mapHom_comp, ← bg1_u, ← comp_assoc] at h; exact rmext h)
private lemma tAlgMEq {A₁ A₂ C₁ C₂ : AlgObj B} (hA : MoritaEquiv A₁ A₂) (hC : MoritaEquiv C₁ C₂) :
 MoritaEquiv (tensorAlg A₁ C₁) (tensorAlg A₂ C₂) := by
 rcases hA with ⟨FA⟩; rcases hC with ⟨FC⟩
 have rE : ∀ {D : BraidedFusionCat} {P Q : AlgObj D},
   MoritaEquiv P Q → MoritaEquiv (bg1_f P) (bg1_f Q) := fun {D _ _} ⟨G⟩ =>
  let u : ∀ {R : AlgObj D}, RightMod (bg1_f R) → RightMod R := fun M => ⟨M.1, M.2, M.3, M.4⟩
  let v : ∀ {R : AlgObj D} {M N : RightMod (bg1_f R)}, RightModHom M N →
   RightModHom (u M) (u N) := fun f => ⟨f.1, f.2⟩
  ⟨mkMCE (fun M => let R := G.toFun (u M); ⟨R.1, R.2, R.3, R.4⟩)
   (fun M => let R := G.invFun (u M); ⟨R.1, R.2, R.3, R.4⟩)
   (fun f => let g := G.mapHom (v f); ⟨g.1, g.2⟩) (fun f => let g := G.invMapHom (v f); ⟨g.1, g.2⟩)
   (fun M => rmext (G.mapHom_id (u M))) (fun f g => rmext (G.mapHom_comp (v f) (v g)))
   (fun f g => rmext (G.mapHom_add (v f) (v g))) (fun c f => rmext (G.mapHom_smul c (v f)))
   (fun M => rmext (G.invMapHom_id (u M))) (fun f g => rmext (G.invMapHom_comp (v f) (v g)))
   (fun f g => rmext (G.invMapHom_add (v f) (v g))) (fun c f => rmext (G.invMapHom_smul c (v f)))
   (fun M => let e := G.unitIso (u M); ⟨⟨e.1.1, e.1.2⟩, ⟨e.2.1, e.2.2⟩, e.3, e.4⟩)
   (fun f => rmext (G.unitIso_natural (v f)))
   (fun M => let e := G.counitIso (u M); ⟨⟨e.1.1, e.1.2⟩, ⟨e.2.1, e.2.2⟩, e.3, e.4⟩)
   (fun f => rmext (G.counitIso_natural (v f)))
   (fun V M => let e := bg1_a G V (u M); ⟨⟨e.1.1, e.1.2⟩, ⟨e.2.1, e.2.2⟩, e.3, e.4⟩)
   (fun f g => rmext (bg1_i G f (v g))) (fun V W M => rmext (bg1_q G V W (u M)))
   (fun M => rmext (bg1_u G (u M)))⟩
 rcases rE ⟨FC⟩ with ⟨G⟩
 have hM : MoritaEquiv (bg1_H (tensorAlg (bg1_f C₁) (bg1_f A₂)))
   (bg1_H (tensorAlg (bg1_f C₂) (bg1_f A₂))) := by
  cases B; exact rE ⟨bg1_0 G (bg1_f A₂)⟩
 exact meqTrans ⟨bg1_0 FA C₁⟩ (meqTrans (meqIso (bg1_Z A₂ C₁).symm)
  (meqTrans hM (meqIso (bg1_Z A₂ C₂))))
private lemma bg1_T {A C D : AlgObj B}
 (hL : MoritaEquiv (tensorAlg A C) (unitAlg B)) (hR : MoritaEquiv (tensorAlg C D) (unitAlg B)) :
 MoritaEquiv A D := meqTrans (meqIso (tAlgUR A).symm) (meqTrans (tAlgMEq (meqRefl _) (meqSymm hR))
  (meqTrans (meqIso (tAlgAsc A C D).symm) (meqTrans (tAlgMEq hL (meqRefl _)) (meqIso (tAlgUL D)))))
private lemma azOpRev {A : AlgObj B} (hA : A.IsAzumaya) :
 MoritaEquiv (opAlg A) (revOpAlg A) ∧ MoritaEquiv (tensorAlg (opAlg A) A) (unitAlg B) ∧
 MoritaEquiv (tensorAlg A (revOpAlg A)) (unitAlg B) := by
 rcases hA with ⟨P, R, T1, T2, U, hP, hR, hT1, hT2, hU, hM1, hM2⟩
 rcases bg1_M hP, bg1_Q hR, (isTA_iff P A T1).1 hT1, (isTA_iff A R T2).1 hT2,
  (isUA_iff U).1 hU with ⟨⟨eP⟩, ⟨eR⟩, ⟨e1⟩, ⟨e2⟩, ⟨eU⟩⟩
 have hL := meqTrans (meqIso (tAlgCgr eP.symm (.refl A)))
  (meqTrans (meqIso e1.symm) (meqTrans hM1 (meqIso eU)))
 have hR := meqTrans (meqIso (tAlgCgr (.refl A) eR.symm))
  (meqTrans (meqIso e2.symm) (meqTrans hM2 (meqIso eU)))
 exact ⟨bg1_T hL hR, hL, hR⟩
private lemma azSqIff {A : AlgObj B} (hA : A.IsAzumaya) :
 (∃ T U : AlgObj B, IsTensorAlg A A T ∧ IsUnitAlg U ∧ MoritaEquiv T U) ↔
  MoritaEquiv A (opAlg A) := by
 have hL := (azOpRev hA).2.1
 refine ⟨fun ⟨T, U, hT, hU, hM⟩ => ?_, fun h =>
  ⟨_, _, isTA_tA A A, isUA_uA B, meqTrans (tAlgMEq h (meqRefl A)) hL⟩⟩
 rcases (isTA_iff A A T).1 hT, (isUA_iff U).1 hU with ⟨⟨eT⟩, ⟨eU⟩⟩
 exact meqSymm (bg1_T hL (meqTrans (meqIso eT.symm) (meqTrans hM (meqIso eU))))
private lemma yonedaRec {A C : AlgObj B} (F : ModuleCatEquiv A C) :
 ∃ (M : RightMod A) (lact : RightModHom (cLMod C.carrier M) M),
  (∀ V : B.Obj, Function.Bijective (fun f : B.Hom V C.carrier =>
   (cLHom f (RightModHom.id M)).comp lact)) ∧
  (cLHom C.one (RightModHom.id M)).comp lact = cLUnit M ∧
  (cLHom C.mul (RightModHom.id M)).comp lact =
   (cLAsc C.carrier C.carrier M).comp ((cLHom (B.id C.carrier) lact).comp lact) := by
 let R : RightMod C := ⟨C.1, C.2, C.4, C.6⟩
 let M := F.invFun R; let ε := F.counitIso R; let c := bg1_O.mk C.1
 let μ : c ⊗ c ⟶ c := C.2; let η : 𝟙_ (bg1_O B) ⟶ c := C.3
 let p : ∀ {V}, B.Hom V C.1 → RightModHom (cLMod V R) R := fun {V} f =>
  ⟨B.comp (B.tensorHom f (B.id C.1)) C.2, by
   have hm : (μ ▷ c) ≫ μ = (α_ c c c).hom ≫ (c ◁ μ) ≫ μ := C.4
   change (((bg1_h f ▷ c) ≫ μ) ▷ c) ≫ μ = ((α_ ⟨V⟩ c c).hom ≫ (⟨V⟩ ◁ μ)) ≫ (bg1_h f ▷ c) ≫ μ
   rw [comp_whiskerRight, assoc, hm, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, assoc]⟩
 let q : ∀ {V}, B.Hom V C.1 → RightModHom (cLMod V M) M := fun f =>
  bg1_p F ((bg1_a F _ M).hom.comp ((cLHom (B.id _) ε.hom).comp ((p f).comp ε.inv)))
 have r : ∀ {V} (f : B.Hom V C.1), (F.mapHom (q f)).comp ε.1 =
   (bg1_a F V M).1.comp ((cLHom (B.id V) ε.1).comp (p f)) := fun f => by
  simp only [q, bg1_E, comp_assoc, ε.inv_comp_hom, comp_id]
 have s : ∀ {V} (f : B.Hom V C.1), (cLHom f (.id M)).comp (q (B.id _)) = q f := fun f =>
  F.mapHom_inj (cancel_right ε (by
   rw [F.mapHom_comp, comp_assoc, r, r, ← comp_assoc, bg1_i, F.mapHom_id, comp_assoc]
   congr 1; apply ext
   change (bg1_h f ⊗ₘ 𝟙 ⟨(F.toFun M).1⟩) ≫ (c ◁ bg1_h ε.1.1) ≫ (𝟙 c ▷ c) ≫ μ =
    (⟨_⟩ ◁ bg1_h ε.1.1) ≫ (bg1_h f ▷ c) ≫ μ
   rw [id_whiskerRight, Category.id_comp, tensorHom_id, whisker_exchange_assoc]))
 let ev : ∀ {V}, B.Hom (B.tensor V C.1) C.1 → B.Hom V C.1 := fun {V} φ =>
  B.comp (B.rightUnitorInv V) (B.comp (B.tensorHom (B.id V) C.3) φ)
 refine ⟨M, q (B.id _), fun V => ?_, ?_, ?_⟩
 · suffices Function.Bijective (@q V) by simpa only [funext s] using this
   have ff : ∀ g : B.Hom V C.1, ev (p g).1 = g := fun g => by
    change (ρ_ ⟨V⟩).inv ≫ (⟨V⟩ ◁ η) ≫ (bg1_h g ▷ c) ≫ μ = bg1_h g
    rw [whisker_exchange_assoc, show (c ◁ η) ≫ μ = (ρ_ c).hom from C.6,
     rightUnitor_naturality, Iso.inv_hom_id_assoc]
   refine ⟨fun f g h => by
    rw [← ff f, ← ff g, bg1_l (cancel_left (cLIso V ε) (cancel_left (bg1_a F V M)
     ((r f).symm.trans ((congrArg (fun k => (F.mapHom k).comp ε.1) h).trans (r g)))))],
    fun θ => ?_⟩
   let φ := (cLHom (B.id V) ε.2).comp ((bg1_a F V M).2.comp ((F.mapHom θ).comp ε.1))
   refine ⟨ev φ.1, F.mapHom_inj (cancel_right ε ?_)⟩
   have hφ : p (ev φ.1) = φ := ext (by
    let v := bg1_O.mk V
    have hc : (bg1_h φ.1 ▷ c) ≫ μ = (α_ v c c).hom ≫ (v ◁ μ) ≫ bg1_h φ.1 :=
     φ.comm.trans (B.comp_assoc _ _ _)
    change (((ρ_ v).inv ≫ (v ◁ η) ≫ bg1_h φ.1) ▷ c) ≫ μ = bg1_h φ.1
    simp only [comp_whiskerRight, assoc]; refine (congrArg _ (congrArg _ hc)).trans ?_
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
     show (η ▷ c) ≫ μ = (λ_ c).hom from C.5]; monoidal)
   simp only [r, hφ, φ, bg1_R, bg1_r]
 · refine (s _).trans (F.mapHom_inj (cancel_right ε ?_))
   rw [r, ← bg1_u, comp_assoc]; congr 1; apply ext
   change B.comp (B.tensorHom _ _) (B.comp _ _) = B.comp (B.leftUnitor _) _
   rw [C.5, ← B.leftUnitor_natural]
 · refine (s _).trans (F.mapHom_inj (cancel_right ε ?_))
   simp only [r, F.mapHom_comp, comp_assoc]
   rw [← comp_assoc (F.mapHom (cLHom _ _)), bg1_i, comp_assoc, ← comp_assoc (cLHom _ _), bg1_m,
    r, ← bg1_m]
   have z := congrArg (fun k => (k.comp (cLHom (B.id C.1)
    ((cLHom (B.id C.1) ε.1).comp (p (B.id C.1))))).comp (p (B.id C.1))) (bg1_q F C.1 C.1 M)
   simp only [comp_assoc] at z ⊢; refine Eq.trans ?_ z.symm; congr 1; apply ext
   change ((c ⊗ c) ◁ bg1_h ε.1.1) ≫ (μ ▷ c) ≫ μ =
    (α_ c c _).hom ≫ (c ◁ ((c ◁ bg1_h ε.1.1) ≫ (𝟙 c ▷ c) ≫ μ)) ≫ (𝟙 c ▷ c) ≫ μ
   simp only [id_whiskerRight, whiskerLeft_comp, ← associator_naturality_right_assoc, assoc]
   congr 1; rw [whiskerLeft_id, Category.id_comp, Category.id_comp]; exact C.4
end
section
open LinearMap TensorProduct Finset Module
private lemma lm_sum_comp {ι : Type} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
 [Module ℂ V] [AddCommGroup W] [Module ℂ W] (s : Finset ι) (f : ι → V →ₗ[ℂ] W) (g : U →ₗ[ℂ] V) : (∑
 i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g :=
 LinearMap.ext fun _ => by simp only [comp_apply, LinearMap.sum_apply]
private lemma lm_comp_sum {ι : Type} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
 [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (s : Finset ι) (g : ι → U →ₗ[ℂ] V) : f
 ∘ₗ ∑ i ∈ s, g i = ∑ i ∈ s, f ∘ₗ g i :=
 LinearMap.ext fun _ => by simp only [comp_apply, LinearMap.sum_apply, map_sum]
private lemma bg2_k {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
 [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W} {g : U →ₗ[ℂ] V} {h : U →ₗ[ℂ] W} (e : f ∘ₗ g = h) (v :
 U) : f (g v) = h v := congr($e v)
private noncomputable def ProjRep.ρInv {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) (g :
 G) : R.V →ₗ[ℂ] R.V := (β g g⁻¹)⁻¹ • R.ρ g⁻¹
private lemma bg2_y {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (g : G) : β
 g⁻¹ g = β g g⁻¹ := by
 have h := hβ.2.2 g g⁻¹ g
 rw [mul_inv_cancel, inv_mul_cancel, (hβ.2.1 g).1, (hβ.2.1 g).2, mul_one, mul_one] at h
 exact h.symm
private lemma ProjRep.ρ_comp_ρInv {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R
 : ProjRep G β) (g : G) : R.ρ g ∘ₗ R.ρInv g = .id := by
 rw [ρInv, comp_smul, R.map_mul, mul_inv_cancel, R.map_one, smul_smul, inv_mul_cancel₀ (hβ.1 g g⁻¹),
  one_smul]
private lemma ProjRep.ρInv_comp_ρ {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R
 : ProjRep G β) (g : G) : R.ρInv g ∘ₗ R.ρ g = .id := by
 rw [ρInv, smul_comp, R.map_mul, inv_mul_cancel, R.map_one, smul_smul, ← bg2_y hβ g,
  inv_mul_cancel₀ (hβ.1 g⁻¹ g), one_smul]
private lemma ProjRep.ρ_ρInv_apply {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R
 : ProjRep G β) (g : G) (v : R.V) : R.ρ g (R.ρInv g v) = v :=
 congr($(R.ρ_comp_ρInv hβ g) v)
private lemma ProjRep.ρInv_ρ_apply {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R
 : ProjRep G β) (g : G) (v : R.V) : R.ρInv g (R.ρ g v) = v :=
 congr($(R.ρInv_comp_ρ hβ g) v)
private lemma ProjRep.ρInv_mul {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R :
 ProjRep G β) (g h : G) : R.ρInv h ∘ₗ R.ρInv g = (β g h)⁻¹ • R.ρInv (g * h) := by
 have l : (β g h)⁻¹ • (R.ρInv (g * h) ∘ₗ (R.ρ g ∘ₗ R.ρ h)) = .id := by
  rw [R.map_mul, comp_smul, smul_smul, inv_mul_cancel₀ (hβ.1 g h), one_smul, R.ρInv_comp_ρ hβ]
 ext v; have q := congr($l (R.ρInv h (R.ρInv g v)))
 simp only [LinearMap.smul_apply, comp_apply, R.ρ_ρInv_apply hβ, id_apply] at q; exact q.symm
private lemma ntcOne (G : Type) [Group G] : IsNormTwoCocycle (fun _ _ : G => (1 : ℂ)) :=
 ⟨fun _ _ => one_ne_zero, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
private def rankOne {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] (α :
 Dual ℂ U) (w : W) : U →ₗ[ℂ] W := smulRight α w
private lemma bg2_n {U W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
 [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (hU : 0 < finrank ℂ U) (φ : (U →ₗ[ℂ] U) ≃ₗ[ℂ]
 (W →ₗ[ℂ] W)) (hm : ∀ f g, φ (f ∘ₗ g) = φ f ∘ₗ φ g) : ∃ T : U ≃ₗ[ℂ] W, ∀ f, φ f = (T.toLinearMap ∘ₗ
 f) ∘ₗ T.symm.toLinearMap := by
 let b := finBasis ℂ U; let i : Fin _ := ⟨0, hU⟩; let α := b.coord i
 have he : φ (smulRight α (b i)) ≠ 0 := fun h => b.ne_zero i (by
  simpa [α] using congr($(φ.map_eq_zero_iff.1 h) (b i)))
 obtain ⟨w, hw⟩ := not_forall.1 fun h => he (LinearMap.ext h)
 let F : U →ₗ[ℂ] W :=
  { toFun u := φ (smulRight α u) w
    map_add' u v := by
     rw [show smulRight α (u + v) = smulRight α u + smulRight α v from
      LinearMap.ext fun _ => smul_add .., map_add, LinearMap.add_apply]
    map_smul' c u := by
     rw [show smulRight α (c • u) = c • smulRight α u from LinearMap.ext fun _ => by
      simp only [smulRight_apply, LinearMap.smul_apply]; rw [smul_smul, mul_comm, ← smul_smul],
      map_smul, LinearMap.smul_apply, RingHom.id_apply] }
 have hI (f : U →ₗ[ℂ] U) (u : U) : φ f (F u) = F (f u) := by
  change (φ f ∘ₗ φ (smulRight α u)) w = φ (smulRight α (f u)) w
  rw [← hm, show f ∘ₗ smulRight α u = smulRight α (f u) from LinearMap.ext fun _ => map_smul f _ _]
 have hi : Function.Injective F := ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun u hu => by
  by_contra hn
  obtain ⟨j, hj⟩ : ∃ j, b.coord j u ≠ 0 := not_forall.1 fun h =>
   hn (b.ext_elem fun j => by simpa using h j)
  have q := hI (smulRight ((b.coord j u)⁻¹ • b.coord j) (b i)) u
  rw [mem_ker.1 hu, map_zero, smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
   inv_mul_cancel₀ hj, one_smul] at q
  exact hw q.symm)
 have hd : finrank ℂ U = finrank ℂ W := by
  have q := φ.finrank_eq; rw [finrank_linearMap, finrank_linearMap] at q; nlinarith
 let T := LinearEquiv.ofBijective F ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩
 refine ⟨T, fun f => LinearMap.ext fun x => ?_⟩
 have q : φ f (T (T.symm x)) = T (f (T.symm x)) := hI f (T.symm x)
 rwa [T.apply_symm_apply] at q
private lemma prEndAa {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsSignCocycle β) (R : ProjRep G β)
 (hR : R.IsNonzero) : (∃ ψ : (R.V →ₗ[ℂ] R.V) ≃ₗ[ℂ] (R.V →ₗ[ℂ] R.V), ψ LinearMap.id = LinearMap.id ∧
 (∀ f₁ f₂ : R.V →ₗ[ℂ] R.V, ψ (f₁ ∘ₗ f₂) = ψ f₂ ∘ₗ ψ f₁) ∧ ∀ (g : G) (f : R.V →ₗ[ℂ] R.V), ψ (R.ρ g ∘ₗ
 (f ∘ₗ R.ρInv g)) = R.ρ g ∘ₗ (ψ f ∘ₗ R.ρInv g)) ↔ R.IsTwistedSelfDual := by
 let dt : (R.V →ₗ[ℂ] R.V) →ₗ[ℂ] (Dual ℂ R.V →ₗ[ℂ] Dual ℂ R.V) := Dual.transpose
 have hti : Function.Injective dt := fun f g h => LinearMap.ext fun v =>
  (evalEquiv ℂ R.V).injective (LinearMap.ext fun α => show α (f v) = α (g v) from congr($h α v))
 let tr : (R.V →ₗ[ℂ] R.V) ≃ₗ[ℂ] (Dual ℂ R.V →ₗ[ℂ] Dual ℂ R.V) :=
  .ofBijective dt ⟨hti, (injective_iff_surjective_of_finrank_eq_finrank
   (by rw [finrank_linearMap, finrank_linearMap, Subspace.dual_finrank_eq])).1 hti⟩
 constructor
 · rintro ⟨ψ, _, hm, heq⟩
   obtain ⟨T, hT⟩ := bg2_n hR (ψ.trans tr) fun f g => by
    simp only [LinearEquiv.trans_apply, hm]; rfl
   have ha (f : R.V →ₗ[ℂ] R.V) (v w : R.V) : T v (ψ f w) = T (f v) w := by
    have q : T v (ψ f w) = _ := congr($(hT f) (T v) w)
    simpa only [comp_apply, LinearEquiv.coe_coe, T.symm_apply_apply] using q
   let b := finBasis ℂ R.V; let u₀ := b ⟨0, hR⟩
   obtain ⟨w₀, hw₀⟩ : ∃ w, T u₀ w ≠ 0 := not_forall.1 fun h =>
    b.ne_zero ⟨0, hR⟩ (T.map_eq_zero_iff.1 (LinearMap.ext h))
   have hsc (g : G) : ∃ c : ℂ, c ≠ 0 ∧ ∀ v w, T (R.ρ g v) (R.ρ g w) = c * T v w := by
    let S : R.V →ₗ[ℂ] R.V :=
     T.symm.toLinearMap ∘ₗ Dual.transpose (R.ρInv g) ∘ₗ T.toLinearMap ∘ₗ R.ρInv g
    have hSa (u z : R.V) : T (S u) z = T (R.ρInv g u) (R.ρInv g z) := by
     simp [S, Dual.transpose_apply]
    have hSc (f : R.V →ₗ[ℂ] R.V) : S ∘ₗ f = f ∘ₗ S := LinearMap.ext fun v =>
     T.injective (LinearMap.ext fun w => by
      let fg := R.ρInv g ∘ₗ f ∘ₗ R.ρ g
      have e := heq g fg
      rw [show R.ρ g ∘ₗ (fg ∘ₗ R.ρInv g) = f from LinearMap.ext fun _ => by simp [fg,
       R.ρ_ρInv_apply hβ.1]] at e
      have eg := congrArg (R.ρInv g) congr($e w)
      simp only [comp_apply, R.ρInv_ρ_apply hβ.1] at eg
      change T (S (f v)) w = T (f (S v)) w
      rw [← ha f, hSa, hSa, eg, ha]; simp [fg, R.ρ_ρInv_apply hβ.1])
    let c₀ := b.coord ⟨0, hR⟩ (S u₀)
    have hc₀ : S = c₀ • .id := LinearMap.ext fun v => by
     simpa [c₀, u₀] using congr($(hSc (smulRight (b.coord ⟨0, hR⟩) v)) u₀)
    have hrel (v w : R.V) : T v w = c₀ * T (R.ρ g v) (R.ρ g w) := by
     have q := hSa (R.ρ g v) (R.ρ g w)
     simp only [hc₀, LinearMap.smul_apply, id_apply, map_smul, smul_eq_mul,
      R.ρInv_ρ_apply hβ.1] at q
     exact q.symm
    have hne : c₀ ≠ 0 := fun z => hw₀ (by rw [hrel u₀ w₀, z, zero_mul])
    exact ⟨c₀⁻¹, inv_ne_zero hne, fun v w => by rw [hrel v w, inv_mul_cancel_left₀ hne]⟩
   choose c hc he using hsc
   refine ⟨⟨⟨fun g => Units.mk0 (c g) (hc g), Units.ext (mul_right_cancel₀ hw₀ ?_)⟩,
    fun g h => Units.ext (mul_right_cancel₀ hw₀ ?_)⟩, T, he⟩
   · simpa [R.map_one] using (he 1 u₀ w₀).symm
   · change c (g * h) * T u₀ w₀ = c g * c h * T u₀ w₀
     have q : T (R.ρ g (R.ρ h u₀)) (R.ρ g (R.ρ h w₀)) = c (g * h) * T u₀ w₀ := by
      rw [bg2_k (R.map_mul g h), bg2_k (R.map_mul g h)]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_assoc, hβ.2 g h, one_mul, he]
     rw [← q, he, he, mul_assoc]
 · rintro ⟨χ, T, hT⟩
   let ψ := tr.trans (T.arrowCongr T).symm
   have ha (f : R.V →ₗ[ℂ] R.V) (v w : R.V) : T (ψ f v) w = T v (f w) :=
    congr($(T.apply_symm_apply (dt f (T v))) w)
   refine ⟨ψ, ?_, fun f g => ?_, fun g f => ?_⟩
   · exact LinearMap.ext fun v => T.injective (LinearMap.ext fun w => ha .id v w)
   · exact LinearMap.ext fun v => T.injective (LinearMap.ext fun w => by simp [ha])
   · refine LinearMap.ext fun v => T.injective (LinearMap.ext fun w => ?_)
     have l (x y) : T x (R.ρ g y) = χ g * T (R.ρInv g x) y := by
      simpa [R.ρ_ρInv_apply hβ.1] using hT g (R.ρInv g x) y
     have r (x y) : T (R.ρ g x) y = χ g * T x (R.ρInv g y) := by
      simpa [R.ρ_ρInv_apply hβ.1] using hT g x (R.ρInv g y)
     simp only [comp_apply, ha, l, r]
private lemma prTsdIff {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R : ProjRep G
 β) (hR : R.IsIrreducible) : R.IsTwistedSelfDual ↔ R.HasSignedTwistedForm := by
 constructor
 · rintro ⟨χ, T, hT⟩
   let P := T.toLinearMap + T.toLinearMap.flip
   let M := T.toLinearMap - T.toLinearMap.flip
   obtain ⟨ε, Φ, hε, hne, hs, he⟩ : ∃ (ε : ℂ) (Φ : R.V →ₗ[ℂ] R.V →ₗ[ℂ] ℂ),
     (ε = 1 ∨ ε = -1) ∧ Φ ≠ 0 ∧ (∀ v w, Φ w v = ε * Φ v w) ∧
     ∀ g v w, Φ (R.ρ g v) (R.ρ g w) = χ g * Φ v w := by
    by_cases hp : P ≠ 0
    · exact ⟨1, P, .inl rfl, hp, fun _ _ => by simp [P, add_comm],
       fun _ _ _ => by simp [P, hT, mul_add]⟩
    · refine ⟨-1, M, .inr rfl, fun hm => ?_, fun _ _ => by simp [M],
       fun _ _ _ => by simp [M, hT, mul_sub]⟩
      have hp0 : P = 0 := not_not.1 hp
      let b := finBasis ℂ R.V; let u := b ⟨0, hR.1⟩
      exact b.ne_zero ⟨0, hR.1⟩ (T.map_eq_zero_iff.1 (LinearMap.ext fun w =>
       (mul_eq_zero.1 (show (2 : ℂ) * T u w = 0 by
        have e1 := congr($hp0 u w); have e2 := congr($hm u w)
        simp only [P, M, LinearMap.add_apply, LinearMap.sub_apply, flip_apply, LinearEquiv.coe_coe,
         LinearMap.zero_apply] at e1 e2
        linear_combination e1 + e2)).resolve_left two_ne_zero))
   have hb := (hR.2 (ker Φ) fun g v hv => LinearMap.ext fun w => by
    simpa [R.ρ_ρInv_apply hβ, mem_ker.1 hv] using he g v (R.ρInv g w)).resolve_right
    fun ht => hne (LinearMap.ext fun v => mem_ker.1 (ht ▸ Submodule.mem_top))
   exact ⟨χ, ε, Φ, hε, fun v hv => (Submodule.mem_bot ℂ).1 (hb ▸ LinearMap.ext hv), hs, he⟩
 · rintro ⟨χ, _, Φ, _, hnd, _, he⟩
   have hi : Function.Injective Φ := ker_eq_bot.1 ((Submodule.eq_bot_iff _).2
    fun v hv => hnd v fun w => congr($hv w))
   exact ⟨χ, .ofBijective Φ ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi⟩, he⟩
private lemma bg2_q {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (hV : 0 <
 finrank ℂ V) (f : V →ₗ[ℂ] V) : ∃ c : ℂ, ∃ v : V, v ≠ 0 ∧ f v = c • v := by
 let _ := nontrivial_of_finrank_pos hV
 have hi := Algebra.IsIntegral.isIntegral (R := ℂ) f
 obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly ℂ f) fun h =>
  (minpoly.natDegree_pos hi).ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h.le)
 obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hc
 have hqn : q ≠ 0 := fun h => minpoly.ne_zero hi (by rw [hq, h, mul_zero])
 have hqe : Polynomial.aeval f q ≠ 0 := fun h => not_lt_of_ge
  (minpoly.degree_le_of_ne_zero ℂ f hqn h) (Polynomial.degree_lt_degree (by
   rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqn,
    Polynomial.natDegree_X_sub_C]; omega))
 obtain ⟨w, hw⟩ := not_forall.1 fun h => hqe (LinearMap.ext h)
 refine ⟨c, Polynomial.aeval f q w, hw, sub_eq_zero.1 ?_⟩
 have h0 := congr($(minpoly.aeval ℂ f) w)
 rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
  Algebra.algebraMap_eq_smul_one] at h0
 exact h0
private lemma prSchur {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) (hR : R.IsIrreducible)
 (f : R.V →ₗ[ℂ] R.V) (hf : ∀ g : G, f ∘ₗ R.ρ g = R.ρ g ∘ₗ f) : ∃ c : ℂ, f = c • LinearMap.id := by
 obtain ⟨c, v, hv, hfv⟩ := bg2_q hR.1 f
 let K := ker (f - c • .id)
 have ht := (hR.2 K fun g w hw => by
  simp only [K, mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, id_apply, sub_eq_zero] at hw ⊢
  rw [bg2_k (hf g), comp_apply, hw, map_smul]).resolve_left fun hb =>
  hv ((Submodule.mem_bot ℂ).1 (hb ▸ show v ∈ K by simp [K, hfv]))
 exact ⟨c, LinearMap.ext fun w => sub_eq_zero.1 (mem_ker.1 (ht ▸ Submodule.mem_top : w ∈ K))⟩
private structure GradedProjRep (G : Type) [Group G] [Fintype G] (β : G → G → ℂ) where
 toProj : ProjRep G β
 proj : G → (toProj.V →ₗ[ℂ] toProj.V)
 proj_idem : ∀ g : G, (proj g).comp (proj g) = proj g
 proj_orth : ∀ g h : G, g ≠ h → (proj g).comp (proj h) = 0
 proj_sum : ∑ g : G, proj g = LinearMap.id
 proj_conj : ∀ (k g : G) (v : toProj.V), toProj.ρ k (proj g v) = proj (k * g * k⁻¹) (toProj.ρ k v)
private def GradedProjRep.IsIrreducible {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (S :
 GradedProjRep G β) : Prop :=
 S.toProj.IsNonzero ∧ ∀ W : Submodule ℂ S.toProj.V,
  (∀ g v, v ∈ W → S.toProj.ρ g v ∈ W) → (∀ h v, v ∈ W → S.proj h v ∈ W) → W = ⊥ ∨ W = ⊤
private lemma GradedProjRep.proj_ρInv {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (S :
 GradedProjRep G β) (k g : G) (v : S.toProj.V) : S.toProj.ρInv k (S.proj g v) = S.proj (k⁻¹ * g * k)
 (S.toProj.ρInv k v) := by
 simp only [ProjRep.ρInv, LinearMap.smul_apply, map_smul, S.proj_conj, inv_inv]
private lemma bg2_o {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (S : GradedProjRep G β) (v :
 S.toProj.V) : ∑ g : G, S.proj g v = v := by
 simpa only [LinearMap.sum_apply, id_apply] using congr($S.proj_sum v)
private lemma ydPApp {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} [DecidableEq G] (S :
 GradedProjRep G β) (a b : G) (v : S.toProj.V) : S.proj a (S.proj b v) = if a = b then S.proj a v
 else 0 := by
 by_cases h : a = b
 · subst h; rw [if_pos rfl]; exact congr($(S.proj_idem a) v)
 · rw [if_neg h]; exact congr($(S.proj_orth a b h) v)
private def bg2_I {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (X Y : GradedProjRep G β) (f :
 X.toProj.V →ₗ[ℂ] Y.toProj.V) : Prop :=
 (∀ g, f ∘ₗ X.toProj.ρ g = Y.toProj.ρ g ∘ₗ f) ∧ (∀ a, f ∘ₗ X.proj a = Y.proj a ∘ₗ f)
private lemma bg2_C {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} {X Y Z : GradedProjRep G β} {f
 : X.toProj.V →ₗ[ℂ] Y.toProj.V} {g : Y.toProj.V →ₗ[ℂ] Z.toProj.V} (hf : bg2_I X Y f) (hg : bg2_I Y Z
 g) : bg2_I X Z (g ∘ₗ f) :=
 ⟨fun k => by rw [comp_assoc, hf.1, ← comp_assoc, hg.1, comp_assoc],
  fun a => by rw [comp_assoc, hf.2, ← comp_assoc, hg.2, comp_assoc]⟩
private lemma bg2_S {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} {X Y : GradedProjRep G β} {f :
 X.toProj.V →ₗ[ℂ] Y.toProj.V} {g : Y.toProj.V →ₗ[ℂ] X.toProj.V} (hf : bg2_I X Y f) (h1 : f ∘ₗ g =
 .id) (h2 : g ∘ₗ f = .id) : bg2_I Y X g :=
 have s {a b} (e : f ∘ₗ a = b ∘ₗ f) : g ∘ₗ b = a ∘ₗ g := LinearMap.ext fun v => by
  simpa only [comp_apply, bg2_k h1, bg2_k h2, id_apply] using (congrArg g (bg2_k e (g v))).symm
 ⟨fun k => s (hf.1 k), fun a => s (hf.2 a)⟩
private lemma bg2_E {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} {X Y : GradedProjRep G β} (e :
 X.toProj.V ≃ₗ[ℂ] Y.toProj.V) (h : bg2_I X Y e.toLinearMap) : bg2_I Y X e.symm.toLinearMap :=
 bg2_S h (LinearMap.ext e.apply_symm_apply) (LinearMap.ext e.symm_apply_apply)
private lemma bg2_m {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (S
 : GradedProjRep G β) (W : Submodule ℂ S.toProj.V) (hW : ∀ g v, v ∈ W → S.toProj.ρ g v ∈ W) (hWg : ∀
 h v, v ∈ W → S.proj h v ∈ W) : ∃ p : S.toProj.V →ₗ[ℂ] S.toProj.V, (∀ w ∈ W, p w = w) ∧ (∀ v, p v ∈
 W) ∧ bg2_I S S p := by
 let _ := Classical.decEq G
 obtain ⟨p₀, hp₀⟩ := W.exists_isCompl
 let q₀ := W.subtype ∘ₗ W.projectionOnto p₀ hp₀
 let q : S.toProj.V →ₗ[ℂ] S.toProj.V := ∑ h, S.proj h ∘ₗ q₀ ∘ₗ S.proj h
 have hqi (w) (hw : w ∈ W) : q w = w := by
  have ht (h : G) : S.proj h (q₀ (S.proj h w)) = S.proj h w := by
   rw [show q₀ (S.proj h w) = S.proj h w from
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hp₀ ⟨_, hWg h w hw⟩), ydPApp,
    if_pos rfl]
  simp only [q, LinearMap.sum_apply, comp_apply, ht, bg2_o]
 have hqg (h : G) : q ∘ₗ S.proj h = S.proj h ∘ₗ q := by
  simp only [q, lm_sum_comp, lm_comp_sum]; refine sum_congr rfl fun a _ => LinearMap.ext fun v => ?_
  by_cases e : a = h <;> simp [e, Ne.symm, ydPApp]
 let p : S.toProj.V →ₗ[ℂ] S.toProj.V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, S.toProj.ρ g ∘ₗ q ∘ₗ S.toProj.ρInv g
 refine ⟨p, fun w hw => ?_, fun v => ?_, fun k => ?_, fun h => ?_⟩
 · have ht (g : G) : S.toProj.ρ g (q (S.toProj.ρInv g w)) = w := by
    rw [hqi (S.toProj.ρInv g w) (W.smul_mem _ (hW g⁻¹ w hw)), S.toProj.ρ_ρInv_apply hβ]
   have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
   simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, comp_apply, ht, sum_const, card_univ]
   rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
 · simp only [p, q, LinearMap.smul_apply, LinearMap.sum_apply, comp_apply]
   exact W.smul_mem _ (W.sum_mem fun g _ => hW g _
    (W.sum_mem fun h _ => hWg h _ (W.projectionOnto p₀ hp₀ _).2))
 · simp only [p, smul_comp, comp_smul, lm_sum_comp, lm_comp_sum]; congr 1
   refine (Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun g => LinearMap.ext fun v => ?_).symm
   have r : S.toProj.ρInv (k * g) (S.toProj.ρ k v) = β k g • S.toProj.ρInv g v := by
    simpa [smul_smul, mul_inv_cancel₀ (hβ.1 k g), S.toProj.ρInv_ρ_apply hβ] using
     congrArg (β k g • ·) (bg2_k (S.toProj.ρInv_mul hβ k g) (S.toProj.ρ k v)).symm
   simp only [Equiv.coe_mulLeft, comp_apply, r, map_smul, bg2_k (S.toProj.map_mul k g),
    LinearMap.smul_apply]
 · refine LinearMap.ext fun v => ?_
   simp only [p, comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]; congr 1
   refine sum_congr rfl fun g _ => ?_
   rw [S.proj_ρInv, bg2_k (hqg _), comp_apply, S.proj_conj]; group
private lemma gprSchur {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (S
 : GradedProjRep G β) (hS : S.toProj.IsNonzero) : S.IsIrreducible ↔ (∀ f : S.toProj.V →ₗ[ℂ]
 S.toProj.V, (∀ g, f ∘ₗ S.toProj.ρ g = S.toProj.ρ g ∘ₗ f) → (∀ h, f ∘ₗ S.proj h = S.proj h ∘ₗ f) → ∃
 c : ℂ, f = c • LinearMap.id) := by
 constructor
 · intro hi f hG hg
   obtain ⟨c, v, hv, hfv⟩ := bg2_q hS f
   let K := ker (f - c • .id)
   have cl {m : S.toProj.V →ₗ[ℂ] S.toProj.V} (hm : f ∘ₗ m = m ∘ₗ f) (w) (hw : w ∈ K) :
     m w ∈ K := by
    simp only [K, mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, id_apply, sub_eq_zero] at hw ⊢
    rw [bg2_k hm, comp_apply, hw, map_smul]
   have ht := (hi.2 K (fun g => cl (hG g)) fun h => cl (hg h)).resolve_left fun hb =>
    hv ((Submodule.mem_bot ℂ).1 (hb ▸ show v ∈ K by simp [K, hfv]))
   exact ⟨c, LinearMap.ext fun w => sub_eq_zero.1 (mem_ker.1 (ht ▸ Submodule.mem_top : w ∈ K))⟩
 · refine fun hs => ⟨hS, fun W hW hWg => ?_⟩
   obtain ⟨p, hi, hm, hI⟩ := bg2_m hβ S W hW hWg; obtain ⟨c, rfl⟩ := hs p hI.1 hI.2
   by_cases h0 : c = 0
   · exact .inl ((Submodule.eq_bot_iff _).2 fun w hw => by simpa [h0] using (hi w hw).symm)
   · exact .inr (Submodule.eq_top_iff'.2 fun v => by
      simpa [smul_smul, inv_mul_cancel₀ h0] using hm (c⁻¹ • v))
private lemma gprSingle {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (S : GradedProjRep G β) (hS
 : S.IsIrreducible) : ∃ g₀ : G, S.proj g₀ ≠ 0 ∧ ∀ h : G, S.proj h ≠ 0 → ∃ k : G, h = k * g₀ * k⁻¹ :=
 by
 obtain ⟨g₀, hg₀⟩ : ∃ g, S.proj g ≠ 0 := not_forall.1 fun h =>
  (finBasis ℂ S.toProj.V).ne_zero ⟨0, hS.1⟩ (by simpa [h] using (bg2_o S _).symm)
 refine ⟨g₀, hg₀, fun h hh => by_contra fun hn => hh (LinearMap.ext fun v => ?_)⟩
 let cl (a : G) := ∃ k : G, a = k * g₀ * k⁻¹
 let W : Submodule ℂ S.toProj.V :=
  { carrier := {u | ∀ a, ¬ cl a → S.proj a u = 0}
    zero_mem' _ _ := map_zero _
    add_mem' x y a ha := by rw [map_add, x a ha, y a ha, add_zero]
    smul_mem' _ _ x a ha := by rw [map_smul, x a ha, smul_zero] }
 have hG (k : G) (u) (hu : u ∈ W) : S.toProj.ρ k u ∈ W := fun a ha => by
  have hc := S.proj_conj k (k⁻¹ * a * k) u
  have ea : k * (k⁻¹ * a * k) * k⁻¹ = a := by group
  rw [← ea, ← hc, hu _ fun ⟨m, hm⟩ => ha ⟨k * m, by rw [← ea, hm]; group⟩, map_zero]
 have hgr (b : G) (u) (hu : u ∈ W) : S.proj b u ∈ W := fun a ha => by
  by_cases e : a = b
  · subst e; rw [bg2_k (S.proj_idem a), hu a ha]
  · exact bg2_k (S.proj_orth a b e) u
 obtain ⟨w, hw⟩ := not_forall.1 fun z => hg₀ (LinearMap.ext z)
 have ht := (hS.2 W hG hgr).resolve_left fun hb => hw ((Submodule.mem_bot ℂ).1 (hb ▸
  show S.proj g₀ w ∈ W from fun a ha => bg2_k (S.proj_orth a g₀ fun e => ha ⟨1, by simp [e]⟩) w))
 exact (ht ▸ Submodule.mem_top : v ∈ W) h hn
private def bg2_s {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (S : GradedProjRep G β) (q :
 S.toProj.V →ₗ[ℂ] S.toProj.V) (hq : bg2_I S S q) : GradedProjRep G β :=
 { toProj := ⟨ker q, inferInstance, inferInstance, inferInstance,
    fun g => restrict (S.toProj.ρ g) fun _ hv => by
     rw [mem_ker, ← comp_apply, hq.1, comp_apply, mem_ker.1 hv, map_zero],
    LinearMap.ext fun v => Subtype.ext congr($S.toProj.map_one v.1),
    fun g h => LinearMap.ext fun v => Subtype.ext congr($(S.toProj.map_mul g h) v.1)⟩
   proj h := restrict (S.proj h) fun _ hv => by
    rw [mem_ker, ← comp_apply, hq.2, comp_apply, mem_ker.1 hv, map_zero]
   proj_idem h := LinearMap.ext fun v => Subtype.ext congr($(S.proj_idem h) v.1)
   proj_orth g h e := LinearMap.ext fun v => Subtype.ext congr($(S.proj_orth g h e) v.1)
   proj_sum := LinearMap.ext fun v => Subtype.ext (by
    simpa [LinearMap.sum_apply, Submodule.coe_sum] using bg2_o S v.1)
   proj_conj k g v := Subtype.ext (S.proj_conj k g v.1) }
private lemma bg2_c {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (S
 : GradedProjRep G β) : ∃ (m : ℕ) (T : Fin m → GradedProjRep G β) (inj : ∀ i, (T i).toProj.V →ₗ[ℂ]
 S.toProj.V) (pr : ∀ i, S.toProj.V →ₗ[ℂ] (T i).toProj.V), (∀ i, (T i).IsIrreducible) ∧ (∀ i, bg2_I
 (T i) S (inj i)) ∧ (∀ i, bg2_I S (T i) (pr i)) ∧ (∀ i, pr i ∘ₗ inj i = .id) ∧ (∀ i j, i ≠ j → pr j
 ∘ₗ inj i = 0) ∧ ∑ i, inj i ∘ₗ pr i = .id := by
 generalize hn : finrank ℂ S.toProj.V = n
 induction n using Nat.strong_induction_on generalizing S with | h n ih =>
 by_cases h0 : n = 0
 · have _ := finrank_zero_iff.1 (hn.trans h0)
   exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    LinearMap.ext fun _ => Subsingleton.elim ..⟩
 · have hp : S.toProj.IsNonzero := Nat.pos_of_ne_zero (hn ▸ h0)
   by_cases hi : S.IsIrreducible
   · exact ⟨1, fun _ => S, fun _ => .id, fun _ => .id, fun _ => hi,
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, fun i j h => (h (Subsingleton.elim i j)).elim, by simp⟩
   · obtain ⟨W, hWG, hWg, hWb, hWt⟩ : ∃ W : Submodule ℂ S.toProj.V,
       (∀ g v, v ∈ W → S.toProj.ρ g v ∈ W) ∧ (∀ h v, v ∈ W → S.proj h v ∈ W) ∧
       W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra h; exact hi ⟨hp, fun W a b => by_contra fun c =>
       h ⟨W, a, b, fun x => c (.inl x), fun x => c (.inr x)⟩⟩
     obtain ⟨p, hpi, hpm, hpI⟩ := bg2_m hβ S W hWG hWg
     let q := LinearMap.id - p
     have hqI : bg2_I S S q := ⟨fun g => by simp [q, sub_comp, comp_sub, hpI.1 g],
       fun h => by simp [q, sub_comp, comp_sub, hpI.2 h]⟩
     have hW : ker q = W := Submodule.ext fun v =>
      ⟨fun h => (show v = p v from sub_eq_zero.1 (mem_ker.1 h)).symm ▸ hpm v,
       fun h => by simp [q, mem_ker, hpi v h]⟩
     have hr : LinearMap.range p = W :=
      le_antisymm (by rintro _ ⟨v, rfl⟩; exact hpm v) fun w hw => ⟨w, hpi w hw⟩
     have hWl : finrank ℂ (ker q) < n := hW.symm ▸ hn ▸ Submodule.finrank_lt hWt
     have _ := Submodule.nontrivial_iff_ne_bot.2 hWb
     have hWp : 0 < finrank ℂ W := finrank_pos
     have hKl : finrank ℂ (ker p) < n := by
      have := finrank_range_add_finrank_ker p; rw [hr, hn] at this; omega
     let A := bg2_s S q hqI; let B := bg2_s S p hpI
     obtain ⟨m₁, T₁, i₁, p₁, I₁, iI₁, pI₁, pi₁, o₁, t₁⟩ := ih _ hWl A rfl
     obtain ⟨m₂, T₂, i₂, p₂, I₂, iI₂, pI₂, pi₂, o₂, t₂⟩ := ih _ hKl B rfl
     let gA : S.toProj.V →ₗ[ℂ] A.toProj.V := codRestrict (ker q) p fun v => hW.symm ▸ hpm v
     let gB : S.toProj.V →ₗ[ℂ] B.toProj.V := codRestrict (ker p) q fun v => by
      simp [q, mem_ker, hpi _ (hpm v)]
     let fA : A.toProj.V →ₗ[ℂ] S.toProj.V := (ker q).subtype
     let fB : B.toProj.V →ₗ[ℂ] S.toProj.V := (ker p).subtype
     have igA : bg2_I S A gA := ⟨fun g => LinearMap.ext fun v => Subtype.ext (bg2_k (hpI.1 g) v),
       fun h => LinearMap.ext fun v => Subtype.ext (bg2_k (hpI.2 h) v)⟩
     have igB : bg2_I S B gB := ⟨fun g => LinearMap.ext fun v => Subtype.ext (bg2_k (hqI.1 g) v),
       fun h => LinearMap.ext fun v => Subtype.ext (bg2_k (hqI.2 h) v)⟩
     have eAA : gA ∘ₗ fA = .id := LinearMap.ext fun v => Subtype.ext (hpi v.1 (hW ▸ v.2))
     have eBB : gB ∘ₗ fB = .id := LinearMap.ext fun v => Subtype.ext
      (show v.1 - p v.1 = v.1 by rw [mem_ker.1 v.2, sub_zero])
     have eAB : gA ∘ₗ fB = 0 := LinearMap.ext fun v => Subtype.ext v.2
     have eBA : gB ∘ₗ fA = 0 := LinearMap.ext fun v => Subtype.ext v.2
     let TS : Fin m₁ ⊕ Fin m₂ → GradedProjRep G β := Sum.elim T₁ T₂
     let iS : ∀ s, (TS s).toProj.V →ₗ[ℂ] S.toProj.V
      | .inl a => fA ∘ₗ i₁ a | .inr b => fB ∘ₗ i₂ b
     let pS : ∀ s, S.toProj.V →ₗ[ℂ] (TS s).toProj.V
      | .inl a => p₁ a ∘ₗ gA | .inr b => p₂ b ∘ₗ gB
     let e := (finSumFinEquiv (m := m₁) (n := m₂)).symm
     have hIs (s) : (TS s).IsIrreducible := by cases s <;> [exact I₁ _; exact I₂ _]
     have hiS (s) : bg2_I (TS s) S (iS s) := by
      cases s
      · exact bg2_C (iI₁ _) (⟨fun _ => rfl, fun _ => rfl⟩ : bg2_I A S fA)
      · exact bg2_C (iI₂ _) (⟨fun _ => rfl, fun _ => rfl⟩ : bg2_I B S fB)
     have hpS (s) : bg2_I S (TS s) (pS s) := by
      cases s <;> [exact bg2_C igA (pI₁ _); exact bg2_C igB (pI₂ _)]
     have hpiS (s) : pS s ∘ₗ iS s = .id := by
      rcases s with a | b <;> refine LinearMap.ext fun v => ?_
      · change p₁ a ((gA ∘ₗ fA) (i₁ a v)) = v; rw [eAA]; exact bg2_k (pi₁ a) v
      · change p₂ b ((gB ∘ₗ fB) (i₂ b v)) = v; rw [eBB]; exact bg2_k (pi₂ b) v
     have hoS (s₁ s₂) (ne : s₁ ≠ s₂) : pS s₂ ∘ₗ iS s₁ = 0 := by
      rcases s₁ with a | b <;> rcases s₂ with c | d <;> refine LinearMap.ext fun v => ?_
      · change p₁ c ((gA ∘ₗ fA) (i₁ a v)) = 0
        rw [eAA]; exact bg2_k (o₁ a c fun r => ne (r ▸ rfl)) v
      · change p₂ d ((gB ∘ₗ fA) (i₁ a v)) = 0; rw [eBA, LinearMap.zero_apply, map_zero]
      · change p₁ c ((gA ∘ₗ fB) (i₂ b v)) = 0; rw [eAB, LinearMap.zero_apply, map_zero]
      · change p₂ d ((gB ∘ₗ fB) (i₂ b v)) = 0
        rw [eBB]; exact bg2_k (o₂ b d fun r => ne (r ▸ rfl)) v
     refine ⟨m₁ + m₂, fun k => TS (e k), fun k => iS (e k), fun k => pS (e k),
      fun k => hIs (e k), fun k => hiS (e k), fun k => hpS (e k), fun k => hpiS (e k),
      fun j k h => hoS _ _ (e.injective.ne h),
      (Fintype.sum_equiv e _ (fun s => iS s ∘ₗ pS s) fun _ => rfl).trans ?_⟩
     rw [Fintype.sum_sum_type]; ext v
     have h1 : ∑ a, i₁ a (p₁ a (gA v)) = gA v := by simpa [LinearMap.sum_apply] using congr($t₁ _)
     have h2 : ∑ b, i₂ b (p₂ b (gB v)) = gB v := by simpa [LinearMap.sum_apply] using congr($t₂ _)
     simp only [LinearMap.add_apply, LinearMap.sum_apply, id_apply]
     change ∑ a, fA (i₁ a (p₁ a (gA v))) + ∑ b, fB (i₂ b (p₂ b (gB v))) = v
     rw [← map_sum, ← map_sum, h1, h2]; exact add_sub_cancel (p v) v
private def bg2_G {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (A B : GradedProjRep G β) : Prop
 := ∃ e : A.toProj.V ≃ₗ[ℂ] B.toProj.V, bg2_I A B e.toLinearMap
private lemma bg2_h {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} {A B : GradedProjRep G β}
 (hA : A.IsIrreducible) (hB : B.IsIrreducible) {f : A.toProj.V →ₗ[ℂ] B.toProj.V} (hf : f ≠ 0) (hI :
 bg2_I A B f) : Function.Bijective f :=
 ⟨ker_eq_bot.1 ((hA.2 (ker f)
   (fun g _ hv => by rw [mem_ker, ← comp_apply, hI.1, comp_apply, mem_ker.1 hv, map_zero])
   fun h _ hv => by rw [mem_ker, ← comp_apply, hI.2, comp_apply, mem_ker.1 hv, map_zero]
   ).resolve_right fun ht => hf (LinearMap.ext fun _ => mem_ker.1 (ht ▸ Submodule.mem_top))),
  range_eq_top.1 ((hB.2 (LinearMap.range f) (by rintro g _ ⟨u, rfl⟩; exact ⟨_, congr($(hI.1 g) u)⟩)
   (by rintro h _ ⟨u, rfl⟩; exact ⟨_, congr($(hI.2 h) u)⟩)).resolve_left
   fun hb => hf (LinearMap.ext fun v => (Submodule.mem_bot ℂ).1 (hb ▸ ⟨v, rfl⟩)))⟩
private def prToGr {G : Type} [Group G] [Fintype G] [DecidableEq G] {β : G → G → ℂ} (R : ProjRep G
 β) : GradedProjRep G β where
 toProj := R
 proj g := if g = 1 then .id else 0
 proj_idem g := by split_ifs <;> rfl
 proj_orth g h e := by split_ifs with a b <;> [exact (e (a.trans b.symm)).elim; rfl; rfl; rfl]
 proj_sum := by simp
 proj_conj k g v := by
  simp only [mul_inv_eq_iff_eq_mul, one_mul, mul_eq_left]; split_ifs <;> simp
private noncomputable def twReg (G : Type) [Group G] [Fintype G] {β : G → G → ℂ} (hβ :
 IsNormTwoCocycle β) : ProjRep G β :=
 ⟨G → ℂ, inferInstance, inferInstance, inferInstance,
  fun g => ⟨⟨fun f x => β g (g⁻¹ * x) * f (g⁻¹ * x), fun _ _ => funext fun _ => mul_add ..⟩,
   fun _ _ => funext fun _ => mul_left_comm ..⟩,
  LinearMap.ext fun _ => funext fun x => by simp [(hβ.2.1 x).1],
  fun g h => LinearMap.ext fun _ => funext fun x => by
   have c := hβ.2.2 g h (h⁻¹ * g⁻¹ * x)
   rw [show h * (h⁻¹ * g⁻¹ * x) = g⁻¹ * x by group] at c
   simp only [comp_apply, coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_inv_rev, ← mul_assoc]; rw [mul_comm (β g _) (β h _), c]⟩
private noncomputable def grReg (G : Type) [Group G] [Fintype G] {β : G → G → ℂ} (hβ :
 IsNormTwoCocycle β) : GradedProjRep G β :=
 let _ : DecidableEq G := Classical.decEq G
 { toProj := ⟨G × G → ℂ, inferInstance, inferInstance, inferInstance,
    fun g => ⟨⟨fun f p => β g (g⁻¹ * p.2) * f (g⁻¹ * p.1 * g, g⁻¹ * p.2),
     fun _ _ => funext fun _ => mul_add ..⟩, fun _ _ => funext fun _ => mul_left_comm ..⟩,
    LinearMap.ext fun _ => funext fun p => by simp [(hβ.2.1 p.2).1],
    fun g h => LinearMap.ext fun _ => funext fun p => by
     have c := hβ.2.2 g h (h⁻¹ * g⁻¹ * p.2)
     rw [show h * (h⁻¹ * g⁻¹ * p.2) = g⁻¹ * p.2 by group] at c
     simp only [comp_apply, coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      mul_inv_rev, ← mul_assoc]; rw [mul_comm (β g _) (β h _), c]⟩
   proj a :=
    { toFun f p := if p.1 = a then f p else 0
      map_add' _ _ := funext fun p => by
       by_cases h : p.1 = a <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]
      map_smul' _ _ := funext fun p => by by_cases h : p.1 = a <;>
       simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero] }
   proj_idem a := by
    refine LinearMap.ext fun _ => funext fun p => ?_
    dsimp only [comp_apply, coe_mk, AddHom.coe_mk]
    by_cases h : p.1 = a <;> simp only [h, ↓reduceIte]
   proj_orth a b e := by
    refine LinearMap.ext fun _ => funext fun p => ?_
    dsimp only [comp_apply, coe_mk, AddHom.coe_mk]
    by_cases h : p.1 = b
    · subst h; simp only [↓reduceIte, if_neg e.symm]; rfl
    · simp only [h, ↓reduceIte]; exact ite_self 0
   proj_sum := by
    refine LinearMap.ext fun _ => funext fun _ => ?_
    simp only [LinearMap.sum_apply, Finset.sum_apply, coe_mk, AddHom.coe_mk, sum_ite_eq, mem_univ,
     ↓reduceIte, id_apply]
   proj_conj k a _ := funext fun p => by
    dsimp only [coe_mk, AddHom.coe_mk]
    have e : (k⁻¹ * p.1 * k = a) ↔ p.1 = k * a * k⁻¹ :=
     ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩
    by_cases h : p.1 = k * a * k⁻¹
    · rw [if_pos h, if_pos (e.2 h)]
    · simp only [h, mt e.1 h, ↓reduceIte, mul_zero] }
private lemma bg2_f (G : Type) [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) : ∃
 (Idx : Type) (_ : Fintype Idx) (rep : Idx → GradedProjRep G β), (∀ i, (rep i).IsIrreducible) ∧ (∀ i
 j, i ≠ j → ¬ bg2_G (rep i) (rep j)) ∧ (∀ S : GradedProjRep G β, S.IsIrreducible → ∃ i : Idx,
 bg2_G (rep i) S) := by
 let _ := Classical.decEq G
 obtain ⟨m, T, inj, pr, hI, _, hp, _, _, htot⟩ := bg2_c hβ (grReg G hβ)
 have hemb (S : GradedProjRep G β) (hS : S.IsIrreducible) : ∃ k, bg2_G (T k) S := by
  let b := finBasis ℂ S.toProj.V; let u := b ⟨0, hS.1⟩; let α := b.coord ⟨0, hS.1⟩
  let E : S.toProj.V →ₗ[ℂ] (grReg G hβ).toProj.V :=
   { toFun v p := α (S.toProj.ρInv p.2 (S.proj p.1 v))
     map_add' _ _ := funext fun _ => by simp only [map_add]; rfl
     map_smul' _ _ := funext fun _ => by simp only [map_smul, smul_eq_mul]; rfl }
  have hne : E ≠ 0 := fun z => one_ne_zero (α := ℂ) (by
   have h0 : ∑ a : G, α (S.toProj.ρInv 1 (S.proj a u)) = 0 :=
    sum_eq_zero fun a _ => congr($z u (a, 1))
   simp only [ProjRep.ρInv, (hβ.2.1 1).1, inv_one, one_smul, S.toProj.map_one, id_apply, ← map_sum,
    bg2_o] at h0
   simp [α, u] at h0)
  have hEI : bg2_I S (grReg G hβ) E := ⟨fun g => LinearMap.ext fun v => funext fun p => by
     change α _ = β g (g⁻¹ * p.2) * α (S.toProj.ρInv (g⁻¹ * p.2) (S.proj (g⁻¹ * p.1 * g) v))
     have cj := S.proj_conj g (g⁻¹ * p.1 * g) v
     rw [show g * (g⁻¹ * p.1 * g) * g⁻¹ = p.1 by group] at cj
     rw [← S.toProj.ρInv_ρ_apply hβ g (S.proj _ v), cj, bg2_k (S.toProj.ρInv_mul hβ g (g⁻¹ * p.2)),
      mul_inv_cancel_left, LinearMap.smul_apply, map_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (hβ.1 g _)],
    fun a => LinearMap.ext fun v => funext fun p => by
     change α (S.toProj.ρInv p.2 (S.proj p.1 (S.proj a v))) = if p.1 = a then E v p else 0
     rw [ydPApp]; split_ifs <;> [rfl; simp]⟩
  obtain ⟨k, hk⟩ : ∃ k, pr k ∘ₗ E ≠ 0 := not_forall.1 fun h => hne (by
   rw [← id_comp E, ← htot, lm_sum_comp]; simp [comp_assoc, h])
  have fI := bg2_C hEI (hp k)
  let e := LinearEquiv.ofBijective _ (bg2_h hS (hI k) hk fI)
  exact ⟨k, e.symm, bg2_E e fI⟩
 let s : Setoid (Fin m) := ⟨fun i j => bg2_G (T i) (T j),
  fun _ => ⟨.refl ℂ _, fun _ => rfl, fun _ => rfl⟩, fun ⟨e, h⟩ => ⟨e.symm, bg2_E e h⟩,
  fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, bg2_C h₁ h₂⟩⟩
 let _ := Classical.decRel s.r
 refine ⟨Quotient s, inferInstance, fun q => T q.out, fun q => hI q.out,
  fun p q ne h => ne (by rw [← Quotient.out_eq p, ← Quotient.out_eq q]; exact Quotient.sound h),
  fun S hS => ?_⟩
 obtain ⟨k, e, h⟩ := hemb S hS
 obtain ⟨e₀, h₀⟩ : bg2_G (T (Quotient.mk s k).out) (T k) :=
  @Quotient.exact _ s _ _ (Quotient.out_eq (Quotient.mk s k))
 exact ⟨Quotient.mk s k, e₀.trans e, bg2_C h₀ h⟩
private def bg2_P {G : Type} [Group G] {β : G → G → ℂ} (A B : ProjRep G β) : Prop :=
 ∃ e : A.V ≃ₗ[ℂ] B.V, ∀ g, e.toLinearMap ∘ₗ A.ρ g = B.ρ g ∘ₗ e.toLinearMap
private lemma bg2_t {G : Type} [Group G] [Fintype G] [DecidableEq G] {β : G → G → ℂ} (R : ProjRep
 G β) (hR : R.IsIrreducible) : (prToGr R).IsIrreducible :=
 ⟨hR.1, fun W hG _ => hR.2 W hG⟩
private lemma prWedd (G : Type) [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) : ∃
 (Idx : Type) (_ : Fintype Idx) (rep : Idx → ProjRep G β), (∀ i, (rep i).IsIrreducible) ∧ (∀ i j, i
 ≠ j → ¬ bg2_P (rep i) (rep j)) ∧ (∀ R : ProjRep G β, R.IsIrreducible → ∃ i : Idx, bg2_P (rep i)
 R) ∧ (let _ : Fintype Idx := ‹_›; ∑ i : Idx, finrank ℂ (rep i).V ^ 2 = Fintype.card G) := by
 classical
 obtain ⟨GI, hF, gr, gI, gN, gA⟩ := bg2_f G hβ; let _ := hF
 let PI := {i : GI // (gr i).proj 1 = .id}
 let pr₀ (i : PI) := (gr i.1).toProj
 have pe (i : PI) (a : G) : (gr i.1).proj a = if a = 1 then .id else 0 := by
  split_ifs with h
  · exact h ▸ i.2
  · rw [← comp_id ((gr i.1).proj a), ← i.2, (gr i.1).proj_orth a 1 h]
 have pI (i : PI) : (pr₀ i).IsIrreducible := ⟨(gI i.1).1, fun W hG => (gI i.1).2 W hG
  fun a _ hv => by rw [pe i a]; split_ifs <;> simp [hv, W.zero_mem]⟩
 have pN (i j : PI) (ne : i ≠ j) : ¬ bg2_P (pr₀ i) (pr₀ j) := fun ⟨e, hG⟩ =>
  gN i.1 j.1 (Subtype.val_injective.ne ne) ⟨e, hG, fun a => by rw [pe, pe]; split_ifs <;> simp⟩
 have pA (R : ProjRep G β) (hR : R.IsIrreducible) : ∃ i : PI, bg2_P (pr₀ i) R := by
  obtain ⟨i, e, hG, hg⟩ := gA (prToGr R) (bg2_t R hR)
  exact ⟨⟨i, LinearMap.ext fun v => e.injective ((bg2_k (hg 1) v).trans
   (by dsimp only [prToGr, comp_apply]; rw [if_pos rfl]; rfl))⟩, e, hG⟩
 refine ⟨PI, inferInstance, pr₀, pI, pN, pA, ?_⟩
 let reg := prToGr (twReg G hβ)
 obtain ⟨m, T, inj, pr, hTI, hi, hp, hpi, ho, htot⟩ := bg2_c hβ reg
 let HS (R : ProjRep G β) : Submodule ℂ (R.V →ₗ[ℂ] reg.toProj.V) :=
  { carrier := {f | ∀ g, f ∘ₗ R.ρ g = reg.toProj.ρ g ∘ₗ f}
    zero_mem' _ := by simp
    add_mem' a b g := by simp [add_comp, comp_add, a g, b g]
    smul_mem' _ _ a g := by simp [smul_comp, comp_smul, a g] }
 have frob (R : ProjRep G β) : finrank ℂ (HS R) = finrank ℂ R.V := by
  let φ : HS R ≃ₗ[ℂ] Dual ℂ R.V :=
   { toFun f := ⟨⟨fun v => f.1 v 1, fun u v => congr($(f.1.map_add u v) 1)⟩,
      fun c v => congr($(f.1.map_smul c v) 1)⟩
     invFun α := ⟨⟨⟨fun v x => α (R.ρInv x v),
      fun _ _ => funext fun _ => by simp only [map_add]; rfl⟩,
      fun _ _ => funext fun _ => by simp only [map_smul, smul_eq_mul]; rfl⟩,
      fun g => LinearMap.ext fun v => funext fun x => by
       change α (R.ρInv x (R.ρ g v)) = β g (g⁻¹ * x) * α (R.ρInv (g⁻¹ * x) v)
       have q := bg2_k (R.ρInv_mul hβ g (g⁻¹ * x)) (R.ρ g v)
       simp only [R.ρInv_ρ_apply hβ, mul_inv_cancel_left, LinearMap.smul_apply] at q
       rw [q, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hβ.1 g _)]⟩
     map_add' _ _ := rfl, map_smul' _ _ := rfl
     left_inv f := Subtype.ext (LinearMap.ext fun v => funext fun x => by
      have q : f.1 (R.ρ x⁻¹ v) 1 = β x⁻¹ (x⁻¹⁻¹ * 1) * f.1 v (x⁻¹⁻¹ * 1) := congr($(f.2 x⁻¹) v 1)
      simp only [inv_inv, mul_one, bg2_y hβ] at q
      change f.1 (R.ρInv x v) 1 = f.1 v x
      rw [ProjRep.ρInv, LinearMap.smul_apply, map_smul]
      change (β x x⁻¹)⁻¹ * f.1 (R.ρ x⁻¹ v) 1 = f.1 v x
      rw [q, inv_mul_cancel_left₀ (hβ.1 x x⁻¹)])
     right_inv α := LinearMap.ext fun v => by
      change α (R.ρInv 1 v) = α v; simp [ProjRep.ρInv, (hβ.2.1 1).1, R.map_one] }
  rw [φ.finrank_eq, Subspace.dual_finrank_eq]
 have tI (k : Fin m) : (T k).toProj.IsIrreducible := ⟨(hTI k).1, fun W hG =>
  (hTI k).2 W hG fun a v hv => by
   have q : (T k).proj a v = pr k ((if a = 1 then (LinearMap.id : reg.toProj.V →ₗ[ℂ] _)
     else 0) (inj k v)) := (bg2_k (hpi k) _).symm.trans (congrArg (pr k) (bg2_k ((hi k).2 a) v))
   rw [q]; by_cases ha : a = 1
   · rw [if_pos ha]; exact (show pr k (inj k v) = v from bg2_k (hpi k) v).symm ▸ hv
   · rw [if_neg ha, LinearMap.zero_apply, map_zero]; exact W.zero_mem⟩
 choose idx hidx using fun k => pA (T k).toProj (tI k)
 have hm (i : PI) : (univ.filter fun k => idx k = i).card = finrank ℂ (pr₀ i).V := by
  let F := univ.filter fun k => idx k = i
  choose eS heS using fun k : F => (mem_filter.1 k.2).2 ▸ hidx k.1
  let b := finBasis ℂ (pr₀ i).V; let u := b ⟨0, (pI i).1⟩; let α := b.coord ⟨0, (pI i).1⟩
  have ha : α u = 1 := by simp [α, u]
  let ψ : (F → ℂ) ≃ₗ[ℂ] HS (pr₀ i) :=
   { toFun c := ⟨∑ k, c k • inj k.1 ∘ₗ (eS k).toLinearMap, fun g => by
      simp only [lm_sum_comp, lm_comp_sum, smul_comp, comp_smul]; refine sum_congr rfl fun k _ => ?_
      rw [comp_assoc, heS k g, ← comp_assoc, (hi k.1).1 g, comp_assoc]⟩
     map_add' _ _ := Subtype.ext (by simp [add_smul, sum_add_distrib])
     map_smul' _ _ := Subtype.ext (by simp [mul_smul, smul_sum])
     invFun f k := α ((eS k).symm (pr k.1 (f.1 u)))
     left_inv c := funext fun k => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, LinearEquiv.coe_coe,
       map_sum, map_smul, smul_eq_mul]
      rw [Fintype.sum_eq_single k fun j ne => by
       rw [bg2_k (ho j.1 k.1 (Subtype.val_injective.ne ne)), LinearMap.zero_apply, map_zero,
        map_zero, mul_zero]]
      rw [bg2_k (hpi k.1), id_apply, (eS k).symm_apply_apply, ha, mul_one]
     right_inv f := Subtype.ext (by
      have it (k) (g) : (pr k ∘ₗ f.1) ∘ₗ (pr₀ i).ρ g = (T k).toProj.ρ g ∘ₗ pr k ∘ₗ f.1 := by
       rw [comp_assoc, f.2 g, ← comp_assoc, (hp k).1 g, comp_assoc]
      have hS (k : F) : α ((eS k).symm (pr k.1 (f.1 u))) • (eS k).toLinearMap = pr k.1 ∘ₗ f.1 := by
       obtain ⟨c, hc⟩ := prSchur (pr₀ i) (pI i) ((eS k).symm.toLinearMap ∘ₗ pr k.1 ∘ₗ f.1)
        fun g => LinearMap.ext fun v => (eS k).injective (by
         have r1 := bg2_k (it k.1 g) v
         have r2 := bg2_k (heS k g) ((eS k).symm (pr k.1 (f.1 v)))
         simp only [comp_apply, LinearEquiv.coe_coe, (eS k).apply_symm_apply] at r1 r2 ⊢
         exact r1.trans r2.symm)
       have : α ((eS k).symm (pr k.1 (f.1 u))) = c := by simpa [ha] using congrArg α congr($hc u)
       rw [this]; exact LinearMap.ext fun v => by simpa using congrArg (eS k) congr($hc v).symm
      have tg {A B : ProjRep G β} (m : A.V →ₗ[ℂ] B.V) (a : G) :
        m ∘ₗ (prToGr A).proj a = (prToGr B).proj a ∘ₗ m := by
       change m ∘ₗ (if a = 1 then .id else 0) = (if a = 1 then .id else 0) ∘ₗ m; split_ifs <;> simp
      have hn (k) (nk : k ∉ F) : pr k ∘ₗ f.1 = 0 := by_contra fun ne => by
       have gi : bg2_I (prToGr (pr₀ i)) (prToGr (T k).toProj) (pr k ∘ₗ f.1) := ⟨it k, tg _⟩
       let e₁ := LinearEquiv.ofBijective _ (bg2_h (bg2_t _ (pI i)) (bg2_t _ (tI k)) ne gi)
       obtain ⟨ek, hek⟩ := hidx k
       exact pN (idx k) i (fun e => nk (mem_filter.2 ⟨mem_univ k, e⟩))
        ⟨ek.trans e₁.symm, (bg2_C (X := prToGr (pr₀ (idx k))) (Y := prToGr (T k).toProj)
         (Z := prToGr (pr₀ i)) ⟨hek, tg _⟩ (bg2_E e₁ gi)).1⟩
      simp only [← comp_smul, hS]
      rw [sum_coe_sort F fun k => inj k ∘ₗ pr k ∘ₗ f.1,
       sum_subset (subset_univ F) fun k _ nk => by rw [hn k nk, comp_zero]]
      simp only [← comp_assoc, ← lm_sum_comp, htot, id_comp]) }
  simpa [finrank_pi, frob] using ψ.finrank_eq
 have hsr : ∑ k, finrank ℂ (T k).toProj.V = Fintype.card G := by
  let Φ : (∀ k, (T k).toProj.V) ≃ₗ[ℂ] reg.toProj.V :=
   { toFun x := ∑ k, inj k (x k), invFun v k := pr k v
     map_add' _ _ := by simp [sum_add_distrib], map_smul' _ _ := by simp [smul_sum]
     left_inv x := funext fun k => by
      dsimp only; rw [map_sum, Fintype.sum_eq_single k fun j ne => bg2_k (ho j k ne) _]
      exact bg2_k (hpi k) _
     right_inv v := by simpa [LinearMap.sum_apply] using congr($htot v) }
  exact (finrank_pi_fintype ℂ).symm.trans (Φ.finrank_eq.trans (finrank_pi ℂ))
 rw [← hsr, show (∑ k, finrank ℂ (T k).toProj.V) = ∑ k, finrank ℂ (pr₀ (idx k)).V from
  sum_congr rfl fun k _ => (hidx k).choose.finrank_eq.symm,
  ← sum_fiberwise_of_maps_to (g := idx) fun _ _ => mem_univ _]
 refine sum_congr rfl fun i _ => ?_
 rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, smul_eq_mul, hm, sq]
private def bg2_M {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1)) := {f :
 X.toProj.V →ₗ[ℂ] Y.toProj.V // bg2_I X Y f}
private instance ydMorAddCommGroup {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _
 => 1)) : AddCommGroup (bg2_M X Y) where
 add f g := ⟨f.1 + g.1, fun k => by simp [add_comp, comp_add, f.2.1 k, g.2.1 k],
  fun a => by simp [add_comp, comp_add, f.2.2 a, g.2.2 a]⟩
 zero := ⟨0, fun _ => by simp, fun _ => by simp⟩
 neg f := ⟨-f.1, fun k => by simp [neg_comp, comp_neg, f.2.1 k],
  fun a => by simp [neg_comp, comp_neg, f.2.2 a]⟩
 sub f g := ⟨f.1 - g.1, fun k => by simp [sub_comp, comp_sub, f.2.1 k, g.2.1 k],
  fun a => by simp [sub_comp, comp_sub, f.2.2 a, g.2.2 a]⟩
 nsmul n f := ⟨n • f.1, fun k => by simp [smul_comp, comp_smul, f.2.1 k],
  fun a => by simp [smul_comp, comp_smul, f.2.2 a]⟩
 zsmul n f := ⟨n • f.1, fun k => by simp [smul_comp, comp_smul, f.2.1 k],
  fun a => by simp [smul_comp, comp_smul, f.2.2 a]⟩
 add_assoc _ _ _ := Subtype.ext (add_assoc ..)
 zero_add _ := Subtype.ext (zero_add _)
 add_zero _ := Subtype.ext (add_zero _)
 neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
 add_comm _ _ := Subtype.ext (add_comm ..)
 sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg ..)
 nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
 nsmul_succ _ _ := Subtype.ext (succ_nsmul ..)
 zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
 zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' ..)
 zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' ..)
private instance ydMorModule {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1))
 : Module ℂ (bg2_M X Y) where
 smul c f := ⟨c • f.1, fun k => by simp [smul_comp, comp_smul, f.2.1 k],
  fun a => by simp [smul_comp, comp_smul, f.2.2 a]⟩
 one_smul _ := Subtype.ext (one_smul ℂ _)
 mul_smul _ _ _ := Subtype.ext (mul_smul ..)
 smul_zero _ := Subtype.ext (smul_zero _)
 smul_add _ _ _ := Subtype.ext (smul_add ..)
 add_smul _ _ _ := Subtype.ext (add_smul ..)
 zero_smul _ := Subtype.ext (zero_smul ℂ _)
private instance ydMorFD {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1)) :
 FiniteDimensional ℂ (bg2_M X Y) :=
 .of_injective (⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : bg2_M X Y →ₗ[ℂ] _)
  Subtype.val_injective
private lemma bg2_7 {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ => 1)) (g h : G)
 (v : X.toProj.V) : X.toProj.ρ g (X.toProj.ρ h v) = X.toProj.ρ (g * h) v := by
 simpa using congr($(X.toProj.map_mul g h) v)
private lemma bg2_8 {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ => 1)) (v :
 X.toProj.V) : X.toProj.ρ 1 v = v := congr($X.toProj.map_one v)
private noncomputable def ydTensor {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _
 => 1)) : GradedProjRep G (fun _ _ => 1) where
 toProj := ⟨TensorProduct ℂ X.toProj.V Y.toProj.V, inferInstance, inferInstance, inferInstance,
  fun g => TensorProduct.map (X.toProj.ρ g) (Y.toProj.ρ g),
  by rw [X.toProj.map_one, Y.toProj.map_one, TensorProduct.map_id],
  fun g h => by dsimp only; rw [← map_comp, X.toProj.map_mul, Y.toProj.map_mul]; simp⟩
 proj a := ∑ h : G, TensorProduct.map (X.proj h) (Y.proj (h⁻¹ * a))
 proj_idem a := ext' fun x y => by
  let _ := Classical.decEq G
  simp only [comp_apply, LinearMap.sum_apply, map_sum, map_tmul]; refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_eq_single h fun k ne => by rw [ydPApp, if_neg ne, zero_tmul]]
  simp [ydPApp]
 proj_orth a b ne := ext' fun x y => by
  let _ := Classical.decEq G
  simp only [comp_apply, LinearMap.sum_apply, map_sum, map_tmul, LinearMap.zero_apply]
  exact sum_eq_zero fun h _ => sum_eq_zero fun k _ =>
   if e : k = h then by subst e; simp [ydPApp, ne] else by simp [ydPApp, e]
 proj_sum := ext' fun x y => by
  simp only [LinearMap.sum_apply, map_tmul, id_apply]; rw [sum_comm]
  have s (h : G) : ∑ a, Y.proj (h⁻¹ * a) y = y :=
   (Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun _ => rfl).trans (bg2_o Y y)
  simp only [← tmul_sum, s, ← sum_tmul, bg2_o]
 proj_conj k a z := by
  refine TensorProduct.induction_on z (by simp only [map_zero]) (fun x y => ?_)
   fun _ _ a b => by simp only [map_add, a, b]
  simp only [LinearMap.sum_apply, map_sum, map_tmul, X.proj_conj, Y.proj_conj]
  refine Fintype.sum_equiv ⟨fun h => k * h * k⁻¹, fun h => k⁻¹ * h * k,
   fun _ => by group, fun _ => by group⟩ _ _ fun h => ?_
  dsimp only [Equiv.coe_fn_mk]; congr 2; group
private noncomputable def ydUnit (G : Type) [Group G] [Fintype G] : GradedProjRep G (fun _ _ => 1)
 :=
 let _ : DecidableEq G := Classical.decEq G
 prToGr ⟨ℂ, inferInstance, inferInstance, inferInstance, fun _ => .id, rfl,
  fun _ _ => (one_smul ℂ _).symm⟩
private lemma ydTpTmul {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1)) (a :
 G) (x : X.toProj.V) (y : Y.toProj.V) : (ydTensor X Y).proj a (x ⊗ₜ[ℂ] y) = ∑ h : G, X.proj h x
 ⊗ₜ[ℂ] Y.proj (h⁻¹ * a) y := by
 change (∑ h : G, TensorProduct.map (X.proj h) (Y.proj (h⁻¹ * a))) (x ⊗ₜ[ℂ] y) = _
 simp only [LinearMap.sum_apply, map_tmul]
private noncomputable def bg2_d {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ =>
 1)) : GradedProjRep G (fun _ _ => 1) where
 toProj := ⟨Dual ℂ X.toProj.V, inferInstance, inferInstance, inferInstance,
  fun g => Dual.transpose (X.toProj.ρ g⁻¹),
  LinearMap.ext fun α => LinearMap.ext fun v =>
   show α (X.toProj.ρ (1 : G)⁻¹ v) = α v by rw [inv_one, bg2_8],
  fun g h => LinearMap.ext fun α => LinearMap.ext fun v =>
   show α (X.toProj.ρ h⁻¹ (X.toProj.ρ g⁻¹ v)) = (1 : ℂ) * α (X.toProj.ρ (g * h)⁻¹ v) by
    rw [one_mul, bg2_7, mul_inv_rev]⟩
 proj a := Dual.transpose (X.proj a⁻¹)
 proj_idem a := LinearMap.ext fun α => LinearMap.ext fun v => congrArg α congr($(X.proj_idem a⁻¹) v)
 proj_orth a b e := LinearMap.ext fun α => LinearMap.ext fun v => by
  change α ((X.proj b⁻¹ ∘ₗ X.proj a⁻¹) v) = 0
  rw [X.proj_orth _ _ (inv_injective.ne e.symm), LinearMap.zero_apply, map_zero]
 proj_sum := LinearMap.ext fun α => LinearMap.ext fun v => by
  simp only [LinearMap.sum_apply, Dual.transpose_apply, comp_apply, id_apply, ← map_sum]
  exact congrArg α ((Fintype.sum_equiv (.inv G) _ _ fun _ => rfl).trans (bg2_o X v))
 proj_conj k a α := LinearMap.ext fun v =>
  show α (X.proj a⁻¹ (X.toProj.ρ k⁻¹ v)) = α (X.toProj.ρ k⁻¹ (X.proj (k * a * k⁻¹)⁻¹ v)) by
   rw [X.proj_conj k⁻¹]; congr 3; group
private noncomputable def ydBraid {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _
 => 1)) : bg2_M (ydTensor X Y) (ydTensor Y X) :=
 let F : TensorProduct ℂ X.toProj.V Y.toProj.V →ₗ[ℂ] TensorProduct ℂ Y.toProj.V X.toProj.V :=
  ∑ g : G, (TensorProduct.comm ℂ X.toProj.V Y.toProj.V).toLinearMap ∘ₗ
   TensorProduct.map (X.proj g) (Y.toProj.ρ g)
 ⟨F, fun k => ext' fun x y => by
   change F (X.toProj.ρ k x ⊗ₜ Y.toProj.ρ k y) =
    TensorProduct.map (Y.toProj.ρ k) (X.toProj.ρ k) (F (x ⊗ₜ y))
   simp only [F, LinearMap.sum_apply, map_sum, comp_apply, LinearEquiv.coe_coe, map_tmul, comm_tmul,
    X.proj_conj, bg2_7]
   exact (Fintype.sum_equiv (MulAut.conj k).toEquiv _ _ fun g => by
    simp [MulAut.conj, mul_assoc]).symm,
  fun a => ext' fun x y => by
   let _ := Classical.decEq G
   change F ((ydTensor X Y).proj a (x ⊗ₜ y)) = (ydTensor Y X).proj a (F (x ⊗ₜ y))
   simp only [F, ydTpTmul, LinearMap.sum_apply, map_sum, comp_apply, LinearEquiv.coe_coe, map_tmul,
    comm_tmul]
   refine (sum_congr (g := fun g => Y.proj (a * g⁻¹) (Y.toProj.ρ g y) ⊗ₜ[ℂ] X.proj g x) rfl
    fun g _ => ?_).trans ((map_sum ((ydTensor Y X).proj a) _ _).trans
    (sum_congr rfl fun g _ => (ydTpTmul Y X a _ _).trans ?_)).symm
   · rw [Fintype.sum_eq_single g fun h ne => by rw [ydPApp, if_neg ne, tmul_zero], ydPApp,
      if_pos rfl, Y.proj_conj, show g * (g⁻¹ * a) * g⁻¹ = a * g⁻¹ by group]
   · rw [Fintype.sum_eq_single (a * g⁻¹) fun h ne => by rw [ydPApp,
      if_neg fun e => ne (by rw [← e]; group), tmul_zero], show (a * g⁻¹)⁻¹ * a = g by group,
      ydPApp, if_pos rfl]⟩
private lemma ydBraid_apply {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1))
 (x : X.toProj.V) (y : Y.toProj.V) : (ydBraid X Y).1 (x ⊗ₜ[ℂ] y) = ∑ g : G, Y.toProj.ρ g y ⊗ₜ[ℂ]
 X.proj g x := by
 change (∑ g : G, (TensorProduct.comm ℂ X.toProj.V Y.toProj.V).toLinearMap ∘ₗ
  TensorProduct.map (X.proj g) (Y.toProj.ρ g)) (x ⊗ₜ[ℂ] y) = _
 simp only [LinearMap.sum_apply, comp_apply, LinearEquiv.coe_coe, map_tmul, comm_tmul]
private lemma bg2_v {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _ => 1)) :
  let f : TensorProduct ℂ Y.toProj.V X.toProj.V →ₗ[ℂ] TensorProduct ℂ X.toProj.V Y.toProj.V :=
   ∑ g : G, TensorProduct.map (X.proj g) (Y.toProj.ρ g⁻¹) ∘ₗ
    (TensorProduct.comm ℂ Y.toProj.V X.toProj.V).toLinearMap
  f ∘ₗ (ydBraid X Y).1 = .id ∧ (ydBraid X Y).1 ∘ₗ f = .id := by
 let _ := Classical.decEq G; intro f
 refine ⟨ext' fun x y => ?_, ext' fun y x => ?_⟩
 · change f ((ydBraid X Y).1 (x ⊗ₜ y)) = x ⊗ₜ y
   simp only [f, ydBraid_apply, map_sum, LinearMap.sum_apply, comp_apply, LinearEquiv.coe_coe,
    comm_tmul, map_tmul, bg2_7]
   refine (sum_congr rfl fun g _ => ?_).trans
    ((sum_tmul _ _ y).symm.trans (congrArg (· ⊗ₜ[ℂ] y) (bg2_o X x)))
   rw [Fintype.sum_eq_single g fun h ne => by rw [ydPApp, if_neg ne, zero_tmul]]
   simp [ydPApp, bg2_8]
 · change (ydBraid X Y).1 (f (y ⊗ₜ x)) = y ⊗ₜ x
   refine ((congrArg (ydBraid X Y).1 (show f (y ⊗ₜ x) = ∑ g, X.proj g x ⊗ₜ[ℂ] Y.toProj.ρ g⁻¹ y by
    simp only [f, LinearMap.sum_apply, comp_apply, LinearEquiv.coe_coe, comm_tmul, map_tmul])).trans
    (map_sum (ydBraid X Y).1 _ _)).trans
    ((sum_congr (g := fun g => y ⊗ₜ[ℂ] X.proj g x) rfl fun g _ => (ydBraid_apply X Y _ _).trans
     ?_).trans ((tmul_sum y _ _).symm.trans (congrArg (y ⊗ₜ[ℂ] ·) (bg2_o X x))))
   rw [Fintype.sum_eq_single g fun h ne => by rw [ydPApp, if_neg ne, tmul_zero], ydPApp, if_pos rfl,
    bg2_7, mul_inv_cancel, bg2_8]
private noncomputable def ydBraidInv {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _
 _ => 1)) : bg2_M (ydTensor Y X) (ydTensor X Y) :=
 ⟨∑ g : G, TensorProduct.map (X.proj g) (Y.toProj.ρ g⁻¹) ∘ₗ
   (TensorProduct.comm ℂ Y.toProj.V X.toProj.V).toLinearMap,
  bg2_S (ydBraid X Y).2 (bg2_v X Y).2 (bg2_v X Y).1⟩
private noncomputable def bg2_z (G : Type) [Group G] [Fintype G] : GradedProjRep G (fun _ _ => 1)
 where
 toProj := ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => 0,
  Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩
 proj _ := 0
 proj_idem _ := rfl
 proj_orth _ _ _ := rfl
 proj_sum := Subsingleton.elim ..
 proj_conj _ _ _ := rfl
private noncomputable def bg2_p {G : Type} [Group G] [Fintype G] (X Y : GradedProjRep G (fun _ _
 => 1)) : GradedProjRep G (fun _ _ => 1) where
 toProj := ⟨X.toProj.V × Y.toProj.V, inferInstance, inferInstance, inferInstance,
  fun g => prodMap (X.toProj.ρ g) (Y.toProj.ρ g),
  LinearMap.ext fun p => Prod.ext (bg2_8 X p.1) (bg2_8 Y p.2),
  fun g h => LinearMap.ext fun p => Prod.ext ((bg2_7 X g h p.1).trans (one_smul ℂ _).symm)
    ((bg2_7 Y g h p.2).trans (one_smul ℂ _).symm)⟩
 proj a := prodMap (X.proj a) (Y.proj a)
 proj_idem a := LinearMap.ext fun p =>
  Prod.ext congr($(X.proj_idem a) p.1) congr($(Y.proj_idem a) p.2)
 proj_orth a b e := LinearMap.ext fun p =>
  Prod.ext congr($(X.proj_orth a b e) p.1) congr($(Y.proj_orth a b e) p.2)
 proj_sum := LinearMap.ext fun p => Prod.ext
  (by simpa [LinearMap.sum_apply, Prod.fst_sum] using bg2_o X p.1)
  (by simpa [LinearMap.sum_apply, Prod.snd_sum] using bg2_o Y p.2)
 proj_conj k a p := Prod.ext (X.proj_conj k a p.1) (Y.proj_conj k a p.2)
private lemma ydUpApp {G : Type} [Group G] [Fintype G] [DecidableEq G] (a : G) (c : ℂ) : (ydUnit
 G).proj a c = if a = 1 then c else 0 := by
 dsimp only [ydUnit, prToGr]; split_ifs <;> rfl
private lemma bg2_j {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ => 1)) (f :
 X.toProj.V →ₗ[ℂ] X.toProj.V) : let b := finBasis ℂ X.toProj.V
  ∑ i, f (b i) ⊗ₜ[ℂ] b.coord i = ∑ i, b i ⊗ₜ[ℂ] Dual.transpose f (b.coord i) := by
 intro b
 conv_lhs => arg 2; ext i; rw [← b.sum_repr (f (b i))]
 simp only [sum_tmul, smul_tmul]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
 rw [← tmul_sum]; congr 1; ext v
 conv_rhs => rw [Dual.transpose_apply, comp_apply, ← b.sum_repr v, map_sum, map_sum]
 simp [mul_comm]
private noncomputable def bg2_u {G : Type} [Group G] [Fintype G] [DecidableEq G] {Y :
 GradedProjRep G (fun _ _ => 1)} (z : Y.toProj.V) (hr : ∀ k, Y.toProj.ρ k z = z) (hp : ∀ a, Y.proj a
 z = if a = 1 then z else 0) : bg2_M (ydUnit G) Y :=
 ⟨smulRight (.id : ℂ →ₗ[ℂ] ℂ) z, fun k => LinearMap.ext fun (c : ℂ) =>
   (((Y.toProj.ρ k).map_smul c z).trans (congrArg (c • ·) (hr k))).symm,
  fun a => LinearMap.ext fun (c : ℂ) => by
   let ca : ℂ := (ydUnit G).proj a c
   have hc : ca = if a = 1 then c else 0 := ydUpApp a c
   change ca • z = Y.proj a (c • z)
   rw [hc, map_smul, hp]; by_cases h : a = 1 <;> simp [h]⟩
private noncomputable def bg2_1 {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ =>
 1)) : bg2_M (ydTensor (bg2_d X) X) (ydUnit G) :=
 let L := TensorProduct.lift (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _)
 ⟨L, fun k => ext' fun (α : Dual ℂ X.toProj.V) x =>
   show α (X.toProj.ρ k⁻¹ (X.toProj.ρ k x)) = α x by rw [bg2_7, inv_mul_cancel, bg2_8],
  fun a => ext' fun (α : Dual ℂ X.toProj.V) x => by
   let _ := Classical.decEq G
   refine ((congrArg L (ydTpTmul (bg2_d X) X a α x)).trans (map_sum L _ _)).trans ?_
   change ∑ h : G, α (X.proj h⁻¹ (X.proj (h⁻¹ * a) x)) = (ydUnit G).proj a (α x)
   rw [ydUpApp]; by_cases ha : a = 1
   · subst ha; simp only [mul_one, ↓reduceIte, ydPApp, ← map_sum]
     exact congrArg α ((Fintype.sum_equiv (.inv G) _ _ fun _ => rfl).trans (bg2_o X x))
   · rw [if_neg ha]; exact sum_eq_zero fun h _ => by simp [ydPApp, ha]⟩
private noncomputable def bg2_2 {G : Type} [Group G] [Fintype G] (X : GradedProjRep G (fun _ _ =>
 1)) : bg2_M (ydTensor X (bg2_d X)) (ydUnit G) :=
 let L := TensorProduct.lift (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _) ∘ₗ
  (TensorProduct.comm ℂ X.toProj.V (Dual ℂ X.toProj.V)).toLinearMap
 ⟨L, fun k => ext' fun x (α : Dual ℂ X.toProj.V) =>
   show α (X.toProj.ρ k⁻¹ (X.toProj.ρ k x)) = α x by rw [bg2_7, inv_mul_cancel, bg2_8],
  fun a => ext' fun x (α : Dual ℂ X.toProj.V) => by
   let _ := Classical.decEq G
   refine ((congrArg L (ydTpTmul X (bg2_d X) a x α)).trans (map_sum L _ _)).trans ?_
   change ∑ g : G, α (X.proj (g⁻¹ * a)⁻¹ (X.proj g x)) = (ydUnit G).proj a (α x)
   rw [ydUpApp]; by_cases ha : a = 1
   · subst ha; simp [ydPApp, ← map_sum, bg2_o]
   · rw [if_neg ha]; exact sum_eq_zero fun g _ => by
      rw [ydPApp, if_neg fun e => ha (by simpa [mul_inv_rev] using e), map_zero]⟩
private noncomputable def bg2_3 {G : Type} [Group G] [Fintype G] [DecidableEq G] (X :
 GradedProjRep G (fun _ _ => 1)) : bg2_M (ydUnit G) (ydTensor X (bg2_d X)) :=
 let b := finBasis ℂ X.toProj.V
 bg2_u (∑ i, b i ⊗ₜ[ℂ] b.coord i)
  (fun g => by
   have q := congrArg (TensorProduct.map (X.toProj.ρ g) (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _))
    (bg2_j X (X.toProj.ρ g⁻¹)).symm
   simp only [map_sum, map_tmul, id_apply, bg2_7, mul_inv_cancel, bg2_8] at q
   exact (map_sum (TensorProduct.map (X.toProj.ρ g) (Dual.transpose (X.toProj.ρ g⁻¹))) _ _).trans q)
  fun a => by
   refine ((map_sum ((ydTensor X (bg2_d X)).proj a) _ _).trans
    ((sum_congr rfl fun i _ => ydTpTmul X (bg2_d X) a (b i) (b.coord i)).trans
     sum_comm)).trans ((sum_congr (g := fun h => ∑ i, X.proj h (X.proj (h⁻¹ * a)⁻¹ (b i)) ⊗ₜ[ℂ]
      b.coord i) rfl fun h _ => ?_).trans ?_)
   · change ∑ i, X.proj h (b i) ⊗ₜ[ℂ] Dual.transpose (X.proj (h⁻¹ * a)⁻¹) (b.coord i) = _
     have q := congrArg (TensorProduct.map (X.proj h) (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _))
      (bg2_j X (X.proj (h⁻¹ * a)⁻¹)).symm
     simpa only [map_sum, map_tmul, id_apply] using q
   · by_cases ha : a = 1
     · subst ha; simp only [mul_one, inv_inv, ydPApp, ↓reduceIte]; rw [sum_comm]
       exact sum_congr rfl fun i _ => (sum_tmul _ _ _).symm.trans
        (congrArg (· ⊗ₜ[ℂ] b.coord i) (bg2_o X _))
     · simp only [ha, ↓reduceIte]; exact sum_eq_zero fun h _ => sum_eq_zero fun _ _ => by
        rw [ydPApp, if_neg fun e => ha (by simpa [mul_inv_rev] using e.symm), zero_tmul]
private noncomputable def bg2_4 {G : Type} [Group G] [Fintype G] [DecidableEq G] (X :
 GradedProjRep G (fun _ _ => 1)) : bg2_M (ydUnit G) (ydTensor (bg2_d X) X) :=
 let b := finBasis ℂ X.toProj.V
 let sw := (TensorProduct.comm ℂ X.toProj.V (Dual ℂ X.toProj.V)).toLinearMap
 bg2_u (sw (∑ i, b i ⊗ₜ[ℂ] b.coord i))
  (fun g => by
   have q := congrArg (sw ∘ₗ TensorProduct.map (X.toProj.ρ g) (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _))
    (bg2_j X (X.toProj.ρ g⁻¹)).symm
   simp only [sw, comp_apply, map_sum, LinearEquiv.coe_coe, comm_tmul, map_tmul, id_apply, bg2_7,
    mul_inv_cancel, bg2_8] at q
   exact ((congrArg ((ydTensor (bg2_d X) X).toProj.ρ g) (map_sum sw _ _)).trans
    (map_sum ((ydTensor (bg2_d X) X).toProj.ρ g) _ _)).trans
    (q.trans (map_sum sw (fun i => b i ⊗ₜ[ℂ] b.coord i) univ).symm))
  fun a => by
   refine ((congrArg ((ydTensor (bg2_d X) X).proj a) (map_sum sw _ _)).trans
    ((map_sum ((ydTensor (bg2_d X) X).proj a) _ _).trans
     ((sum_congr rfl fun i _ => ydTpTmul (bg2_d X) X a (b.coord i) (b i)).trans
      sum_comm))).trans ((sum_congr (g := fun h => ∑ i, b.coord i ⊗ₜ[ℂ]
       X.proj (h⁻¹ * a) (X.proj h⁻¹ (b i))) rfl fun h _ => ?_).trans ?_)
   · change ∑ i, Dual.transpose (X.proj h⁻¹) (b.coord i) ⊗ₜ[ℂ] X.proj (h⁻¹ * a) (b i) = _
     have q := congrArg (TensorProduct.map (.id : Dual ℂ X.toProj.V →ₗ[ℂ] _)
      (X.proj (h⁻¹ * a)) ∘ₗ sw) (bg2_j X (X.proj h⁻¹)).symm
     simpa only [sw, comp_apply, map_sum, LinearEquiv.coe_coe, comm_tmul, map_tmul, id_apply]
      using q
   · by_cases ha : a = 1
     · subst ha; simp only [mul_one, ydPApp, ↓reduceIte, map_sum, sw, LinearEquiv.coe_coe,
        comm_tmul]; rw [sum_comm]
       exact sum_congr rfl fun i _ => (tmul_sum _ _ _).symm.trans (congrArg (b.coord i ⊗ₜ ·)
        ((Fintype.sum_equiv (.inv G) _ _ fun _ => rfl).trans (bg2_o X _)))
     · simp only [ha, ↓reduceIte]
       exact sum_eq_zero fun h _ => sum_eq_zero fun _ _ => by simp [ydPApp, ha]
private lemma bg2_9 {G : Type} [Group G] [Fintype G] [DecidableEq G] (X : GradedProjRep G (fun _ _
 => 1)) : let D := Dual ℂ X.toProj.V
  (∀ x, TensorProduct.rid ℂ X.toProj.V (TensorProduct.map (.id : X.toProj.V →ₗ[ℂ] _) (bg2_1 X).1
   (TensorProduct.assoc ℂ X.toProj.V D X.toProj.V ((bg2_3 X).1 (1 : ℂ) ⊗ₜ x))) = x) ∧
  (∀ (α : D) x, TensorProduct.lid ℂ D (TensorProduct.map (bg2_1 X).1 (.id : D →ₗ[ℂ] D)
   ((TensorProduct.assoc ℂ D X.toProj.V D).symm (α ⊗ₜ (bg2_3 X).1 (1 : ℂ)))) x = α x) ∧
  (∀ x, TensorProduct.lid ℂ X.toProj.V (TensorProduct.map (bg2_2 X).1 (.id : X.toProj.V →ₗ[ℂ] _)
   ((TensorProduct.assoc ℂ X.toProj.V D X.toProj.V).symm (x ⊗ₜ (bg2_4 X).1 (1 : ℂ)))) = x) ∧
  (∀ (α : D) x, TensorProduct.rid ℂ D (TensorProduct.map (.id : D →ₗ[ℂ] D) (bg2_2 X).1
   (TensorProduct.assoc ℂ D X.toProj.V D ((bg2_4 X).1 (1 : ℂ) ⊗ₜ α))) x = α x) := by
 intro D; let b := finBasis ℂ X.toProj.V
 have el : (bg2_3 X).1 (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] b.coord i := one_smul ℂ _
 have er : (bg2_4 X).1 (1 : ℂ) = ∑ i, b.coord i ⊗ₜ[ℂ] b i :=
  (one_smul ℂ _).trans (map_sum (TensorProduct.comm ℂ X.toProj.V D) _ _)
 have rx (α : D) (x) : ∑ i, α (b i) * b.repr x i = α x :=
  (sum_congr rfl fun i _ => by rw [mul_comm, ← smul_eq_mul, ← map_smul]).trans
   ((map_sum α _ _).symm.trans (congrArg α (b.sum_repr x)))
 refine ⟨fun x => ?_, fun α x => ?_, fun x => ?_, fun α x => ?_⟩
 · let F := (TensorProduct.rid ℂ X.toProj.V).toLinearMap ∘ₗ
    TensorProduct.map (.id : X.toProj.V →ₗ[ℂ] _) (bg2_1 X).1 ∘ₗ
    (TensorProduct.assoc ℂ X.toProj.V D X.toProj.V).toLinearMap ∘ₗ
    (TensorProduct.mk ℂ _ X.toProj.V).flip x
   exact ((congrArg F el).trans (map_sum F _ _)).trans (b.sum_repr x)
 · let F := applyₗ x ∘ₗ (TensorProduct.lid ℂ D).toLinearMap ∘ₗ
    TensorProduct.map (bg2_1 X).1 (.id : D →ₗ[ℂ] D) ∘ₗ
    (TensorProduct.assoc ℂ D X.toProj.V D).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ D _ α
   exact ((congrArg F el).trans (map_sum F _ _)).trans (rx α x)
 · let F := (TensorProduct.lid ℂ X.toProj.V).toLinearMap ∘ₗ
    TensorProduct.map (bg2_2 X).1 (.id : X.toProj.V →ₗ[ℂ] _) ∘ₗ
    (TensorProduct.assoc ℂ X.toProj.V D X.toProj.V).symm.toLinearMap ∘ₗ
    TensorProduct.mk ℂ X.toProj.V _ x
   exact ((congrArg F er).trans (map_sum F _ _)).trans (b.sum_repr x)
 · let F := applyₗ x ∘ₗ (TensorProduct.rid ℂ D).toLinearMap ∘ₗ
    TensorProduct.map (.id : D →ₗ[ℂ] D) (bg2_2 X).1 ∘ₗ
    (TensorProduct.assoc ℂ D X.toProj.V D).toLinearMap ∘ₗ (TensorProduct.mk ℂ _ D).flip α
   exact ((congrArg F er).trans (map_sum F _ _)).trans (rx α x)
private noncomputable def bg2_a {G : Type} [Group G] [Fintype G] (X Y Z : GradedProjRep G (fun _ _
 => 1)) : bg2_M (ydTensor (ydTensor X Y) Z) (ydTensor X (ydTensor Y Z)) :=
 ⟨(TensorProduct.assoc ℂ X.toProj.V Y.toProj.V Z.toProj.V).toLinearMap,
  fun _ => ext_threefold fun _ _ _ => rfl,
  fun a => ext_threefold fun x y z => by
   let A := TensorProduct.assoc ℂ X.toProj.V Y.toProj.V Z.toProj.V
   have l : (∑ h : G, A ((ydTensor X Y).proj h (x ⊗ₜ y) ⊗ₜ Z.proj (h⁻¹ * a) z)) =
     ∑ h : G, ∑ r : G, X.proj r x ⊗ₜ[ℂ] (Y.proj (r⁻¹ * h) y ⊗ₜ[ℂ] Z.proj (h⁻¹ * a) z) :=
    sum_congr rfl fun h _ => by rw [ydTpTmul, sum_tmul, map_sum]; rfl
   have r : (∑ r : G, (X.proj r x ⊗ₜ[ℂ] (ydTensor Y Z).proj (r⁻¹ * a) (y ⊗ₜ z) :
     TensorProduct ℂ X.toProj.V (TensorProduct ℂ Y.toProj.V Z.toProj.V))) =
     ∑ r : G, ∑ s : G, X.proj r x ⊗ₜ[ℂ] (Y.proj s y ⊗ₜ[ℂ] Z.proj (s⁻¹ * (r⁻¹ * a)) z) :=
    sum_congr rfl fun r _ =>
     let P := TensorProduct.mk ℂ X.toProj.V (TensorProduct ℂ Y.toProj.V Z.toProj.V) (X.proj r x)
     (congrArg P (ydTpTmul Y Z (r⁻¹ * a) y z)).trans (map_sum P _ _)
   refine ((congrArg A (ydTpTmul (ydTensor X Y) Z a (x ⊗ₜ y) z)).trans
    ((map_sum A _ _).trans (l.trans sum_comm))).trans ((sum_congr rfl fun q _ => ?_).trans
    (r.symm.trans (ydTpTmul X (ydTensor Y Z) a x (y ⊗ₜ z)).symm))
   exact (Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun s =>
    show _ = X.proj q x ⊗ₜ[ℂ] (Y.proj (q⁻¹ * (q * s)) y ⊗ₜ[ℂ] Z.proj ((q * s)⁻¹ * a) z) by
     simp [mul_assoc]).symm⟩
private noncomputable def bg2_5 {G : Type} [Group G] [Fintype G] [DecidableEq G] (X : GradedProjRep
 G (fun _ _ => 1)) : bg2_M (ydTensor (ydUnit G) X) X :=
 ⟨(TensorProduct.lid ℂ X.toProj.V).toLinearMap,
  fun g => ext' fun (c : ℂ) x => (map_smul (X.toProj.ρ g) c x).symm,
  fun a => ext' fun (c : ℂ) x => by
   refine ((congrArg (TensorProduct.lid ℂ X.toProj.V)
    (ydTpTmul (ydUnit G) X a c x)).trans (map_sum _ _ _)).trans ?_
   rw [Fintype.sum_eq_single 1 fun h ne => by
    change TensorProduct.lid ℂ _ ((ydUnit G).proj h c ⊗ₜ _) = 0; rw [ydUpApp, if_neg ne, zero_tmul,
    map_zero]]
   change TensorProduct.lid ℂ _ ((ydUnit G).proj 1 c ⊗ₜ X.proj (1⁻¹ * a) x) = X.proj a (c • x)
   simp [ydUpApp]⟩
private noncomputable def bg2_6 {G : Type} [Group G] [Fintype G] [DecidableEq G] (X : GradedProjRep
 G (fun _ _ => 1)) : bg2_M (ydTensor X (ydUnit G)) X :=
 ⟨(TensorProduct.rid ℂ X.toProj.V).toLinearMap,
  fun g => ext' fun x (c : ℂ) => (map_smul (X.toProj.ρ g) c x).symm,
  fun a => ext' fun x (c : ℂ) => by
   refine ((congrArg (TensorProduct.rid ℂ X.toProj.V)
    (ydTpTmul X (ydUnit G) a x c)).trans (map_sum _ _ _)).trans ?_
   rw [Fintype.sum_eq_single a fun h ne => by
    change TensorProduct.rid ℂ _ (_ ⊗ₜ (ydUnit G).proj (h⁻¹ * a) c) = 0; rw [ydUpApp,
    if_neg (inv_mul_eq_one.not.2 ne), tmul_zero, map_zero]]
   change TensorProduct.rid ℂ _ (X.proj a x ⊗ₜ (ydUnit G).proj (a⁻¹ * a) c) = X.proj a (c • x)
   simp [ydUpApp]⟩
private def bg2_i {G : Type} [Group G] [Fintype G] {X Y : GradedProjRep G (fun _ _ => 1)} (e :
 X.toProj.V ≃ₗ[ℂ] Y.toProj.V) (h : bg2_M X Y) (he : h.1 = e.toLinearMap) : bg2_M Y X :=
 ⟨e.symm.toLinearMap, bg2_E e (he ▸ h.2)⟩
private lemma bg2_w {G : Type} [Group G] [Fintype G] (X Y Z : GradedProjRep G (fun _ _ => 1)) :
 (TensorProduct.assoc ℂ Y.toProj.V Z.toProj.V X.toProj.V).toLinearMap ∘ₗ (ydBraid X (ydTensor Y
 Z)).1 ∘ₗ (TensorProduct.assoc ℂ X.toProj.V Y.toProj.V Z.toProj.V).toLinearMap = TensorProduct.map
 .id (ydBraid X Z).1 ∘ₗ (TensorProduct.assoc ℂ Y.toProj.V X.toProj.V Z.toProj.V).toLinearMap ∘ₗ
  TensorProduct.map (ydBraid X Y).1 .id := by
 apply ext_threefold; intro x y z
 let _ := Classical.decEq G
 let A₁ := TensorProduct.assoc ℂ Y.toProj.V Z.toProj.V X.toProj.V
 let F := TensorProduct.map (.id : Y.toProj.V →ₗ[ℂ] _) (ydBraid X Z).1 ∘ₗ
  (TensorProduct.assoc ℂ Y.toProj.V X.toProj.V Z.toProj.V).toLinearMap ∘ₗ
  (TensorProduct.mk ℂ _ Z.toProj.V).flip z
 have l : A₁ ((ydBraid X (ydTensor Y Z)).1 (x ⊗ₜ (y ⊗ₜ z))) =
   ∑ g : G, Y.toProj.ρ g y ⊗ₜ[ℂ] (Z.toProj.ρ g z ⊗ₜ[ℂ] X.proj g x) :=
  (congrArg A₁ (ydBraid_apply X (ydTensor Y Z) x (y ⊗ₜ z))).trans (map_sum A₁ _ _)
 refine l.trans ((sum_congr rfl fun g _ => Eq.symm (congrArg (Y.toProj.ρ g y ⊗ₜ[ℂ] ·)
  ((ydBraid_apply X Z (X.proj g x) z).trans ?_))).trans
  ((congrArg F (ydBraid_apply X Y x y)).trans (map_sum F _ _)).symm)
 rw [Fintype.sum_eq_single g fun h ne => by rw [ydPApp, if_neg ne, tmul_zero], ydPApp, if_pos rfl]
private lemma bg2_r {G : Type} [Group G] [Fintype G] (X Y Z : GradedProjRep G (fun _ _ => 1)) :
 (TensorProduct.assoc ℂ Z.toProj.V X.toProj.V Y.toProj.V).symm.toLinearMap ∘ₗ (ydBraid (ydTensor X
 Y) Z).1 ∘ₗ (TensorProduct.assoc ℂ X.toProj.V Y.toProj.V Z.toProj.V).symm.toLinearMap =
 TensorProduct.map (ydBraid X Z).1 .id ∘ₗ (TensorProduct.assoc ℂ X.toProj.V Z.toProj.V
 Y.toProj.V).symm.toLinearMap ∘ₗ TensorProduct.map .id (ydBraid Y Z).1 := by
 let A := TensorProduct.assoc ℂ X.toProj.V Y.toProj.V Z.toProj.V
 suffices h : ((TensorProduct.assoc ℂ Z.toProj.V X.toProj.V Y.toProj.V).symm.toLinearMap ∘ₗ
   (ydBraid (ydTensor X Y) Z).1 ∘ₗ A.symm.toLinearMap) ∘ₗ A.toLinearMap =
  (TensorProduct.map (ydBraid X Z).1 .id ∘ₗ
   (TensorProduct.assoc ℂ X.toProj.V Z.toProj.V Y.toProj.V).symm.toLinearMap ∘ₗ
   TensorProduct.map .id (ydBraid Y Z).1) ∘ₗ A.toLinearMap from LinearMap.ext fun t => by
  have q := congr($h (A.symm t))
  change (TensorProduct.assoc ℂ Z.toProj.V X.toProj.V Y.toProj.V).symm
   ((ydBraid (ydTensor X Y) Z).1 (A.symm (A (A.symm t)))) =
   TensorProduct.map (ydBraid X Z).1 LinearMap.id
    ((TensorProduct.assoc ℂ X.toProj.V Z.toProj.V Y.toProj.V).symm
     (TensorProduct.map LinearMap.id (ydBraid Y Z).1 (A (A.symm t)))) at q
  rwa [A.apply_symm_apply] at q
 refine ext_threefold fun x y z => ?_
 let A₁ := (TensorProduct.assoc ℂ Z.toProj.V X.toProj.V Y.toProj.V).symm
 let F := TensorProduct.map (ydBraid X Z).1 (.id : Y.toProj.V →ₗ[ℂ] _) ∘ₗ
  (TensorProduct.assoc ℂ X.toProj.V Z.toProj.V Y.toProj.V).symm.toLinearMap ∘ₗ
  TensorProduct.mk ℂ X.toProj.V _ x
 have l : A₁ ((ydBraid (ydTensor X Y) Z).1 ((x ⊗ₜ y) ⊗ₜ z)) =
   ∑ k : G, ∑ g : G, (Z.toProj.ρ k z ⊗ₜ[ℂ] X.proj g x) ⊗ₜ[ℂ] Y.proj (g⁻¹ * k) y :=
  ((congrArg A₁ (ydBraid_apply (ydTensor X Y) Z (x ⊗ₜ y) z)).trans (map_sum A₁ _ _)).trans
   (sum_congr rfl fun k _ => by
    let P := A₁.toLinearMap ∘ₗ TensorProduct.mk ℂ Z.toProj.V _ (Z.toProj.ρ k z)
    exact (congrArg P (ydTpTmul X Y k x y)).trans (map_sum P _ _))
 have r : F ((ydBraid Y Z).1 (y ⊗ₜ z)) =
   ∑ g : G, ∑ h : G, (Z.toProj.ρ (g * h) z ⊗ₜ[ℂ] X.proj g x) ⊗ₜ[ℂ] Y.proj h y :=
  ((congrArg F (ydBraid_apply Y Z y z)).trans (map_sum F _ _)).trans
   ((sum_congr rfl fun h _ => by
    let P := (TensorProduct.mk ℂ (TensorProduct ℂ Z.toProj.V X.toProj.V) Y.toProj.V).flip
     (Y.proj h y)
    exact ((congrArg P (ydBraid_apply X Z x (Z.toProj.ρ h z))).trans (map_sum P _ _)).trans
     (sum_congr rfl fun g _ => congrArg (fun t => ((t ⊗ₜ[ℂ] X.proj g x) ⊗ₜ[ℂ] Y.proj h y :
      TensorProduct ℂ (TensorProduct ℂ Z.toProj.V X.toProj.V) Y.toProj.V))
      (bg2_7 Z g h z))).trans sum_comm)
 exact l.trans (sum_comm.trans ((sum_congr rfl fun g _ =>
  (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h =>
   show _ = (Z.toProj.ρ (g * h) z ⊗ₜ[ℂ] X.proj g x) ⊗ₜ[ℂ] Y.proj (g⁻¹ * (g * h)) y by
    rw [inv_mul_cancel_left]).symm).trans r.symm))
private lemma bg2_e {G : Type} [Group G] [Fintype G] (S : GradedProjRep G (fun _ _ => 1)) (hS :
 S.IsIrreducible) : @finrank ℂ (bg2_M S S) _ (ydMorAddCommGroup S S).toAddCommMonoid (ydMorModule S
 S) = 1 := by
 let b := finBasis ℂ S.toProj.V; let i : Fin _ := ⟨0, hS.1⟩
 let e : ℂ ≃ₗ[ℂ] bg2_M S S :=
  { toFun c := ⟨c • .id, fun _ => by simp [smul_comp, comp_smul],
     fun _ => by simp [smul_comp, comp_smul]⟩
    invFun f := b.coord i (f.1 (b i))
    map_add' a d := Subtype.ext (add_smul a d _)
    map_smul' a d := Subtype.ext (mul_smul a d _)
    left_inv c := by simp
    right_inv f := Subtype.ext (by
     obtain ⟨c, hc⟩ := (gprSchur (ntcOne G) S hS.1).1 hS f.1 f.2.1 f.2.2
     change b.coord i (f.1 (b i)) • LinearMap.id = f.1; rw [hc]; congr 1; simp) }
 rw [← e.finrank_eq, finrank_self]
private def YDOk {G : Type} [Group G] [Fintype G] (b : Bool) (X : GradedProjRep G (fun _ _ => 1)) :
 Prop := b = true → X.proj 1 = LinearMap.id
private noncomputable def bg2_x (G : Type) [Group G] [Fintype G] : Type :=
 (bg2_f G (ntcOne G)).choose
private noncomputable instance ydGIdxFin (G : Type) [Group G] [Fintype G] : Fintype (bg2_x G) :=
 (bg2_f G (ntcOne G)).choose_spec.choose
private noncomputable def bg2_g (G : Type) [Group G] [Fintype G] : bg2_x G → GradedProjRep G
 (fun _ _ => 1) :=
 (bg2_f G (ntcOne G)).choose_spec.choose_spec.choose
private lemma ydMor_sum_val {G ι : Type} [Group G] [Fintype G] {X Y : GradedProjRep G (fun _ _ =>
 1)} (s : Finset ι) (F : ι → bg2_M X Y) : (@Finset.sum ι (bg2_M X Y) (ydMorAddCommGroup X
 Y).toAddCommMonoid s F).1 = ∑ k ∈ s, (F k).1 := by
 let _ := Classical.decEq ι
 induction s using Finset.induction_on with
 | empty => rfl
 | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; rfl
private lemma bg2_0 {G : Type} [Group G] [Fintype G] {S T : GradedProjRep G (fun _ _ => 1)}
 (hS : S.IsIrreducible) (hT : T.IsIrreducible) (ne : ¬ bg2_G S T) : Subsingleton (bg2_M S T) :=
 ⟨fun f g => by
  have z (k : bg2_M S T) : k.1 = 0 := by_contra fun hk =>
   ne ⟨.ofBijective k.1 (bg2_h hS hT hk k.2), k.2⟩
  exact Subtype.ext ((z f).trans (z g).symm)⟩
private lemma bg2_b {G : Type} [Group G] [Fintype G] {X₁ X₂ Y₁ Y₂ : GradedProjRep G (fun _ _ => 1)}
 (f : bg2_M X₁ X₂) (g : bg2_M Y₁ Y₂) :
 (ydBraid X₂ Y₂).1 ∘ₗ TensorProduct.map f.1 g.1 = TensorProduct.map g.1 f.1 ∘ₗ (ydBraid X₁ Y₁).1 :=
 TensorProduct.ext' fun x y => by
  let M := TensorProduct.map g.1 f.1
  exact (ydBraid_apply X₂ Y₂ (f.1 x) (g.1 y)).trans ((sum_congr rfl fun h _ =>
   congrArg₂ _ (bg2_k (g.2.1 h) y).symm (bg2_k (f.2.2 h) x).symm).trans
   ((congrArg M (ydBraid_apply X₁ Y₁ x y)).trans (map_sum M _ _)).symm)
private lemma bg2_J (G : Type) [Group G] [Fintype G] : (∀ i, (bg2_g G i).IsIrreducible) ∧
 (∀ i j, i ≠ j → ¬ bg2_G (bg2_g G i) (bg2_g G j)) ∧
 ∀ T : GradedProjRep G (fun _ _ => 1), T.IsIrreducible → ∃ i, bg2_G (bg2_g G i) T :=
 (bg2_f G (ntcOne G)).choose_spec.choose_spec.choose_spec
private lemma bg2_l {G : Type} [Group G] [Fintype G] (b : Bool)
 (X : {X : GradedProjRep G (fun _ _ => 1) // YDOk b X}) :
 ∃ (m : ℕ) (idx : Fin m → {i : bg2_x G // YDOk b (bg2_g G i)})
 (inj : ∀ k, bg2_M (bg2_g G (idx k).1) X.1) (pr : ∀ k, bg2_M X.1 (bg2_g G (idx k).1)),
 (∀ k, (pr k).1 ∘ₗ (inj k).1 = .id) ∧ (∀ j k, j ≠ k → (pr k).1 ∘ₗ (inj j).1 = 0) ∧
 (∑ k, (inj k).1 ∘ₗ (pr k).1) = .id := by
 obtain ⟨m, T, inj, pr, hTI, hi, hp, hpi, ho, htot⟩ := bg2_c (ntcOne G) X.1
 have ok (k) : ∃ i : {i // YDOk b (bg2_g G i)}, bg2_G (bg2_g G i.1) (T k) := by
  obtain ⟨i, e, hI⟩ := (bg2_J G).2.2 (T k) (hTI k)
  refine ⟨⟨i, fun h => LinearMap.ext fun v => e.injective ?_⟩, e, hI⟩
  have q := congrArg (pr k) ((congrArg (inj k) (bg2_k (hI.2 1) v)).trans (bg2_k ((hi k).2 1) _))
  simpa [bg2_k (hpi k), X.2 h] using q
 choose idx hidx using ok; choose eI heI using hidx
 exact ⟨m, idx, fun k => ⟨inj k ∘ₗ (eI k).toLinearMap, bg2_C (heI k) (hi k)⟩,
  fun k => ⟨(eI k).symm.toLinearMap ∘ₗ pr k, bg2_C (hp k) (bg2_E (eI k) (heI k))⟩,
  fun k => LinearMap.ext fun v => by simp [bg2_k (hpi k)],
  fun j k ne => LinearMap.ext fun v => by simp [bg2_k (ho j k ne)],
  (sum_congr rfl fun k _ =>
   LinearMap.ext fun v => congrArg (inj k) ((eI k).apply_symm_apply _)).trans htot⟩
private lemma bg2_A (A B C D : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
 [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] :
 TensorProduct.map .id (TensorProduct.assoc ℂ B C D).toLinearMap ∘ₗ
  (TensorProduct.assoc ℂ A (TensorProduct ℂ B C) D).toLinearMap ∘ₗ
  TensorProduct.map (TensorProduct.assoc ℂ A B C).toLinearMap .id =
 (TensorProduct.assoc ℂ A B (TensorProduct ℂ C D)).toLinearMap ∘ₗ
  (TensorProduct.assoc ℂ (TensorProduct ℂ A B) C D).toLinearMap :=
 TensorProduct.ext' fun t _ => TensorProduct.induction_on t (by rw [zero_tmul, map_zero, map_zero])
  (fun s _ => TensorProduct.induction_on s (by rw [zero_tmul, zero_tmul, map_zero, map_zero])
   (fun _ _ => rfl) fun _ _ a b => by rw [add_tmul, add_tmul, map_add, map_add, a, b])
  fun _ _ a b => by rw [add_tmul, map_add, map_add, a, b]
private lemma bg2_B {G : Type} [Group G] [Fintype G] {X₁ X₂ Y₁ Y₂ : GradedProjRep G (fun _ _ => 1)}
 (f : bg2_M X₁ X₂) (g : bg2_M Y₁ Y₂) :
 bg2_I (ydTensor X₁ Y₁) (ydTensor X₂ Y₂) (TensorProduct.map f.1 g.1) :=
 ⟨fun k => by change TensorProduct.map f.1 g.1 ∘ₗ TensorProduct.map _ _ =
   TensorProduct.map _ _ ∘ₗ _; simp only [← map_comp, f.2.1, g.2.1],
  fun a => by
   change TensorProduct.map f.1 g.1 ∘ₗ ∑ h, TensorProduct.map _ _ =
    (∑ h, TensorProduct.map _ _) ∘ₗ TensorProduct.map f.1 g.1
   rw [lm_comp_sum, lm_sum_comp]; simp only [← map_comp, f.2.2, g.2.2]⟩
private lemma bg2_D {G : Type} [Group G] [Fintype G] {b : Bool}
 {X Y : GradedProjRep G (fun _ _ => 1)} (hX : YDOk b X) (hY : YDOk b Y) :
 YDOk b (ydTensor X Y) := fun h => TensorProduct.ext' fun x y => by
 let _ := Classical.decEq G
 change (ydTensor X Y).proj 1 (x ⊗ₜ y) = x ⊗ₜ y
 rw [ydTpTmul, Fintype.sum_eq_single 1 fun a ne => by rw [← comp_id (X.proj a), ← hX h,
  X.proj_orth a 1 ne, LinearMap.zero_apply, zero_tmul], hX h, inv_one, mul_one, hY h]; rfl
private lemma bg2_H {G : Type} [Group G] [Fintype G] {b : Bool}
 {X : GradedProjRep G (fun _ _ => 1)} (hX : YDOk b X) : YDOk b (bg2_d X) := fun h =>
 LinearMap.ext fun (α : Dual ℂ X.toProj.V) => LinearMap.ext fun v =>
  show α (X.proj 1⁻¹ v) = α v by rw [inv_one, hX h]; rfl
private lemma bg2_F (G : Type) [Group G] [Fintype G] : @finrank ℂ (bg2_M (ydUnit G) (ydUnit G)) _
 (ydMorAddCommGroup _ _).toAddCommMonoid (ydMorModule _ _) = 1 :=
 bg2_e (ydUnit G) ⟨by change 0 < finrank ℂ ℂ; simp,
  fun W _ _ => or_iff_not_imp_left.2 fun h => Submodule.eq_top_of_finrank_eq
   (le_antisymm (Submodule.finrank_le W) (by
    have _ := Submodule.nontrivial_iff_ne_bot.2 h
    change finrank ℂ ℂ ≤ _; rw [finrank_self]; exact finrank_pos))⟩
private noncomputable def buildYDCat (G : Type) [Group G] [Fintype G] (gradeOneOnly : Bool) :
 BraidedFusionCat :=
 let _ : DecidableEq G := Classical.decEq G
 let _ : DecidablePred (fun i : bg2_x G => YDOk gradeOneOnly (bg2_g G i)) :=
  Classical.decPred _
 { Obj := {X : GradedProjRep G (fun _ _ => 1) // YDOk gradeOneOnly X}
   Hom X Y := bg2_M X.1 Y.1, homAddCommGroup X Y := ydMorAddCommGroup X.1 Y.1
   homModule X Y := ydMorModule X.1 Y.1, homFiniteDimensional X Y := ydMorFD X.1 Y.1
   id _ := ⟨.id, fun _ => rfl, fun _ => rfl⟩, comp f g := ⟨g.1 ∘ₗ f.1, bg2_C f.2 g.2⟩
   id_comp _ := Subtype.ext rfl, comp_id _ := Subtype.ext rfl, comp_assoc _ _ _ := Subtype.ext rfl
   comp_add_left _ _ _ := Subtype.ext (comp_add ..)
   comp_add_right _ _ _ := Subtype.ext (add_comp ..)
   comp_smul_left _ _ _ := Subtype.ext (comp_smul ..)
   comp_smul_right _ _ _ := Subtype.ext (smul_comp ..)
   tensor X Y := ⟨ydTensor X.1 Y.1, bg2_D X.2 Y.2⟩
   tensorHom f g := ⟨TensorProduct.map f.1 g.1, bg2_B f g⟩
   tensor_id _ _ := Subtype.ext TensorProduct.map_id
   tensor_comp _ _ _ _ := Subtype.ext (map_comp ..)
   tensor_add_left _ _ _ := Subtype.ext (map_add_left ..)
   tensor_add_right _ _ _ := Subtype.ext (map_add_right ..)
   tensor_smul_left _ _ _ := Subtype.ext (map_smul_left ..)
   tensor_smul_right _ _ _ := Subtype.ext (map_smul_right ..)
   unit := ⟨ydUnit G, fun _ => LinearMap.ext fun (c : ℂ) => (ydUpApp 1 c).trans (if_pos rfl)⟩
   assoc X Y Z := bg2_a X.1 Y.1 Z.1
   assocInv X Y Z := bg2_i (TensorProduct.assoc ℂ _ _ _) (bg2_a X.1 Y.1 Z.1) rfl
   assoc_inv _ _ _ := Subtype.ext (LinearMap.ext (LinearEquiv.symm_apply_apply _))
   inv_assoc X Y Z := Subtype.ext (LinearMap.ext
    (TensorProduct.assoc ℂ X.1.toProj.V Y.1.toProj.V Z.1.toProj.V).apply_symm_apply)
   assoc_natural _ _ _ := Subtype.ext (by apply ext_threefold; intro _ _ _; rfl)
   leftUnitor X := bg2_5 X.1, leftUnitorInv X := bg2_i (TensorProduct.lid ℂ _) (bg2_5 X.1) rfl
   leftUnitor_inv _ := Subtype.ext (LinearMap.ext (LinearEquiv.symm_apply_apply _))
   inv_leftUnitor X := Subtype.ext (LinearMap.ext
    (TensorProduct.lid ℂ X.1.toProj.V).apply_symm_apply)
   leftUnitor_natural f := Subtype.ext (ext' fun (c : ℂ) x => (f.1.map_smul c x).symm)
   rightUnitor X := bg2_6 X.1
   rightUnitorInv X := bg2_i (TensorProduct.rid ℂ _) (bg2_6 X.1) rfl
   rightUnitor_inv _ := Subtype.ext (LinearMap.ext (LinearEquiv.symm_apply_apply _))
   inv_rightUnitor X := Subtype.ext (LinearMap.ext
    (TensorProduct.rid ℂ X.1.toProj.V).apply_symm_apply)
   rightUnitor_natural f := Subtype.ext (ext' fun x (c : ℂ) => (f.1.map_smul c x).symm)
   pentagon W X Y Z := Subtype.ext (bg2_A W.1.toProj.V X.1.toProj.V Y.1.toProj.V Z.1.toProj.V)
   triangle _ _ := Subtype.ext (ext_threefold fun x (c : ℂ) y => (smul_tmul c x y).symm)
   leftDual X := ⟨bg2_d X.1, bg2_H X.2⟩, lev X := bg2_1 X.1, lcoev X := bg2_3 X.1
   lzigzag_left X := Subtype.ext (LinearMap.ext (bg2_9 X.1).1)
   lzigzag_right X := Subtype.ext (LinearMap.ext fun α => LinearMap.ext ((bg2_9 X.1).2.1 α))
   rightDual X := ⟨bg2_d X.1, bg2_H X.2⟩, rev X := bg2_2 X.1, rcoev X := bg2_4 X.1
   rzigzag_left X := Subtype.ext (LinearMap.ext (bg2_9 X.1).2.2.1)
   rzigzag_right X := Subtype.ext (LinearMap.ext fun α => LinearMap.ext ((bg2_9 X.1).2.2.2 α))
   zero := ⟨bg2_z G, fun _ => LinearMap.ext fun _ => PUnit.ext ..⟩
   zero_initial _ := ⟨fun f g => Subtype.ext (LinearMap.ext fun x => by
    cases x; exact (map_zero f.1).trans (map_zero g.1).symm)⟩
   zero_terminal _ := ⟨fun _ _ => Subtype.ext (LinearMap.ext fun _ => PUnit.ext ..)⟩
   biproduct X Y := ⟨bg2_p X.1 Y.1, fun h => LinearMap.ext fun p =>
    Prod.ext congr($(X.2 h) p.1) congr($(Y.2 h) p.2)⟩
   inl X Y := ⟨LinearMap.inl ℂ X.1.toProj.V Y.1.toProj.V,
    fun g => LinearMap.ext fun _ => Prod.ext rfl (map_zero (Y.1.toProj.ρ g)).symm,
    fun a => LinearMap.ext fun _ => Prod.ext rfl (map_zero (Y.1.proj a)).symm⟩
   inr X Y := ⟨LinearMap.inr ℂ X.1.toProj.V Y.1.toProj.V,
    fun g => LinearMap.ext fun _ => Prod.ext (map_zero (X.1.toProj.ρ g)).symm rfl,
    fun a => LinearMap.ext fun _ => Prod.ext (map_zero (X.1.proj a)).symm rfl⟩
   fst X Y := ⟨LinearMap.fst ℂ X.1.toProj.V Y.1.toProj.V, fun _ => rfl, fun _ => rfl⟩
   snd X Y := ⟨LinearMap.snd ℂ X.1.toProj.V Y.1.toProj.V, fun _ => rfl, fun _ => rfl⟩
   inl_fst _ _ := Subtype.ext rfl, inr_snd _ _ := Subtype.ext rfl, inl_snd _ _ := Subtype.ext rfl
   inr_fst _ _ := Subtype.ext rfl
   biproduct_total _ _ := Subtype.ext (LinearMap.ext fun _ => Prod.ext (add_zero _) (zero_add _))
   SimpleIdx := {i : bg2_x G // YDOk gradeOneOnly (bg2_g G i)}, simpleFintype := inferInstance
   simple i := ⟨bg2_g G i.1, i.2⟩, simple_end_finrank i := bg2_e _ ((bg2_J G).1 i.1)
   simple_hom_subsingleton i j ne := bg2_0 ((bg2_J G).1 i.1) ((bg2_J G).1 j.1)
    ((bg2_J G).2.1 i.1 j.1 (Subtype.val_injective.ne ne))
   semisimple X := let ⟨m, idx, inj, pr, h1, h2, h3⟩ := bg2_l gradeOneOnly X
    ⟨m, idx, inj, pr, fun k => Subtype.ext (h1 k), fun j k ne => Subtype.ext (h2 j k ne),
     Subtype.ext ((ydMor_sum_val univ _).trans h3)⟩
   unit_simple := bg2_F G
   braid X Y := ydBraid X.1 Y.1, braidInv X Y := ydBraidInv X.1 Y.1
   braid_inv X Y := Subtype.ext (bg2_v X.1 Y.1).1
   inv_braid X Y := Subtype.ext (bg2_v X.1 Y.1).2
   braid_natural f g := Subtype.ext (bg2_b f g)
   hexagon_forward X Y Z := Subtype.ext (bg2_w X.1 Y.1 Z.1)
   hexagon_reverse X Y Z := Subtype.ext (bg2_r X.1 Y.1 Z.1) }
end
section
open LinearMap TensorProduct Finset Module Module.Dual
open Function (Bijective Injective)
open Module.Basis (coord_apply repr_self)
open Finsupp (single_eq_same single_eq_of_ne)
open TensorProduct (mk assoc lid rid lid_tmul mk_apply)
private lemma bg3_ss {α M : Type} [Fintype α] [AddCommMonoid M] (a : α) {f : α → M}
 (h : ∀ b, b ≠ a → f b = 0) : ∑ x, f x = f a := sum_eq_single_of_mem a (mem_univ _) fun b _ => h b
private lemma bg3_sx {α : Type} {p : α → Prop} {x y : Subtype p} (h : x.1 = y.1) : x = y :=
 Subtype.ext h
private lemma bg3_lx {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {f g :
 U →ₗ[ℂ] W} (h : ∀ x, f x = g x) : f = g := LinearMap.ext h
private lemma bg3_ic {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] {f : U
 →ₗ[ℂ] W} {g : W →ₗ[ℂ] U} (hl : g ∘ₗ f = .id) (hr : f ∘ₗ g = .id) {p : U →ₗ[ℂ] U} {q : W →ₗ[ℂ] W} (h
 : f ∘ₗ p = q ∘ₗ f) : g ∘ₗ q = p ∘ₗ g := bg3_lx fun w =>
 (congrArg g ((congrArg q congr($hr w)).symm.trans congr($h (g w)).symm)).trans congr($hl _)
private def bg3_ci {G : Type} [Group G] [Fintype G] {b : Bool} {X Y : (buildYDCat G b).Obj} (f :
 X.1.toProj.V →ₗ[ℂ] Y.1.toProj.V) (g : Y.1.toProj.V →ₗ[ℂ] X.1.toProj.V) (hl : g ∘ₗ f = .id) (hr : f
 ∘ₗ g = .id) (hG : ∀ k, f ∘ₗ X.1.toProj.ρ k = Y.1.toProj.ρ k ∘ₗ f) (hP : ∀ a, f ∘ₗ X.1.proj a =
 Y.1.proj a ∘ₗ f) : (buildYDCat G b).Iso X Y :=
 ⟨⟨f, hG, hP⟩, ⟨g, fun k => bg3_ic hl hr (hG k), fun a => bg3_ic hl hr (hP a)⟩, bg3_sx hl, bg3_sx
  hr⟩
private noncomputable def bg3_pr {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module
 ℂ W] (w : W) : (U ⊗[ℂ] Dual ℂ W) →ₗ[ℂ] U :=
 lift ⟨⟨fun s => ⟨⟨fun z1 => z1 w • s, fun a d => add_smul (a w) (d w) s⟩, fun c a => mul_smul c (a
   w) s⟩, fun _ _ => bg3_lx fun _ => smul_add _ _ _⟩,
  fun _ _ => bg3_lx fun _ => smul_comm _ _ _⟩
private lemma bg3_eR {A B C D : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
 [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] {f g : (A ⊗[ℂ] (B ⊗[ℂ] C)) →ₗ[ℂ] D} (h
 : ∀ a b c, f (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = g (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) : f = g :=
 ext' fun a z => congr($(ext' (g := f ∘ₗ mk ℂ A _ a) (h := g ∘ₗ mk ℂ A _ a) (h a)) z)
private lemma bg3_eM {A B C D E : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
 [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E] {f g :
 ((A ⊗[ℂ] (B ⊗[ℂ] C)) ⊗[ℂ] D) →ₗ[ℂ] E} (h : ∀ a b c d, f ((a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) ⊗ₜ[ℂ] d) = g ((a
 ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) ⊗ₜ[ℂ] d)) : f = g :=
 ext_threefold fun a z d => congr($(ext' (g := f ∘ₗ ((mk ℂ _ D).flip d ∘ₗ mk ℂ A _ a)) (h := g ∘ₗ
  ((mk ℂ _ D).flip d ∘ₗ mk ℂ A _ a)) fun b c => h a b c d) z)
private lemma bg3_p1 {G : Type} [Group G] [Fintype G] [DecidableEq G] {β : G → G → ℂ} {S :
 GradedProjRep G β} (h : S.proj 1 = .id) (a : G) : S.proj a = if a = 1 then .id else 0 := by
 split_ifs with b
 · exact b ▸ h
 · rw [← comp_id (S.proj a), ← h, S.proj_orth a 1 b]
private lemma bg3_g0 {G U W : Type} [Group G] [DecidableEq G] [AddCommGroup U] [Module ℂ U]
 [AddCommGroup W] [Module ℂ W] (f : U →ₗ[ℂ] W) {p : G → U →ₗ[ℂ] U} {q : G → W →ₗ[ℂ] W} (hp : ∀ a, p
 a = if a = 1 then .id else 0) (hq : ∀ a, q a = if a = 1 then .id else 0) (a : G) : f ∘ₗ p a = q a
 ∘ₗ f := by
 rw [hp, hq]; split_ifs
 · rfl
 · exact (comp_zero _).trans (zero_comp _).symm
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
private lemma bg3_ps (S : GradedProjRep G β) (v : S.toProj.V) : ∑ x : G, S.proj x v = v := by
 simpa only [LinearMap.sum_apply, id_apply] using congr($S.proj_sum v)
private lemma bg3_tR [DecidableEq G] (X Y : GradedProjRep G (fun _ _ => 1)) (hY : ∀ c, Y.proj c = if
 c = 1 then .id else 0) (a : G) (x : X.toProj.V) (y : Y.toProj.V) : (ydTensor X Y).proj a (x ⊗ₜ[ℂ]
 y) = X.proj a x ⊗ₜ[ℂ] y := by
 rw [ydTpTmul, bg3_ss a fun g hg => ?_, hY, inv_mul_cancel, if_pos rfl, id_apply]
 rw [hY, if_neg fun e => hg (eq_of_inv_mul_eq_one e), LinearMap.zero_apply, tmul_zero]
private lemma bg3_tr {U : Type} [AddCommGroup U] [Module ℂ U] (qg qd : Dual ℂ U) (v : U) : transpose
 (rankOne qg v) qd = qd v • qg :=
 bg3_lx fun w => (qd.map_smul (qg w) v).trans (mul_comm _ _)
private lemma bg3_ri {b : Bool} {A : AlgObj (buildYDCat G b)} {M1 N1 M2 N2 : RightMod A} (i1 :
 RightModIso M1 N1) (i2 : RightModIso M2 N2) {a₁ : RightModHom M1 M2} {a₂ : RightModHom N1 N2} (h :
 i1.inv.comp a₁ = a₂.comp i2.inv) : a₁.comp i2.hom = i1.hom.comp a₂ :=
 by
 rw [← RightModHom.id_comp (a₁.comp _), ← i1.hom_comp_inv, RightModHom.comp_assoc, ←
  RightModHom.comp_assoc i1.inv, h, RightModHom.comp_assoc, i2.inv_comp_hom, RightModHom.comp_id]
private lemma bg3_rx {b : Bool} {A : AlgObj (buildYDCat G b)} {M N : RightMod A} {f g : RightModHom
 M N} (h : f.hom.1 = g.hom.1) : f = g :=
 RightModHom.ext (bg3_sx h)
private lemma bg3_uP [DecidableEq G] (a : G) : (ydUnit G).proj a = if a = 1 then .id else 0 :=
 bg3_lx fun c => (ydUpApp a c).trans (by by_cases h : a = 1 <;> simp only [h, ↓reduceIte]
  <;> rfl)
private lemma bg3_db (X Y : GradedProjRep G (fun _ _ => 1)) (x : X.toProj.V) (y : Y.toProj.V) :
 (ydBraid Y X).1 ((ydBraid X Y).1 (x ⊗ₜ[ℂ] y)) = ∑ g : G, ∑ h : G, X.toProj.ρ h (X.proj g x) ⊗ₜ[ℂ]
 Y.proj h (Y.toProj.ρ g y) :=
 (congrArg (ydBraid Y X).1 (ydBraid_apply X Y x y)).trans <|
  (map_sum (ydBraid Y X).1 _ _).trans <| sum_congr rfl fun _ _ => ydBraid_apply Y X _ _
end
private lemma bg3_sy (G : Type) [Group G] [Fintype G] : (buildYDCat G true).IsSymmetric :=
 fun X Y => bg3_sx <| ext' fun x y => (bg3_db X.1 Y.1 x y).trans <| by
  classical
  rw [bg3_ss 1 fun g hg => by simp only [bg3_p1 (X.2 rfl) g, if_neg hg,
   LinearMap.zero_apply, map_zero, zero_tmul, sum_const_zero], X.2 rfl, Y.1.toProj.map_one,
    bg3_ss 1 fun h hh => by simp only [bg3_p1 (Y.2 rfl) h, if_neg hh,
     LinearMap.zero_apply, tmul_zero], Y.2 rfl, X.1.toProj.map_one]; rfl
private lemma ydNondeg (G : Type) [Group G] [Fintype G] : (buildYDCat G false).IsNondegenerate := by
 classical
 intro X htr
 let ev : G → (X.1.toProj.V ⊗[ℂ] (G → ℂ)) →ₗ[ℂ] X.1.toProj.V := fun k => (rid ℂ _).toLinearMap ∘ₗ
  TensorProduct.map .id (LinearMap.proj k)
 let Rr := twReg G (ntcOne G); let Yr : (buildYDCat G false).Obj := ⟨prToGr Rr, Bool.noConfusion⟩
 have q : ∀ g : G, g ≠ 1 → X.1.proj g = 0 := fun g q => bg3_lx fun x => by
  let l : G → ℂ := fun a => if a = 1 then 1 else 0
  have p : _ = X.1.proj g x ⊗ₜ[ℂ] l := (bg3_db X.1 Yr.1 (X.1.proj g x) l).symm.trans
   congr(($(htr Yr)).1 (X.1.proj g x ⊗ₜ l))
  rw [bg3_ss g fun a o => by simp only [ydPApp, if_neg o, map_zero,
   zero_tmul, sum_const_zero], ydPApp, if_pos rfl, bg3_ss 1 fun a o =>
    by change _ ⊗ₜ[ℂ] (if a = 1 then .id else (0 : (G → ℂ) →ₗ[ℂ] _)) _ = 0; rw [if_neg o]; exact
     tmul_zero _ _, X.1.toProj.map_one, id_apply, show Yr.1.proj 1 (Yr.1.toProj.ρ g l) = Rr.ρ g l
      by dsimp only [Yr, prToGr]; rw [if_pos rfl]; rfl]
   at p
  have n : (Rr.ρ g l 1) • X.1.proj g x = l 1 • X.1.proj g x := congrArg (ev 1) p
  have hδ : Rr.ρ g l 1 = 0 := by
   change (1 : ℂ) * l (g⁻¹ * 1) = 0; simp only [l, one_mul, mul_one, inv_eq_one, if_neg q]
  rw [hδ, show l 1 = 1 from if_pos rfl, zero_smul, one_smul] at n; exact n.symm
 have hp1 : X.1.proj 1 = .id := by
  rw [← X.1.proj_sum, bg3_ss 1 fun g => q g]
 let pC : G → (G → ℂ) →ₗ[ℂ] G → ℂ := fun a => ⟨⟨fun f b => if b = a then f b else 0, fun _ _ =>
  funext fun b => by
    by_cases h : b = a <;> simp only [h, ↓reduceIte, Pi.add_apply, add_zero]⟩,
   fun _ _ => funext fun b => by
    by_cases h : b = a <;> simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
     mul_zero]⟩
 let Yc : (buildYDCat G false).Obj :=
  ⟨{ toProj := ⟨G → ℂ, inferInstance, inferInstance, inferInstance,
      fun k => ⟨⟨fun f a => f (k⁻¹ * a * k), fun _ _ => rfl⟩, fun _ _ => rfl⟩, bg3_lx fun f =>
      funext fun a => by
       simp only [coe_mk, AddHom.coe_mk, inv_one, one_mul, mul_one, id_apply],
      fun k m => bg3_lx fun f => funext fun a => (congrArg f (by group)).trans (one_mul _).symm⟩
     proj := pC
     proj_idem := fun a => bg3_lx fun f => funext fun b => by
      dsimp only [pC, comp_apply, coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
     proj_orth := fun a d h => bg3_lx fun f => funext fun b => by
      dsimp only [pC, comp_apply, coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      split_ifs with r n; · exact (h (r ▸ n)).elim
      all_goals rfl
     proj_sum := bg3_lx fun f => funext fun b => by
      simp only [pC, LinearMap.sum_apply, Finset.sum_apply, coe_mk, AddHom.coe_mk, sum_ite_eq,
       mem_univ, ↓reduceIte, id_apply]
     proj_conj := fun k a f => funext fun b => by
      dsimp only [pC, coe_mk, AddHom.coe_mk]
      have e : k⁻¹ * b * k = a ↔ b = k * a * k⁻¹ :=
       ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩
      simp only [e] }, Bool.noConfusion⟩
 have o : ∀ k x, X.1.toProj.ρ k x = x := fun k x => by
  let l : G → ℂ := fun b => if b = k then 1 else 0
  have p : _ = x ⊗ₜ[ℂ] l := (bg3_db X.1 Yc.1 x l).symm.trans congr(($(htr Yc)).1 (x ⊗ₜ l))
  rw [bg3_ss 1 fun a o => by simp only [q a o, LinearMap.zero_apply,
   map_zero, zero_tmul, sum_const_zero], hp1, Yc.1.toProj.map_one, id_apply, id_apply,
    bg3_ss k fun a o => by rw [show pC a l = 0 from funext fun b =>
     by dsimp only [pC, l, coe_mk, AddHom.coe_mk]; split_ifs with r n
        · exact (o (r ▸ n)).elim
        all_goals rfl, tmul_zero], show pC k l = l from funext fun b => by
     dsimp only [pC, l, coe_mk, AddHom.coe_mk]; split_ifs <;> rfl] at p
  have n : l k • X.1.toProj.ρ k x = l k • x := congrArg (ev k) p
  rwa [show l k = 1 from if_pos rfl, one_smul, one_smul] at n
 have hXp := bg3_p1 hp1
 let b := finBasis ℂ X.1.toProj.V
 exact ⟨finrank ℂ X.1.toProj.V, fun i => ⟨smulRight (.id : ℂ →ₗ[ℂ] ℂ) (b i), fun k => bg3_lx fun (c
  : ℂ) =>
    ((map_smul _ c (b i)).trans (congrArg (c • ·) (o k (b i)))).symm,
   bg3_g0 _ (bg3_uP (G := G)) hXp⟩,
  fun i => ⟨b.coord i, fun k => bg3_lx fun x => congrArg (b.coord i) (o k x),
   bg3_g0 _ hXp (bg3_uP (G := G))⟩, fun i => bg3_sx <| bg3_lx fun (c : ℂ) => by
   change b.coord i (c • b i) = c
   simp only [map_smul, coord_apply, repr_self, single_eq_same, smul_eq_mul,
    mul_one], fun i j hij => bg3_sx <| bg3_lx fun (c : ℂ) => by
   change b.coord j (c • b i) = 0
   simp only [map_smul, coord_apply, repr_self, single_eq_of_ne hij.symm, smul_eq_mul, mul_zero],
  bg3_sx <| bg3_lx fun x => congr($(ydMor_sum_val univ _) x).trans <|
   (LinearMap.sum_apply univ _ x).trans (b.sum_repr x)⟩
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
private lemma ydNotSym (hG : ∃ g : G, g ≠ 1) (hsym : (buildYDCat G false).IsSymmetric) : False := by
 classical
 rcases hG with ⟨g, hg⟩
 let X : (buildYDCat G false).Obj := ⟨prToGr (twReg G (ntcOne G)), Bool.noConfusion⟩
 rcases ydNondeg G X (hsym X) with ⟨n, inj, pr, _, _, ht⟩
 let b : G → ℂ := fun a => if a = 1 then 1 else 0
 have e : ∑ i : Fin n, (inj i).1 ((pr i).1 b) = b := (LinearMap.sum_apply univ _ b).symm.trans
  congr($((ydMor_sum_val univ _).symm.trans congr(($ht).1)) b)
 have hf : X.1.toProj.ρ g b = b := by
  conv_lhs => rw [← e, map_sum]
  exact (sum_congr rfl fun i _ => congr($((inj i).2.1 g) ((pr i).1 b)).symm).trans e
 have h0 : (1 : ℂ) * b (g⁻¹ * 1) = b 1 := congr_fun hf 1
 simp only [b, one_mul, mul_one, inv_eq_one, if_neg hg, ↓reduceIte, zero_ne_one] at h0
private noncomputable def bg3_ge (hβ : IsNormTwoCocycle β) (S : GradedProjRep G β) : GradedProjRep G
 (fun _ _ => 1) where
 toProj := ⟨S.toProj.V →ₗ[ℂ] S.toProj.V, inferInstance, inferInstance, inferInstance, fun g => ⟨⟨fun
  f => S.toProj.ρ g ∘ₗ (f ∘ₗ S.toProj.ρInv g),
   fun _ _ => by simp only [add_comp, comp_add]⟩,
   fun _ _ => by simp only [smul_comp, comp_smul, RingHom.id_apply]⟩,
  bg3_lx fun f => bg3_lx fun v => by
   simp only [coe_mk, AddHom.coe_mk, comp_apply, ProjRep.ρInv, inv_one, (hβ.2.1 1).1, one_smul,
    S.toProj.map_one, id_apply], fun g h => bg3_lx fun f => bg3_lx fun v => by
   simp only [comp_apply, coe_mk, AddHom.coe_mk, one_smul, ← comp_apply (S.toProj.ρ g), ← comp_apply
    (S.toProj.ρInv h), S.toProj.map_mul, S.toProj.ρInv_mul hβ, LinearMap.smul_apply, map_smul,
    smul_smul, inv_mul_cancel₀ (hβ.1 g h)]⟩
 proj := fun a => ⟨⟨fun f => ∑ x : G, S.proj (a * x) ∘ₗ (f ∘ₗ S.proj x),
  fun _ _ => by simp only [add_comp, comp_add, sum_add_distrib]⟩,
  fun _ _ => by simp only [smul_comp, comp_smul, smul_sum, RingHom.id_apply]⟩
 proj_idem := fun a => by
  classical
  refine bg3_lx fun f => bg3_lx fun v => ?_
  simp only [comp_apply, coe_mk, AddHom.coe_mk, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun x _ => (bg3_ss x fun y hy => ?_).trans ?_
  · simp only [ydPApp, if_neg hy.symm, map_zero]
  · simp only [ydPApp, ↓reduceIte]
 proj_orth := fun a d h => by
  classical
  refine bg3_lx fun f => bg3_lx fun v => ?_
  simp only [comp_apply, coe_mk, AddHom.coe_mk, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases hy : x = y
  · subst hy; rw [ydPApp, if_neg fun e => h (mul_right_cancel e)]
  · simp only [ydPApp, if_neg hy, map_zero]
 proj_sum := bg3_lx fun f => bg3_lx fun v => by
  have st : ∀ x, ∑ a : G, S.proj (a * x) (f (S.proj x v)) = f (S.proj x v) := fun x =>
   (Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ => rfl).trans (bg3_ps S _)
  simp only [LinearMap.sum_apply, coe_mk, AddHom.coe_mk, comp_apply, id_apply]
  rw [sum_comm]; simp only [st, ← map_sum, bg3_ps]
 proj_conj := fun k a f => bg3_lx fun v => by
  simp only [coe_mk, AddHom.coe_mk, comp_apply, LinearMap.sum_apply, map_sum, S.proj_conj,
   S.proj_ρInv]
  refine Fintype.sum_equiv ⟨fun x => k * x * k⁻¹, fun x => k⁻¹ * x * k, fun _ => by group,
   fun _ => by group⟩ _ _ fun x => ?_
  simp only [Equiv.coe_fn_mk, show k⁻¹ * (k * x * k⁻¹) * k = x by group, show k * (a * x) * k⁻¹ = k
   * a * k⁻¹ * (k * x * k⁻¹) by group]
private lemma bg3_ga (hβ : IsNormTwoCocycle β) (S : GradedProjRep G β) (a : G) (f : S.toProj.V →ₗ[ℂ]
 S.toProj.V) (v : S.toProj.V) : (show S.toProj.V →ₗ[ℂ] S.toProj.V from (bg3_ge hβ S).proj a f) v = ∑
 x : G, S.proj (a * x) (f (S.proj x v)) :=
 LinearMap.sum_apply univ _ v
private lemma bg3_go (hβ : IsNormTwoCocycle β) {b : Bool} (S : GradedProjRep G β) (hok : b = true →
 S.proj 1 = .id) : b = true → (bg3_ge hβ S).proj 1 = .id := fun a => bg3_lx fun (f : S.toProj.V
 →ₗ[ℂ] _) =>
 bg3_lx fun v => (bg3_ga hβ S 1 f v).trans <| by
  classical
  rw [bg3_ss 1 fun x hx => by simp only [bg3_p1 (hok a) x, if_neg hx,
   LinearMap.zero_apply, map_zero], one_mul, hok a]; rfl
private lemma bg3_gm (hβ : IsNormTwoCocycle β) (S : GradedProjRep G β) (a : G) (b f2 : S.toProj.V
 →ₗ[ℂ] S.toProj.V) (v : S.toProj.V) : (∑ h : G, (show S.toProj.V →ₗ[ℂ] S.toProj.V from (bg3_ge hβ
 S).proj h b) ((show S.toProj.V →ₗ[ℂ] S.toProj.V from (bg3_ge hβ S).proj (h⁻¹ * a) f2) v)) = (show
 S.toProj.V →ₗ[ℂ] S.toProj.V from (bg3_ge hβ S).proj a (b ∘ₗ f2)) v := by
 classical
 simp only [bg3_ga, map_sum, comp_apply]
 have s1 : ∀ h : G, (∑ x : G, ∑ y : G, S.proj (h * y) (b (S.proj y (S.proj (h⁻¹ * a * x) (f2 (S.proj
   x v)))))) =
  ∑ x : G, S.proj (a * x) (b (S.proj (h⁻¹ * a * x) (f2 (S.proj x v)))) := fun h => sum_congr rfl fun
  x _ => by
   rw [bg3_ss (h⁻¹ * a * x) fun y hy => by rw [ydPApp, if_neg hy,
    map_zero, map_zero], ydPApp, if_pos rfl, show h * (h⁻¹ * a * x) = a * x by group]
 refine (sum_congr rfl fun h _ => sum_comm.trans (s1 h)).trans (sum_comm.trans <|
  sum_congr rfl fun x _ => ?_)
 simp only [← map_sum]; refine congrArg (fun t => S.proj (a * x) (b t)) ?_
 exact (Fintype.sum_equiv ⟨fun h => h⁻¹ * a * x, fun d => a * x * d⁻¹, fun _ => by group,
  fun _ => by group⟩ _ (fun d => S.proj d _) fun _ => rfl).trans (bg3_ps S _)
private lemma bg3_g1 [DecidableEq G] (hβ :
 IsNormTwoCocycle β) (S : GradedProjRep G β) (a : G) (c : ℂ) (v : S.toProj.V) : (if a = 1 then c
 else 0) • v = (show S.toProj.V →ₗ[ℂ] S.toProj.V from (bg3_ge hβ S).proj a (c • (.id : S.toProj.V
 →ₗ[ℂ] S.toProj.V))) v := by
 classical
 refine Eq.trans ?_ (bg3_ga hβ S a (c • (.id : S.toProj.V →ₗ[ℂ] S.toProj.V)) v).symm
 simp only [LinearMap.smul_apply, id_apply, map_smul]
 by_cases b : a = 1
 · subst b; rw [if_pos rfl]; simp only [one_mul, ydPApp, ↓reduceIte, ← smul_sum, bg3_ps]
 · rw [if_neg b, zero_smul]; symm; exact sum_eq_zero fun x _ => by
    rw [ydPApp, if_neg fun e => b (mul_right_cancel (e.trans (one_mul x).symm)), smul_zero]
private noncomputable def gEndAlg (hβ : IsNormTwoCocycle β) (b : Bool) (S : GradedProjRep G β) (hok
 : b = true → S.proj 1 = LinearMap.id) : AlgObj (buildYDCat G b) :=
 { carrier := ⟨bg3_ge hβ S, bg3_go hβ S hok⟩
   mul :=
    let qm : ((S.toProj.V →ₗ[ℂ] S.toProj.V) ⊗[ℂ] (S.toProj.V →ₗ[ℂ] S.toProj.V)) →ₗ[ℂ] _ :=
     lift ⟨⟨fun f => ⟨⟨(f ∘ₗ ·), fun _ _ => comp_add _ _ _⟩, fun _ _ => comp_smul _ _ _⟩,
      fun _ _ => bg3_lx fun _ => add_comp _ _ _⟩, fun _ _ => bg3_lx fun _ => smul_comp _ _ _⟩
    ⟨qm, fun k => ext' fun (e : S.toProj.V →ₗ[ℂ] _) (d : S.toProj.V →ₗ[ℂ] _) => bg3_lx fun v =>
      by
       change S.toProj.ρ k (e (S.toProj.ρInv k (S.toProj.ρ k (d (S.toProj.ρInv k v))))) = _
       rw [S.toProj.ρInv_ρ_apply hβ]; rfl,
     fun a => ext' fun e d => bg3_lx fun v => (congrFun (congrArg DFunLike.coe ((congrArg qm
      (ydTpTmul (bg3_ge hβ S) (bg3_ge hβ S) a e d)).trans (map_sum qm _ _))) v).trans
       ((LinearMap.sum_apply univ _ v).trans (bg3_gm hβ S a e d v))⟩
   one := ⟨smulRight (.id : ℂ →ₗ[ℂ] ℂ) .id, fun k => bg3_lx fun (c : ℂ) => bg3_lx fun v =>
    by
     change c • v = S.toProj.ρ k (c • S.toProj.ρInv k v); rw [map_smul, S.toProj.ρ_ρInv_apply hβ],
    fun a => bg3_lx fun (c : ℂ) => bg3_lx fun v => by
     classical
     let ca : ℂ := (ydUnit G).proj a c; have hca : ca = if a = 1 then c else 0 := ydUpApp a c
     exact (congrArg (· • v) hca).trans (bg3_g1 hβ S a c v)⟩
   mul_assoc := bg3_sx (by apply ext_threefold; intro _ _ _; rfl)
   one_mul := bg3_sx (ext' fun (_ : ℂ) (_ : S.toProj.V →ₗ[ℂ] _) => bg3_lx fun _ => rfl)
   mul_one := bg3_sx (ext' fun (f : S.toProj.V →ₗ[ℂ] _) (c : ℂ) =>
    bg3_lx fun v => map_smul f c v) }
private noncomputable def g1Alg (hβ : IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) : AlgObj
 (buildYDCat G b) :=
 @gEndAlg G _ _ β hβ b (@prToGr G _ _ (Classical.decEq G) β R) fun _ => if_pos rfl
private lemma bg3_gp [DecidableEq G] (hβ :
 IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) (a : G) : (g1Alg hβ b R).carrier.1.proj a = if a =
 1 then .id else 0 :=
 bg3_lx fun (f : R.V →ₗ[ℂ] R.V) => bg3_lx fun v => by
  let S := @prToGr G _ _ (Classical.decEq G) β R
  have pr : ∀ (x : G) (u : R.V), S.proj x u = if x = 1 then u else 0 := fun x u => by
   by_cases h : x = 1 <;> simp only [S, prToGr, h, ↓reduceIte] <;> rfl
  refine (bg3_ga hβ S a f v).trans ((bg3_ss 1 fun y hy => ((congrArg (fun u => S.proj (a * y) (f u))
   ((pr y v).trans (if_neg hy))).trans (congrArg _ (map_zero f))).trans (map_zero _)).trans ?_)
  refine ((congrArg (S.proj · (f (S.proj 1 v))) (mul_one a)).trans
   ((congrArg (S.proj a ∘ f) ((pr 1 v).trans (if_pos rfl))).trans (pr a (f v)))).trans ?_
  by_cases ha : a = 1 <;> simp only [ha, ↓reduceIte] <;> rfl
end
private lemma g1PApp {G : Type} [Group G] [Fintype G] [DecidableEq G] {β : G → G → ℂ} (hβ :
 IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) (a : G) (f : R.V →ₗ[ℂ] R.V) : (show R.V →ₗ[ℂ] R.V
 from (g1Alg hβ b R).carrier.1.proj a f) = if a = 1 then f else 0 := by
 have q := congr($(bg3_gp hβ b R a) f); by_cases ha : a = 1 <;> simp only [ha, ↓reduceIte] at q ⊢
  <;>
  exact q
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
private lemma g1Sep (hβ : IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) (hR : R.IsNonzero) :
 (g1Alg hβ b R).IsSeparable := by
 classical
 let A := g1Alg hβ b R; let e := finBasis ℂ R.V; let n := finrank ℂ R.V; let E := R.V →ₗ[ℂ] R.V
 have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
 let l : E → (E ⊗[ℂ] E) := fun f => ∑ p, ∑ k, rankOne (e.coord k) (f (e p)) ⊗ₜ[ℂ] rankOne (e.coord
  p) (e k)
 let o : E →ₗ[ℂ] E ⊗[ℂ] E := ⟨⟨fun f => (n : ℂ)⁻¹ • l f, fun d i =>
    by
     have r : ∀ (m : Dual ℂ R.V) (u w : R.V), rankOne m (u + w) = rankOne m u + rankOne m w := fun m
      u w => bg3_lx fun x => smul_add (m x) u w
     rw [← smul_add]; refine congrArg ((n : ℂ)⁻¹ • ·) ?_
     rw [← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_
     rw [← sum_add_distrib]
     exact sum_congr rfl fun k _ => by rw [LinearMap.add_apply, r, add_tmul]⟩,
    fun c f => by
     have r : ∀ (m : Dual ℂ R.V) (u : R.V), rankOne m (c • u) = c • rankOne m u := fun m u => bg3_lx
      fun x => smul_comm (m x) c u
     change (n : ℂ)⁻¹ • ∑ p, ∑ k, rankOne (e.coord k) (c • f (e p)) ⊗ₜ[ℂ] rankOne (e.coord p) (e k)
      = c • (n : ℂ)⁻¹ • l f
     rw [smul_comm]; refine congrArg ((n : ℂ)⁻¹ • ·) ?_
     rw [smul_sum]; refine sum_congr rfl fun p _ => ?_
     rw [smul_sum]; exact sum_congr rfl fun k _ => by rw [r, smul_tmul'] ⟩
 let y : E → E →ₗ[ℂ] E := fun f => ⟨⟨(f ∘ₗ ·), fun _ _ => comp_add _ _ _⟩,
  fun _ _ => comp_smul _ _ _⟩
 let z : E → E →ₗ[ℂ] E := fun f => ⟨⟨(· ∘ₗ f), fun _ _ => add_comp _ _ _⟩,
  fun _ _ => smul_comp _ _ _⟩
 have lb : ∀ d i : E, o (d ∘ₗ i) = TensorProduct.map (y d) .id (o i) := fun d i => by
  simp only [o, l, coe_mk, AddHom.coe_mk, map_smul, map_sum, map_tmul, id_apply, y]
  congr 1; refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => congrArg (· ⊗ₜ _) ?_
  exact bg3_lx fun v => (map_smul d _ _).symm
 have rb : ∀ d i : E, o (d ∘ₗ i) = TensorProduct.map .id (z i) (o d) := fun d i => by
  simp only [o, l, coe_mk, AddHom.coe_mk, map_smul, map_sum, map_tmul, id_apply, z]
  congr 1; rw [sum_comm]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have ro : ∀ p, rankOne (e.coord k) (d (i (e p))) = ∑ q, e.coord q (i (e p)) • rankOne (e.coord k)
   (d (e q)) := fun p => bg3_lx fun v => by
   have ex : d (i (e p)) = ∑ q, e.coord q (i (e p)) • d (e q) := by
    simpa only [map_sum, map_smul, coord_apply] using congrArg d (e.sum_repr (i (e p))).symm
   change e.coord k v • d (i (e p)) = _
   simp only [ex, smul_sum, LinearMap.sum_apply, LinearMap.smul_apply, rankOne, smulRight_apply,
    smul_comm (e.coord k v)]
  change (∑ p, rankOne (e.coord k) (d (i (e p))) ⊗ₜ[ℂ] rankOne (e.coord p) (e k)) = _
  simp only [ro, sum_tmul, smul_tmul]; rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_; rw [← tmul_sum]; congr 1; refine bg3_lx fun v => ?_
  conv_rhs => rw [comp_apply, ← e.sum_repr v]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, rankOne, smulRight_apply,
   coord_apply, smul_comm _ (e.repr v _)]
 have s := bg3_gp hβ b R
 refine ⟨⟨o, fun g => bg3_lx fun (f : E) => ?_, bg3_g0 (U := A.carrier.1.toProj.V) (W := (ydTensor
  A.carrier.1 A.carrier.1).toProj.V) o s fun a => ext' fun u w =>
  (bg3_tR A.carrier.1 A.carrier.1 s a u w).trans <| by
   rw [s]; by_cases ha : a = 1 <;> simp only [ha, ↓reduceIte, id_apply, LinearMap.zero_apply,
    zero_tmul] <;> rfl⟩, bg3_sx <| bg3_lx fun (f : E) => ?_,
  bg3_sx <| ext' fun d i => (lb d i).trans
   congr($(ext' (g := TensorProduct.map (y d) .id) (h := TensorProduct.map A.mul.1 .id ∘ₗ ((assoc ℂ
    E E E).symm.toLinearMap ∘ₗ mk ℂ E _ d)) fun _ _ => rfl)
     (o i)), bg3_sx <| ext' fun d i => (rb d i).trans
   congr($(ext' (g := TensorProduct.map .id (z i)) (h := TensorProduct.map .id A.mul.1 ∘ₗ ((assoc ℂ
    E E E).toLinearMap ∘ₗ (mk ℂ _ E).flip i)) fun _ _ => rfl) (o d))⟩
 · refine (lb (R.ρ g) (f ∘ₗ R.ρInv g)).trans ((congrArg _ (rb f (R.ρInv g))).trans ?_)
   let t : E →ₗ[ℂ] E := A.carrier.1.toProj.ρ g
   change TensorProduct.map (y (R.ρ g)) (.id : E →ₗ[ℂ] E) (TensorProduct.map (.id : E →ₗ[ℂ] E) (z
    (R.ρInv g)) (o f)) = TensorProduct.map t t (o f)
   simp only [o, l, coe_mk, AddHom.coe_mk, map_smul, map_sum, map_tmul, id_apply]
   refine congrArg ((n : ℂ)⁻¹ • ·) (sum_congr rfl fun p _ => ?_)
   have h1 : ∀ k, y (R.ρ g) (rankOne (e.coord k) (f (e p))) = rankOne (e.coord k) (R.ρ g (f (e p)))
    := fun k => bg3_lx fun v => map_smul (R.ρ g) _ _
   have h2 : ∀ k, t (rankOne (e.coord k) (f (e p))) = ∑ j,
    e.coord k (R.ρInv g (e j)) • rankOne (e.coord j) (R.ρ g (f (e p))) := fun k => bg3_lx fun v =>
    by
     change R.ρ g (e.coord k (R.ρInv g v) • f (e p)) = _
     conv_lhs => rw [← e.sum_repr v]
     simp only [rankOne, map_sum, map_smul, coord_apply, sum_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smulRight_apply, smul_eq_mul, mul_smul, smul_comm (e.repr v _)]
   simp only [h1, h2, sum_tmul, smul_tmul]; rw [sum_comm]
   refine sum_congr rfl fun j _ => ?_; rw [← tmul_sum]; congr 1; refine bg3_lx fun v => ?_
   change e.coord p (R.ρInv g v) • e j = (∑ k, e.coord k (R.ρInv g (e j)) •
    (R.ρ g ∘ₗ smulRight (e.coord p ∘ₗ R.ρInv g) (e k))) v
   simp only [LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, smulRight_apply]
   simp only [map_smul, smul_comm _ (e.coord p _), ← smul_sum]; congr 1
   simpa only [coord_apply, R.ρ_ρInv_apply hβ, map_sum, map_smul] using (congrArg (R.ρ g)
    (e.sum_repr (R.ρInv g (e j)))).symm
 · let qm : E ⊗[ℂ] E →ₗ[ℂ] E := A.mul.1
   have hm : ∀ p k, qm (rankOne (e.coord k) (f (e p)) ⊗ₜ[ℂ] rankOne (e.coord p) (e k)) = rankOne
    (e.coord p) (f (e p)) := fun p k => bg3_lx fun v => by
    change rankOne (e.coord k) (f (e p)) (rankOne (e.coord p) (e k) v) = _
    simp only [rankOne, smulRight_apply, map_smul, coord_apply, repr_self, single_eq_same, one_smul]
   change qm (o f) = f
   have hs : qm (o f) = (n : ℂ)⁻¹ • ∑ p, ∑ _k : Fin n, rankOne (e.coord p) (f (e p)) :=
    (map_smul qm _ (l f)).trans <| congrArg ((n : ℂ)⁻¹ • ·) <| (map_sum qm _ _).trans <|
     sum_congr rfl fun p _ => (map_sum qm _ _).trans <| sum_congr rfl fun k _ => hm p k
   rw [hs]; refine bg3_lx fun v => ?_
   simp only [LinearMap.sum_apply, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul
    ℂ, ← smul_sum, smul_smul, inv_mul_cancel₀ hn, one_smul, rankOne, smulRight_apply]
   simpa only [map_sum, map_smul, coord_apply] using congrArg f (e.sum_repr v)
private lemma gEndUmc (hβ : IsNormTwoCocycle β) (b : Bool) (S : GradedProjRep G β) (hok : b = true →
 S.proj 1 = LinearMap.id) (hS : S.toProj.IsNonzero) : ((gEndAlg hβ b S hok).IsConnected ↔
 S.IsIrreducible) ∧ (¬ S.IsIrreducible → 2 ≤ (gEndAlg hβ b S hok).unitMultiplicity) := by
 classical
 let A := gEndAlg hβ b S hok; let E := S.toProj.V →ₗ[ℂ] S.toProj.V
 have s : ∀ f : E, (∀ a, (show E from (bg3_ge hβ S).proj a f) = if a = 1 then f else 0) ↔ ∀ x, f ∘ₗ
  S.proj x = S.proj x ∘ₗ f := fun f => ⟨fun k x => bg3_lx fun v => by
   have ht : ∀ y, S.proj x (f (S.proj y v)) = if y = x then f (S.proj x v) else 0 := fun y => by
    have q := (bg3_ga hβ S (x * y⁻¹) f (S.proj y v)).symm.trans (LinearMap.congr_fun (k (x * y⁻¹))
     (S.proj y v))
    rw [bg3_ss y fun z hz => by rw [ydPApp, if_neg hz, map_zero,
     map_zero], mul_assoc, inv_mul_cancel, mul_one, ydPApp, if_pos rfl] at q
    by_cases h : y = x
    · subst h; rw [if_pos rfl]; rw [mul_inv_cancel, if_pos rfl] at q; exact q
    · rw [if_neg h]; rw [if_neg fun e => h (eq_of_mul_inv_eq_one e).symm] at q; exact q
   change f (S.proj x v) = S.proj x (f v); conv_rhs => rw [← bg3_ps S v]
   simp only [map_sum, ht, sum_ite_eq', mem_univ, ↓reduceIte],
  fun k a => bg3_lx fun v => (bg3_ga hβ S a f v).trans <| by
   simp only [← comp_apply f, k, comp_apply]; split_ifs with j
   · subst j; simp only [one_mul, ydPApp, ↓reduceIte, bg3_ps]
   · exact sum_eq_zero fun x _ => by
      rw [ydPApp, if_neg fun e => j (mul_right_cancel (e.trans (one_mul x).symm))]⟩
 have hG : ∀ f : E, (∀ g, S.toProj.ρ g ∘ₗ (f ∘ₗ S.toProj.ρInv g) = f) ↔ ∀ g, f ∘ₗ S.toProj.ρ g =
  S.toProj.ρ g ∘ₗ f := fun f => ⟨fun k g =>
  by
    simpa only [comp_assoc, S.toProj.ρInv_comp_ρ hβ, comp_id] using
     congrArg (· ∘ₗ S.toProj.ρ g) (k g).symm,
   fun k g => by rw [← comp_assoc, ← k g, comp_assoc, S.toProj.ρ_comp_ρInv hβ, comp_id]⟩
 let e := finBasis ℂ S.toProj.V; let l := e ⟨0, hS⟩; have hv0 := e.ne_zero ⟨0, hS⟩
 have hni : ¬ S.IsIrreducible → 2 ≤ A.unitMultiplicity := fun hn => by
  have r := mt (gprSchur hβ S hS).2 hn; push Not at r; rcases r with ⟨f, hfG, hfp, hns⟩
  let d : (buildYDCat G b).Hom (buildYDCat G b).unit A.carrier := ⟨smulRight (.id : ℂ →ₗ[ℂ] ℂ) f,
   fun g => bg3_lx fun (c : ℂ) =>
    ((map_smul ((bg3_ge hβ S).toProj.ρ g) c f).trans (congrArg (c • ·) ((hG f).2 hfG g))).symm,
   fun a => bg3_lx fun (c : ℂ) => by
    let ca : ℂ := (ydUnit G).proj a c; have hca : ca = if a = 1 then c else 0 := ydUpApp a c
    refine (congrArg (· • f) hca).trans (Eq.trans ?_
     ((map_smul ((bg3_ge hβ S).proj a) c f).trans (congrArg (c • ·) ((s f).2 hfp a))).symm)
    by_cases j : a = 1
    · exact (congrArg (· • f) (if_pos j)).trans (congrArg (c • ·) (if_pos j)).symm
    · exact ((congrArg (· • f) (if_neg j)).trans (zero_smul ℂ f)).trans
       ((congrArg (c • ·) (if_neg j)).trans (smul_zero c)).symm⟩
  have m : LinearIndependent ℂ ![A.one, d] := Fintype.linearIndependent_iff.2 fun c n => by
   have p : c 0 • (.id : E) + c 1 • f = 0 := by
    have q := (LinearMap.sum_apply univ (fun i : Fin 2 => (c i • ![A.one, d] i).1) (1 :
     ℂ)).symm.trans congr($((ydMor_sum_val univ _).symm.trans congr(($n).1)) (1 : ℂ))
    rw [Fin.sum_univ_two] at q; exact (congrArg₂ (· + ·) (congrArg (c 0 • ·) (one_smul ℂ _).symm)
     (congrArg (c 1 • ·) (one_smul ℂ f).symm)).trans q
   have hc1 : c 1 = 0 := by
    by_contra o; refine hns (-(c 1)⁻¹ * c 0) (bg3_lx fun v => ?_)
    have e1 : c 1 • f v = -(c 0 • v) := eq_neg_of_add_eq_zero_right congr($p v)
    simpa only [smul_smul, inv_mul_cancel₀ o, one_smul, smul_neg, ← neg_smul, ← neg_mul, mul_neg,
     LinearMap.smul_apply, id_apply] using congrArg ((c 1)⁻¹ • ·) e1
   rw [hc1, zero_smul, add_zero] at p
   have hc0 : c 0 = 0 := (smul_eq_zero.1 (congr($p l) : c 0 • l = 0)).resolve_right hv0
   intro i; fin_cases i <;> assumption
  change 2 ≤ finrank ℂ _; simpa only [Fintype.card_fin] using m.fintype_card_le_finrank
 refine ⟨⟨fun o => by
   by_contra hn; have h2 := hni hn; change A.unitMultiplicity = 1 at o; omega,
  fun hi => ?_⟩, hni⟩
 have ht : Submodule.span ℂ ({A.one} : Set _) = ⊤ := Submodule.eq_top_iff'.2 fun d => by
  obtain ⟨c, n⟩ := (gprSchur hβ S hS).1 hi (d.1 (1 : ℂ)) ((hG _).1 fun g => congr($(d.2.1 g) (1 :
   ℂ)).symm) ((s _).1 fun a => by
    let ca : ℂ := (ydUnit G).proj a (1 : ℂ); have hca : ca = if a = 1 then 1 else 0 := ydUpApp a 1
    have q : (show E from (bg3_ge hβ S).proj a (d.1 (1 : ℂ))) = d.1 ca :=
     congr($(d.2.2 a) (1 : ℂ)).symm
    rw [q, hca]; by_cases j : a = 1
    · exact (congrArg d.1 (if_pos j)).trans (if_pos j).symm
    · exact ((congrArg d.1 (if_neg j)).trans (map_zero d.1)).trans (if_neg j).symm)
  refine Submodule.mem_span_singleton.2 ⟨c, bg3_sx <| bg3_lx fun (z : ℂ) => ?_⟩
  change c • (z • (.id : E)) = d.1 z
  exact (smul_comm c z _).trans ((congrArg (z • ·) n.symm).trans
   ((d.1.map_smul z (1 : ℂ)).symm.trans (congrArg d.1 (mul_one z))))
 change finrank ℂ _ = 1; rw [← finrank_top, ← ht]
 exact finrank_span_singleton fun h => hv0 ((one_smul ℂ l).symm.trans
  congr((show E from ($h).1 (1 : ℂ)) l))
private noncomputable def bg3_mg (hβ : IsNormTwoCocycle β) {b : Bool} (R : ProjRep G β) (M :
 RightMod (g1Alg hβ b R)) : GradedProjRep G β :=
 let sub : Submodule ℂ (Dual ℂ R.V →ₗ[ℂ] M.carrier.1.toProj.V) :=
  { carrier := {i | ∀ (e : Dual ℂ R.V) (f : R.V →ₗ[ℂ] R.V),
     i (transpose f e) = M.act.1 (i e ⊗ₜ[ℂ] f)}
    zero_mem' := fun _ f => ((congrArg M.act.1 (zero_tmul _ f)).trans (map_zero M.act.1)).symm
    add_mem' := fun {a d} h₁ h₂ e f => (congrArg₂ (· + ·) (h₁ e f) (h₂ e f)).trans
     ((congrArg M.act.1 (add_tmul (a e) (d e) f)).trans (map_add M.act.1 _ _)).symm
    smul_mem' := fun c i h e f => (congrArg (c • ·) (h e f)).trans
     ((M.act.1.map_smul c _).symm.trans (congrArg M.act.1 (smul_tmul' c (i e) f).symm)) }
 have hg : ∀ a m (f : R.V →ₗ[ℂ] R.V), M.carrier.1.proj a (M.act.1 (m ⊗ₜ[ℂ] f)) = M.act.1
  (M.carrier.1.proj a m ⊗ₜ[ℂ] f) := fun a m f => by
  classical
  exact congr($(M.act.2.2 a) (m ⊗ₜ f)).symm.trans (congrArg M.act.1 <|
   bg3_tR M.carrier.1 (g1Alg hβ b R).carrier.1 (bg3_gp hβ b R) a m f)
 let j : G → sub →ₗ[ℂ] sub := fun a => ⟨⟨fun i => ⟨M.carrier.1.proj a ∘ₗ i.1, fun e f => (congrArg
   _ (i.2 e f)).trans (hg a _ f)⟩,
  fun _ _ => bg3_sx <| comp_add _ _ _⟩, fun _ _ => bg3_sx <| comp_smul _ _ _⟩
 { toProj := ⟨sub, inferInstance, inferInstance, inferInstance, fun g => ⟨⟨fun i =>
      ⟨M.carrier.1.toProj.ρ g ∘ₗ (i.1 ∘ₗ transpose (R.ρ g)), fun e f => by
       have he : ∀ m (q : R.V →ₗ[ℂ] R.V), M.carrier.1.toProj.ρ g (M.act.1 (m ⊗ₜ[ℂ] q)) = M.act.1
        (M.carrier.1.toProj.ρ g m ⊗ₜ[ℂ] (R.ρ g ∘ₗ (q ∘ₗ R.ρInv g))) := fun m q =>
        congr($(M.act.2.1 g) (m ⊗ₜ q)).symm
       simp only [comp_apply]
       rw [show transpose (R.ρ g) (transpose f e) = transpose (R.ρInv g ∘ₗ (f ∘ₗ R.ρ g)) (transpose
        (R.ρ g) e) from bg3_lx fun v => by simp only [transpose_apply, comp_apply,
         R.ρ_ρInv_apply hβ], i.2, he]
       exact congrArg (fun t => M.act.1 (_ ⊗ₜ t)) (bg3_lx fun v => by
        change R.ρ g (R.ρInv g (f (R.ρ g (R.ρInv g v)))) = f v
        rw [R.ρ_ρInv_apply hβ g v, R.ρ_ρInv_apply hβ g (f v)])⟩,
     fun _ _ => bg3_sx <| by simp only [Submodule.coe_add, add_comp, comp_add]⟩,
     fun _ _ => bg3_sx <| by
      simp only [Submodule.coe_smul, smul_comp, comp_smul, RingHom.id_apply]⟩,
    by ext i e; change M.carrier.1.toProj.ρ 1 (i.1 (e ∘ₗ R.ρ 1)) = i.1 e
       rw [R.map_one, M.carrier.1.toProj.map_one, comp_id, id_apply], fun g h => by
     ext i e
     change M.carrier.1.toProj.ρ g (M.carrier.1.toProj.ρ h (i.1 (e ∘ₗ (R.ρ g ∘ₗ R.ρ h)))) = β g h •
      M.carrier.1.toProj.ρ (g * h) (i.1 (e ∘ₗ R.ρ (g * h)))
     rw [R.map_mul, comp_smul, map_smul, map_smul, map_smul, ← comp_apply (M.carrier.1.toProj.ρ g),
      M.carrier.1.toProj.map_mul, one_smul]⟩
   proj := j
   proj_idem := fun a => bg3_lx fun i => bg3_sx <| bg3_lx fun e =>
    congr($(M.carrier.1.proj_idem a) (i.1 e))
   proj_orth := fun a d h => bg3_lx fun i => bg3_sx <| bg3_lx fun e =>
    congr($(M.carrier.1.proj_orth a d h) (i.1 e))
   proj_sum := show ∑ g, j g = .id from bg3_lx fun i => bg3_sx <|
    bg3_lx fun e => by
    have h1 : ((∑ g, j g) i).1 = ∑ g, (j g i).1 := by
     rw [LinearMap.sum_apply]; exact map_sum sub.subtype (j · i) univ
    rw [congr($h1 e), LinearMap.sum_apply]; exact bg3_ps M.carrier.1 (i.1 e)
   proj_conj := fun k a i => bg3_sx <| bg3_lx fun e => M.carrier.1.proj_conj k a _ }
private lemma bg3_mo (hβ : IsNormTwoCocycle β) {b : Bool} (R : ProjRep G β) (M : RightMod (g1Alg hβ
 b R)) : b = true → (bg3_mg hβ R M).proj 1 = .id :=
 fun hb =>
 bg3_lx fun z2 => bg3_sx <| bg3_lx fun z1 => congr($(M.carrier.2 hb) (z2.1 z1))
private noncomputable def bg3_aL (R : ProjRep G β) (S : GradedProjRep G β) : ((S.toProj.V ⊗[ℂ] (Dual
 ℂ R.V)) ⊗[ℂ] (R.V →ₗ[ℂ] R.V)) →ₗ[ℂ] (S.toProj.V ⊗[ℂ] Dual ℂ R.V) :=
 lift <| lift <| mk₂ ℂ (fun s b =>
   ⟨⟨fun f => s ⊗ₜ[ℂ] transpose f b,
     fun _ _ => (congrArg (s ⊗ₜ ·) (bg3_lx fun _ => map_add b _ _)).trans
      (tmul_add s _ _)⟩,
     fun c _ => (congrArg (s ⊗ₜ ·) (bg3_lx fun _ => map_smul b c _)).trans
      (tmul_smul c s _) ⟩)
  (fun _ _ _ => bg3_lx fun _ => add_tmul _ _ _) (fun _ _ _ => bg3_lx fun _ => smul_tmul' _ _ _) (fun
  s a d => bg3_lx fun f => tmul_add s (transpose f a) (transpose f d)) (fun c s b => bg3_lx fun f =>
  tmul_smul c s (transpose f b))
private lemma bg3_aP (Q : ProjRep G β) (S : GradedProjRep G β) (a : Dual ℂ Q.V) (v : Q.V) (z :
 (S.toProj.V ⊗[ℂ] Dual ℂ Q.V)) : bg3_aL Q S (z ⊗ₜ[ℂ] rankOne a v) = bg3_pr v z ⊗ₜ[ℂ] a :=
 let SQ := (S.toProj.V ⊗[ℂ] Dual ℂ Q.V)
 congr($(ext' (g := bg3_aL Q S ∘ₗ (mk ℂ SQ (Q.V →ₗ[ℂ] Q.V)).flip (rankOne a v)) (h := (mk ℂ
  S.toProj.V (Dual ℂ Q.V)).flip a ∘ₗ bg3_pr v) fun s b =>
   (congrArg (s ⊗ₜ ·) (bg3_tr a b v)).trans
    ((tmul_smul (b v) s a).trans (smul_tmul' (b v) s a).symm)) z)
end
private noncomputable def prDual {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (R :
 ProjRep G β) : ProjRep G (fun g h => (β g h)⁻¹) :=
 ⟨Dual ℂ R.V, inferInstance, inferInstance, inferInstance, fun g => transpose (R.ρInv g),
  bg3_lx fun a => bg3_lx fun v => by
   change a (R.ρInv 1 v) = a v
   simp only [ProjRep.ρInv, inv_one, (hβ.2.1 1).1, one_smul, R.map_one, id_apply],
  fun g h => bg3_lx fun a => bg3_lx fun v => by
   change a ((R.ρInv h ∘ₗ R.ρInv g) v) = _; rw [R.ρInv_mul hβ, LinearMap.smul_apply, map_smul];
    rfl⟩
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
section
variable (hβ : IsNormTwoCocycle β) (b : Bool)
private noncomputable def bg3_s0 (R : ProjRep G β) (S : GradedProjRep G β) :
 GradedProjRep G (fun _ _ => 1) :=
 let D := prDual hβ R
 ⟨⟨S.toProj.V ⊗[ℂ] Dual ℂ R.V, inferInstance, inferInstance, inferInstance,
   fun g => TensorProduct.map (S.toProj.ρ g) (transpose (R.ρInv g)),
   by rw [S.toProj.map_one, show transpose (R.ρInv 1) = .id from D.map_one, map_id], fun g h => by
    dsimp only; rw [← map_comp, S.toProj.map_mul, show transpose (R.ρInv g) ∘ₗ transpose (R.ρInv h)
     = (β g h)⁻¹ • transpose (R.ρInv (g * h)) from D.map_mul g h, map_smul_left, map_smul_right,
     smul_smul, mul_inv_cancel₀ (hβ.1 g h), one_smul]⟩,
  fun a => TensorProduct.map (S.proj a) .id,
  fun a => ext' fun s e => congrArg (· ⊗ₜ e) congr($(S.proj_idem a) s),
  fun a d h => ext' fun s e => (congrArg (· ⊗ₜ e) congr($(S.proj_orth a d h) s)).trans
   (zero_tmul _ e),
  ext' fun s e => by simp only [LinearMap.sum_apply, map_tmul, id_apply, ← sum_tmul, bg3_ps],
  fun k a z =>
   let r := transpose (R.ρInv k)
   congr($(TensorProduct.ext' (g := TensorProduct.map (S.toProj.ρ k) r ∘ₗ TensorProduct.map (S.proj
    a) .id) (h := TensorProduct.map (S.proj (k * a * k⁻¹)) .id ∘ₗ TensorProduct.map (S.toProj.ρ k)
    r) fun s e => congrArg (· ⊗ₜ[ℂ] r e) (S.proj_conj k a s)) z)⟩
private lemma bg3_s1 (R : ProjRep G β) (S : GradedProjRep G β) :
 bg3_aL R S ∘ₗ TensorProduct.map (bg3_aL R S) (.id : (R.V →ₗ[ℂ] R.V) →ₗ[ℂ] R.V →ₗ[ℂ] R.V) =
  bg3_aL R S ∘ₗ (TensorProduct.map (.id : (S.toProj.V ⊗[ℂ] Dual ℂ R.V) →ₗ[ℂ] _)
   (g1Alg hβ b R).mul.1 ∘ₗ (assoc ℂ (S.toProj.V ⊗[ℂ] Dual ℂ R.V) (R.V →ₗ[ℂ] R.V) _).toLinearMap) :=
 TensorProduct.ext (TensorProduct.ext (TensorProduct.ext' fun (s : S.toProj.V) (e : Dual ℂ R.V) =>
  bg3_lx fun (f : R.V →ₗ[ℂ] R.V) => bg3_lx fun (g : R.V →ₗ[ℂ] R.V) =>
   show bg3_aL R S (bg3_aL R S ((s ⊗ₜ[ℂ] e) ⊗ₜ[ℂ] f) ⊗ₜ[ℂ] g) =
    bg3_aL R S ((s ⊗ₜ[ℂ] e) ⊗ₜ[ℂ] (f ∘ₗ g)) from rfl))
private lemma bg3_s2 (R : ProjRep G β) (S : GradedProjRep G β) :
 bg3_aL R S ∘ₗ TensorProduct.map (.id : (S.toProj.V ⊗[ℂ] Dual ℂ R.V) →ₗ[ℂ] _)
  (g1Alg hβ b R).one.1 = (rid ℂ (S.toProj.V ⊗[ℂ] Dual ℂ R.V)).toLinearMap :=
 TensorProduct.ext (TensorProduct.ext' fun (s : S.toProj.V) (e : Dual ℂ R.V) => bg3_lx fun c : ℂ =>
  (congrArg (s ⊗ₜ[ℂ] ·) (bg3_lx fun v => e.map_smul c v)).trans (tmul_smul c s e))
private noncomputable def bg3_sr (R : ProjRep G β) (S : GradedProjRep G β) (hok : b = true → S.proj
 1 = .id) : RightMod (g1Alg hβ b R) :=
 let obj := bg3_s0 hβ R S
 { carrier := ⟨obj, fun hb => show TensorProduct.map (S.proj 1) _ = .id by rw [hok hb, map_id]⟩
   act :=
    let A := g1Alg hβ b R; let E := R.V →ₗ[ℂ] R.V
    ⟨bg3_aL R S, fun g => show bg3_aL R S ∘ₗ (ydTensor obj A.carrier.1).toProj.ρ g = obj.toProj.ρ g
       ∘ₗ bg3_aL R S from ext_threefold fun s e (f : E) =>
      congrArg (S.toProj.ρ g s ⊗ₜ ·) <| bg3_lx fun v =>
       congrArg e (R.ρInv_ρ_apply hβ g (f (R.ρInv g v))),
     fun a => show bg3_aL R S ∘ₗ (ydTensor obj A.carrier.1).proj a = obj.proj a ∘ₗ bg3_aL R S from
      TensorProduct.ext (TensorProduct.ext' fun (s : S.toProj.V) (e : Dual ℂ R.V) =>
       bg3_lx fun (f : E) => by
        classical
        exact congrArg (bg3_aL R S) (bg3_tR obj A.carrier.1 (bg3_gp hβ b R) a (s ⊗ₜ[ℂ] e) f))⟩
   act_assoc := bg3_sx (bg3_s1 hβ b R S)
   act_one := bg3_sx (bg3_s2 hβ b R S) }
private noncomputable def bg3_sm (R : ProjRep G β) (M : RightMod (g1Alg hβ b R)) : RightModIso
 (bg3_sr hβ b R (bg3_mg hβ R M) (bg3_mo hβ R M)) M :=
 let S := bg3_mg hβ R M; let e := finBasis ℂ R.V
 let k : (M.carrier.1.toProj.V ⊗[ℂ] (R.V →ₗ[ℂ] R.V)) →ₗ[ℂ] _ := M.act.1
 let ev : (S.toProj.V ⊗[ℂ] Dual ℂ R.V) →ₗ[ℂ] M.carrier.1.toProj.V := lift ⟨⟨fun j => j.1, fun _ _
  => rfl⟩, fun _ _ => rfl⟩
 let l : Fin (finrank ℂ R.V) → M.carrier.1.toProj.V →ₗ[ℂ] S.toProj.V := fun i => ⟨⟨fun m => ⟨⟨⟨fun
  h => k (m ⊗ₜ[ℂ] rankOne h (e i)), fun a d => by
      have r : rankOne (a + d) (e i) = rankOne a (e i) + rankOne d (e i) := bg3_lx fun v => add_smul
       (a v) (d v) _
      rw [r, tmul_add, map_add]⟩, fun c a => by
      have r : rankOne (c • a) (e i) = c • rankOne a (e i) := bg3_lx fun v => mul_smul c (a v) _
      change k (m ⊗ₜ rankOne (c • a) (e i)) = c • k (m ⊗ₜ rankOne a (e i))
      rw [r, tmul_smul, map_smul]⟩,
    fun h (f : R.V →ₗ[ℂ] R.V) => congr(($M.act_assoc).1 ((m ⊗ₜ rankOne h (e i)) ⊗ₜ f)).symm⟩,
    fun m1 m2 => bg3_sx <| bg3_lx fun _ =>
     (congrArg k (add_tmul m1 m2 _)).trans (k.map_add _ _)⟩,
   fun c m => bg3_sx <| bg3_lx fun h => by
    change k ((c • m) ⊗ₜ rankOne h (e i)) = c • k (m ⊗ₜ rankOne h (e i))
    rw [← smul_tmul', map_smul]⟩
 let inv : M.carrier.1.toProj.V →ₗ[ℂ] (S.toProj.V ⊗[ℂ] Dual ℂ R.V) := ⟨⟨fun m => ∑ i, l i m ⊗ₜ[ℂ]
  e.coord i,
    fun _ _ => by simp only [map_add, add_tmul, sum_add_distrib]⟩,
    fun _ _ => by simp only [map_smul, smul_tmul', smul_sum, RingHom.id_apply] ⟩
 have q : inv ∘ₗ ev = .id := ext' fun j h => by
  have hm : ∀ i, l i (j.1 h) = h (e i) • j := fun i => bg3_sx <| bg3_lx fun p =>
   (j.2 h (rankOne p (e i))).symm.trans ((congrArg j.1 (bg3_tr p h (e i))).trans (map_smul j.1 _
    p))
  change ∑ i, l i (j.1 h) ⊗ₜ[ℂ] e.coord i = j ⊗ₜ[ℂ] h; simp only [hm, smul_tmul, ← tmul_sum]
  refine congrArg (j ⊗ₜ ·) (bg3_lx fun v => ?_); conv_rhs => rw [← e.sum_repr v]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, coord_apply, smul_eq_mul,
   mul_comm]
 have o : ev ∘ₗ inv = .id := bg3_lx fun m => by
  have s : ∑ i, rankOne (e.coord i) (e i) = (.id : R.V →ₗ[ℂ] R.V) := bg3_lx fun v => by
   simpa only [rankOne, LinearMap.sum_apply, smulRight_apply, coord_apply, id_apply] using
    e.sum_repr v
  have h1 : k (m ⊗ₜ ((1 : ℂ) • (.id : R.V →ₗ[ℂ] R.V))) = (1 : ℂ) • m :=
   congr(($M.act_one).1 (m ⊗ₜ (1 : ℂ)))
  exact (map_sum ev (fun i => l i m ⊗ₜ e.coord i) univ).trans ((map_sum k (fun i => m ⊗ₜ rankOne
   (e.coord i) (e i)) univ).symm.trans
    ((congrArg k ((tmul_sum m _ _).symm.trans (congrArg (m ⊗ₜ ·) s))).trans
     (by simpa only [one_smul, id_apply] using h1)))
 let n := bg3_ci (X := (bg3_sr hβ b R S (bg3_mo hβ R M)).carrier) (Y := M.carrier) ev inv q o
  (fun g => ext' fun j h => by
   change M.carrier.1.toProj.ρ g (j.1 (h ∘ₗ (R.ρInv g ∘ₗ R.ρ g))) = _
   rw [R.ρInv_comp_ρ hβ, comp_id]; rfl) (fun _ => ext' fun _ _ => rfl)
 have t : k ∘ₗ TensorProduct.map ev (.id : (R.V →ₗ[ℂ] R.V) →ₗ[ℂ] _) = ev ∘ₗ bg3_aL R S :=
  ext_threefold fun j h f => (j.2 h f).symm
 { hom := ⟨n.hom, bg3_sx t⟩
   inv := ⟨n.inv, bg3_sx (ext' fun (m : M.carrier.1.toProj.V) (f : R.V →ₗ[ℂ] R.V) =>
    congr($q _).symm.trans ((congrArg inv (congr($t (inv m ⊗ₜ f)).symm.trans ((congrArg (fun u =>
     k (u ⊗ₜ f)) congr($o m)).trans congr($o _).symm))).trans
     congr($q _)))⟩
   hom_inv := n.hom_inv, inv_hom := n.inv_hom }
private noncomputable def bg3_sh (P Q : ProjRep G β) (M : RightMod (g1Alg hβ b P)) : RightMod (g1Alg
 hβ b Q) := bg3_sr hβ b Q (bg3_mg hβ P M) (bg3_mo hβ P M)
end
private def bg3_fc {hβ : IsNormTwoCocycle β} {b : Bool} {P : ProjRep G β} {M N : RightMod (g1Alg hβ
 b P)} (f : RightModHom M N) (z2 : (bg3_mg hβ P M).toProj.V) : (bg3_mg hβ P N).toProj.V :=
 ⟨f.hom.1 ∘ₗ z2.1, fun a h => (congrArg f.hom.1 (z2.2 a h)).trans congr(($f.comm).1 (z2.1 a ⊗ₜ
  h)).symm⟩
section
variable (hβ : IsNormTwoCocycle β) (b : Bool)
private noncomputable def bg3_sH (P Q : ProjRep G β) {M N : RightMod (g1Alg hβ b P)} (f :
 RightModHom M N) : RightModHom (bg3_sh hβ b P Q M) (bg3_sh hβ b P Q N) :=
 let fS : (bg3_mg hβ P M).toProj.V →ₗ[ℂ] (bg3_mg hβ P N).toProj.V :=
  ⟨⟨bg3_fc f, fun _ _ => bg3_sx <| comp_add _ _ _⟩, fun _ _ => bg3_sx <| comp_smul _ _ _⟩
 ⟨⟨TensorProduct.map fS .id,
   fun g => ext' fun c _ => congrArg (· ⊗ₜ _) <| bg3_sx <| bg3_lx fun d =>
    congr($(f.hom.2.1 g) (c.1 (d ∘ₗ P.ρ g))),
   fun a => ext' fun c z1 => congrArg (· ⊗ₜ z1) <| bg3_sx <| bg3_lx fun d =>
    congr($(f.hom.2.2 a) (c.1 d))⟩, bg3_sx <| ext_threefold fun _ _ _ => rfl⟩
private noncomputable def bg3_rd (P Q : ProjRep G β) (hQ : Q.IsNonzero) (M : RightMod (g1Alg hβ b
 P)) : RightModIso (bg3_sh hβ b Q P (bg3_sh hβ b P Q M)) M :=
 let S := bg3_mg hβ P M; let S2 := bg3_mg hβ Q (bg3_sh hβ b P Q M)
 let p := finBasis ℂ Q.V; let h := p.coord ⟨0, hQ⟩; let i := p ⟨0, hQ⟩
 have m : h i = 1 := by
  simp only [h, i, coord_apply, repr_self, single_eq_same]
 let tS : S2.toProj.V →ₗ[ℂ] S.toProj.V := ⟨⟨fun f => bg3_pr i (f.1 h), fun a d => map_add (bg3_pr i)
  (a.1 h) (d.1 h)⟩, fun c f => map_smul (bg3_pr i) c (f.1 h)⟩
 let j : S.toProj.V →ₗ[ℂ] S2.toProj.V := ⟨⟨fun s => ⟨mk ℂ S.toProj.V (Dual ℂ Q.V) s, fun _ _ =>
  rfl⟩,
    fun a d => bg3_sx <| bg3_lx fun e => add_tmul a d e⟩,
    fun c s => bg3_sx <| bg3_lx fun e => smul_tmul' c s e ⟩
 have k : tS ∘ₗ j = .id := bg3_lx fun s => (congrArg (· • s) m).trans (one_smul ℂ s)
 have l : j ∘ₗ tS = .id := bg3_lx fun f => bg3_sx <| bg3_lx fun e => by
  have r : transpose (rankOne e i) h = e := by rw [bg3_tr, m, one_smul]
  exact (bg3_aP Q S e i (f.1 h)).symm.trans ((f.2 h _).symm.trans (congrArg f.1 r))
 have o : ∀ g, j ∘ₗ S.toProj.ρ g = S2.toProj.ρ g ∘ₗ j := fun g => bg3_lx fun s =>
  bg3_sx <| bg3_lx fun e => congrArg (S.toProj.ρ g s ⊗ₜ ·) <|
   bg3_lx fun v => (congrArg e (Q.ρ_ρInv_apply hβ g v)).symm
 let n := bg3_ci (X := (bg3_sh hβ b Q P (bg3_sh hβ b P Q M)).carrier) (Y := (bg3_sh hβ b P P
  M).carrier) (TensorProduct.map tS .id) (TensorProduct.map j .id)
  (ext' fun f e => congrArg (· ⊗ₜ e) congr($l f))
  (ext' fun s e => congrArg (· ⊗ₜ e) congr($k s))
  (fun g => ext' fun f (e : Dual ℂ P.V) =>
   congrArg (· ⊗ₜ[ℂ] transpose (P.ρInv g) e) congr($(bg3_ic k l (o g)) f))
  (fun a =>
   let hP : j ∘ₗ S.proj a = S2.proj a ∘ₗ j := rfl
   ext' fun (f : S2.toProj.V) (e : Dual ℂ P.V) =>
    congrArg (· ⊗ₜ[ℂ] e) congr($(bg3_ic k l hP) f))
 RightModIso.trans ⟨⟨n.hom, bg3_sx <| ext_threefold fun _ _ _ => rfl⟩,
  ⟨n.inv, bg3_sx <| ext_threefold fun _ _ _ => rfl⟩, n.hom_inv, n.inv_hom⟩
  (bg3_sm hβ b P M)
private noncomputable def bg3_si (R₁ R₂ : ProjRep G β) (V : (buildYDCat G b).Obj) (M : RightMod
 (g1Alg hβ b R₁)) : RightModIso (bg3_sh hβ b R₁ R₂ (cLMod V M)) (cLMod V (bg3_sh hβ b R₁ R₂ M)) :=
 let S := bg3_mg hβ R₁ M; let D := bg3_mg hβ R₁ (cLMod V M)
 let B := V.1.toProj.V; let F := M.carrier.1.toProj.V; let r := finBasis ℂ B
 let n : B ⊗[ℂ] S.toProj.V →ₗ[ℂ] D.toProj.V := lift ⟨⟨fun v => ⟨⟨fun k => ⟨mk ℂ B F v ∘ₗ k.1,
      fun e f => congrArg (v ⊗ₜ ·) (k.2 e f)⟩,
     fun _ _ => bg3_sx <| bg3_lx fun _ => tmul_add _ _ _⟩,
     fun _ _ => bg3_sx <| bg3_lx fun _ => tmul_smul _ _ _⟩,
   fun _ _ => bg3_lx fun _ => bg3_sx <| bg3_lx fun _ => add_tmul _ _ _⟩,
   fun _ _ => bg3_lx fun _ => bg3_sx <| bg3_lx fun _ => smul_tmul' _ _ _⟩
 let o := fun i => (lid ℂ F).toLinearMap ∘ₗ TensorProduct.map (r.coord i) .id
 let s : Fin (finrank ℂ B) → D.toProj.V → S.toProj.V := fun i j => ⟨o i ∘ₗ j.1, fun e f =>
  (congrArg (o i) (j.2 e f)).trans congr($(ext' (g := o i ∘ₗ (TensorProduct.map .id M.act.1 ∘ₗ
    ((assoc ℂ B F _).toLinearMap ∘ₗ (mk ℂ (B ⊗[ℂ] F) (R₁.V →ₗ[ℂ] R₁.V)).flip f)))
   (h := M.act.1 ∘ₗ ((mk ℂ F (R₁.V →ₗ[ℂ] R₁.V)).flip f ∘ₗ o i)) fun u m =>
   (M.act.1.map_smul_of_tower (r.coord i u) _).symm.trans (congrArg M.act.1 (smul_tmul' _ m
    f).symm)) (j.1 e))⟩
 let p : D.toProj.V →ₗ[ℂ] B ⊗[ℂ] S.toProj.V := ⟨⟨fun j => ∑ i, r i ⊗ₜ[ℂ] s i j,
    fun a d => (sum_congr rfl fun i _ => (congrArg (r i ⊗ₜ ·)
     (show s i (a + d) = s i a + s i d from bg3_sx <| bg3_lx fun e =>
      map_add (o i) (a.1 e) (d.1 e))).trans (tmul_add (r i) _ _)).trans sum_add_distrib⟩,
    fun c j => by
     dsimp only [RingHom.id_apply]; exact (sum_congr rfl fun i _ => (congrArg (r i ⊗ₜ ·)
      (show s i (c • j) = c • s i j from bg3_sx <| bg3_lx fun e =>
       map_smul (o i) c (j.1 e))).trans (tmul_smul (R := ℂ) c (r i) _)).trans smul_sum.symm⟩
 have hli : p ∘ₗ n = .id := ext' fun v k => by
  have h : ∀ i, s i (n (v ⊗ₜ k)) = r.coord i v • k := fun _ => bg3_sx rfl
  simp only [p, comp_apply, coe_mk, AddHom.coe_mk, h, ← smul_tmul, ← sum_tmul, coord_apply,
   r.sum_repr, id_apply]
 have z : n ∘ₗ p = .id := bg3_lx fun j => bg3_sx <| bg3_lx fun e => by
  have hl : (∑ i, mk ℂ B F (r i) ∘ₗ o i) = .id := ext' fun u m => by
   simp only [o, LinearMap.sum_apply, comp_apply, map_tmul, id_apply, LinearEquiv.coe_coe, lid_tmul,
    mk_apply, ← smul_tmul, ← sum_tmul, coord_apply, r.sum_repr]
  have hs : (n (p j)).1 = ∑ i, (n (r i ⊗ₜ s i j)).1 := (congrArg (Submodule.subtype _) (map_sum n
   (fun i => r i ⊗ₜ s i j) univ)).trans (map_sum (Submodule.subtype _) _ univ)
  exact congr($hs e).trans ((LinearMap.sum_apply univ _ e).trans ((LinearMap.sum_apply univ (fun i
   => mk ℂ B F (r i) ∘ₗ o i) (j.1 e)).symm.trans congr($hl (j.1 e))))
 let C := Dual ℂ R₂.V; let q := assoc ℂ B S.toProj.V C
 let l := TensorProduct.map n (.id : C →ₗ[ℂ] C) ∘ₗ q.symm.toLinearMap
 let fL := q.toLinearMap ∘ₗ TensorProduct.map p (.id : C →ₗ[ℂ] C)
 have hfl : fL ∘ₗ l = .id := bg3_eR fun v k e => congrArg (fun x => q (x ⊗ₜ e)) congr($hli (v ⊗ₜ k))
 have hlf : l ∘ₗ fL = .id := ext' fun (j : D.toProj.V) (e : C) => (congrArg (TensorProduct.map n
  (.id : C →ₗ[ℂ] C)) (q.symm_apply_apply (p j ⊗ₜ e))).trans
   (congrArg (· ⊗ₜ[ℂ] e) congr($z j))
 let A := bg3_sh hβ b R₁ R₂ M; let E := bg3_sh hβ b R₁ R₂ (cLMod V M)
 let t := bg3_ci (X := (cLMod V A).carrier) (Y := E.carrier) l fL hfl hlf (fun g => ext' fun v w =>
   let m := mk ℂ B A.carrier.1.toProj.V v
   congr($(ext' (g := l ∘ₗ ((ydTensor V.1 A.carrier.1).toProj.ρ g ∘ₗ m)) (h := E.carrier.1.toProj.ρ
    g ∘ₗ (l ∘ₗ m)) fun _ _ => rfl) w))
  fun a => ext' fun v w =>
   let m := mk ℂ B A.carrier.1.toProj.V v
   congr($(ext' (g := l ∘ₗ ((ydTensor V.1 A.carrier.1).proj a ∘ₗ m)) (h := E.carrier.1.proj a ∘ₗ (l
    ∘ₗ m)) fun k e => by
    have hl : (ydTensor V.1 A.carrier.1).proj a (v ⊗ₜ (k ⊗ₜ e)) = ∑ x : G, V.1.proj x v ⊗ₜ (S.proj
     (x⁻¹ * a) k ⊗ₜ e) := ydTpTmul V.1 A.carrier.1 a v _
    have h1 : l ((ydTensor V.1 A.carrier.1).proj a (v ⊗ₜ (k ⊗ₜ e))) = (∑ x : G, n (V.1.proj x v ⊗ₜ
     S.proj (x⁻¹ * a) k)) ⊗ₜ[ℂ] e := by
     rw [hl]; exact (map_sum l _ univ).trans (sum_tmul _ _ _).symm
    refine h1.trans (congrArg (· ⊗ₜ e) <| bg3_sx <| bg3_lx fun y => ?_)
    exact (congrFun (congrArg DFunLike.coe (map_sum (Submodule.subtype _) (fun x => n (V.1.proj x v
     ⊗ₜ S.proj (x⁻¹ * a) k)) univ)) y).trans ((LinearMap.sum_apply univ _ y).trans (ydTpTmul V.1
     M.carrier.1 a v (k.1 y)).symm)) w)
 { hom := ⟨t.inv, bg3_sx (by
    let E2 := R₂.V →ₗ[ℂ] R₂.V; let a1 : ((B ⊗[ℂ] (S.toProj.V ⊗[ℂ] C)) ⊗[ℂ] E2) →ₗ[ℂ] _ :=
     (cLMod V A).act.1
    change a1 ∘ₗ TensorProduct.map fL (.id : E2 →ₗ[ℂ] E2) = fL ∘ₗ bg3_aL R₂ D
    refine ext_threefold fun (j : D.toProj.V) (e : C) (f : E2) => ?_
    have hf : ∀ β' : C, fL (j ⊗ₜ β') = ∑ i, r i ⊗ₜ[ℂ] (s i j ⊗ₜ[ℂ] β') := fun β' => by
     change q ((∑ i, r i ⊗ₜ s i j) ⊗ₜ β') = _; rw [sum_tmul, map_sum]; rfl
    change a1 (fL (j ⊗ₜ e) ⊗ₜ f) = fL (j ⊗ₜ transpose f e)
    rw [hf, hf, sum_tmul, map_sum]; rfl)⟩
   inv := ⟨t.hom, bg3_sx (show bg3_aL R₂ D ∘ₗ TensorProduct.map l (.id : (R₂.V →ₗ[ℂ] R₂.V) →ₗ[ℂ] _)
    = l ∘ₗ (cLMod V A).act.1 from bg3_eM fun _ _ _ _ => rfl)⟩
   hom_inv := t.inv_hom, inv_hom := t.hom_inv }
private lemma bg3_rn (P Q : ProjRep G β) (hQ : Q.IsNonzero) {M N : RightMod (g1Alg hβ b P)} (f :
 RightModHom M N) : (bg3_sH hβ b Q P (bg3_sH hβ b P Q f)).comp (bg3_rd hβ b P Q hQ N).hom = (bg3_rd
 hβ b P Q hQ M).hom.comp f :=
 bg3_rx <| ext' fun d (a : Dual ℂ P.V) => by
  let rM := (bg3_rd hβ b P Q hQ M).hom.hom.1; let rN := (bg3_rd hβ b P Q hQ N).hom.hom.1
  let sF := (bg3_sH hβ b Q P (bg3_sH hβ b P Q f)).hom.1; let j := finBasis ℂ Q.V
  let c := j ⟨0, hQ⟩; let e := j.coord ⟨0, hQ⟩
  let i : (bg3_mg hβ P M).toProj.V ⊗[ℂ] Dual ℂ Q.V →ₗ[ℂ] (bg3_mg hβ P N).toProj.V ⊗[ℂ] Dual ℂ Q.V
   := (bg3_sH hβ b P Q f).hom.1
  let l : (bg3_mg hβ P M).toProj.V →ₗ[ℂ] M.carrier.1.toProj.V :=
   ⟨⟨(·.1 a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let k : (bg3_mg hβ P N).toProj.V →ₗ[ℂ] N.carrier.1.toProj.V :=
   ⟨⟨(·.1 a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hl : rN (sF (d ⊗ₜ[ℂ] a)) = (k ∘ₗ (bg3_pr c ∘ₗ i)) (d.1 e) := rfl
  have hr : f.hom.1 (rM (d ⊗ₜ[ℂ] a)) = (f.hom.1 ∘ₗ (l ∘ₗ bg3_pr c)) (d.1 e) := rfl
  exact hl.trans (congr($(ext' (g := k ∘ₗ (bg3_pr c ∘ₗ i)) (h := f.hom.1 ∘ₗ (l ∘ₗ bg3_pr c))
   fun z2 qd => by change _ = f.hom.1 (qd c • z2.1 a); rw [map_smul]; rfl) (d.1 e)).trans
   hr.symm)
end
private noncomputable def g1MEq (hβ : IsNormTwoCocycle β) (b : Bool) (R₁ R₂ : ProjRep G β) (h₁ :
 R₁.IsNonzero) (h₂ : R₂.IsNonzero) : ModuleCatEquiv (g1Alg hβ b R₁) (g1Alg hβ b R₂) :=
 mkMCE (bg3_sh hβ b R₁ R₂) (bg3_sh hβ b R₂ R₁) (bg3_sH hβ b R₁ R₂) (bg3_sH hβ b R₂ R₁) (fun _ =>
  bg3_rx map_id) (fun _ _ => bg3_rx <| ext' fun _ _ => rfl)
  (fun f g => bg3_rx <| ext' fun a d => add_tmul (bg3_fc f a) (bg3_fc g a) d)
  (fun c f => bg3_rx <| ext' fun a d => smul_tmul' c (bg3_fc f a) d) (fun _ => bg3_rx map_id)
  (fun _ _ => bg3_rx <| ext' fun _ _ => rfl)
  (fun f g => bg3_rx <| ext' fun a d => add_tmul (bg3_fc f a) (bg3_fc g a) d)
  (fun c f => bg3_rx <| ext' fun a d => smul_tmul' c (bg3_fc f a) d)
  (fun M => (bg3_rd hβ b R₁ R₂ h₂ M).symm) (fun f => bg3_ri (bg3_rd hβ b R₁ R₂ h₂ _).symm (bg3_rd hβ
  b R₁ R₂ h₂ _).symm (bg3_rn hβ b R₁ R₂ h₂ f).symm) (bg3_rd hβ b R₂ R₁ h₁) (bg3_rn hβ b R₂ R₁ h₁)
  (bg3_si hβ b R₁ R₂) (fun _ _ => bg3_ri (bg3_si hβ b R₁ R₂ _ _) (bg3_si hβ b R₁ R₂ _ _)
   (bg3_rx <| bg3_eR fun _ _ _ => rfl))
  (fun V W M =>
   let B := buildYDCat G b; let iV := bg3_si hβ b R₁ R₂ V (cLMod W M)
   let iW := bg3_si hβ b R₁ R₂ W M; let e := bg3_si hβ b R₁ R₂ (B.tensor V W) M
   let p1 := bg3_sH hβ b R₁ R₂ (cLAsc V W M); let p3 := cLAsc V W (bg3_sh hβ b R₁ R₂ M)
   let q := iV.trans (cLIso V iW); let SV := (bg3_sh hβ b R₁ R₂ M).carrier.1.toProj.V
   bg3_ri e q <| bg3_rx <| ext_threefold fun (v : V.1.toProj.V) (w : W.1.toProj.V) (z : SV) =>
    let m := mk ℂ (V.1.toProj.V ⊗[ℂ] W.1.toProj.V) SV (v ⊗ₜ[ℂ] w)
    congr($(ext' (g := (p1.hom.1 ∘ₗ e.inv.hom.1) ∘ₗ m) (h := (q.inv.hom.1 ∘ₗ p3.hom.1) ∘ₗ m) fun
     (_ : (bg3_mg hβ R₁ M).toProj.V) (_ : Dual ℂ R₂.V) => rfl) z))
  (fun M =>
   let iU := bg3_si hβ b R₁ R₂ (buildYDCat G b).unit M
   ((RightModHom.comp_id _).symm.trans <| bg3_ri iU (.refl _) <|
    (bg3_rx <| bg3_eR fun (c : ℂ) a d => (smul_tmul' c a d).symm).trans
     (RightModHom.comp_id _).symm).symm)
end
private lemma bg3_nm {G : Type} [Group G] {b a : G → G → ℂ} (h₁ : IsNormTwoCocycle b) (h₂ :
 IsNormTwoCocycle a) : IsNormTwoCocycle fun g h => b g h * a g h :=
 ⟨fun g h => mul_ne_zero (h₁.1 g h) (h₂.1 g h), fun g => ⟨by simp only [(h₁.2.1 g).1, (h₂.2.1 g).1,
  mul_one],
   by simp only [(h₁.2.1 g).2, (h₂.2.1 g).2, mul_one]⟩,
  fun g h k => by rw [mul_mul_mul_comm, h₁.2.2, h₂.2.2, mul_mul_mul_comm]⟩
private lemma bg3_ni {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) :
 IsNormTwoCocycle fun g h => (β g h)⁻¹ :=
 ⟨fun g h => inv_ne_zero (hβ.1 g h),
  fun g => ⟨by simp only [(hβ.2.1 g).1, inv_one], by simp only [(hβ.2.1 g).2, inv_one]⟩,
  fun g h k => by rw [← mul_inv, ← mul_inv, hβ.2.2 g h k]⟩
private noncomputable def bg3_pT {G : Type} [Group G] {b a : G → G → ℂ} (R₁ : ProjRep G b) (R₂ :
 ProjRep G a) : ProjRep G fun g h => b g h * a g h :=
 ⟨(R₁.V ⊗[ℂ] R₂.V), inferInstance, inferInstance, inferInstance,
  fun g => TensorProduct.map (R₁.ρ g) (R₂.ρ g), by rw [R₁.map_one, R₂.map_one, map_id],
  fun g h => by
   dsimp only; rw [← map_comp, R₁.map_mul, R₂.map_mul, map_smul_left, map_smul_right, smul_smul]⟩
private lemma bg3_tN {G : Type} [Group G] {β1 β2 : G → G → ℂ} {R₁ : ProjRep G β1} {R₂ : ProjRep G
 β2} (h₁ : R₁.IsNonzero) (h₂ : R₂.IsNonzero) : (bg3_pT R₁ R₂).IsNonzero := by
 change 0 < finrank ℂ (R₁.V ⊗[ℂ] R₂.V); rw [finrank_tensorProduct]; exact Nat.mul_pos h₁ h₂
private lemma bg3_dN {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) {R : ProjRep G
 β} (hR : R.IsNonzero) : (prDual hβ R).IsNonzero := by
 change 0 < finrank ℂ (Dual ℂ R.V); rwa [Subspace.dual_finrank_eq]
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
private lemma bg3_b1 (X Y : GradedProjRep G (fun _ _ => 1)) (h : ∀ g (x : X.toProj.V), X.proj g x ≠
 0 → ∀ y, Y.toProj.ρ g y = y) (x : X.toProj.V) (y : Y.toProj.V) : (ydBraid X Y).1 (x ⊗ₜ[ℂ] y) = y
 ⊗ₜ[ℂ] x := by
 refine (ydBraid_apply X Y x y).trans ((sum_congr (g := fun g => y ⊗ₜ[ℂ] X.proj g x) rfl fun g _ =>
  ?_).trans ?_)
 · by_cases a : X.proj g x = 0
   · simp only [a, tmul_zero]
   · rw [h g x a]
 · rw [← tmul_sum, bg3_ps]
private lemma bg3_b2 (X Y : GradedProjRep G (fun _ _ => 1)) (h : ∀ g (x : X.toProj.V), X.proj g x ≠
 0 → ∀ y, Y.toProj.ρ g⁻¹ y = y) (y : Y.toProj.V) (x : X.toProj.V) : (ydBraidInv X Y).1 (y ⊗ₜ[ℂ] x) =
 x ⊗ₜ[ℂ] y := by
 refine (LinearMap.sum_apply univ (fun g => TensorProduct.map (X.proj g) (Y.toProj.ρ g⁻¹) ∘ₗ
  (TensorProduct.comm ℂ Y.toProj.V X.toProj.V).toLinearMap) (y ⊗ₜ x)).trans ((sum_congr (g := fun g
  => X.proj g x ⊗ₜ[ℂ] y) rfl fun g _ => ?_).trans ?_)
 · dsimp only [comp_apply, TensorProduct.comm_tmul, LinearEquiv.coe_coe, map_tmul]
   by_cases a : X.proj g x = 0
   · simp only [a, zero_tmul]
   · rw [h g x a]
 · rw [← sum_tmul, bg3_ps]
private lemma bg3_gs (hβ : IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) (g : G) (f : R.V →ₗ[ℂ]
 R.V) (hne : (g1Alg hβ b R).carrier.1.proj g f ≠ 0) : g = 1 := by
 classical
 by_contra hg; exact hne ((g1PApp hβ b R g f).trans (if_neg hg))
private lemma bg3_om (hβ : IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) (c a : R.V →ₗ[ℂ] R.V) :
 (opAlg (g1Alg hβ b R)).mul.1 (c ⊗ₜ[ℂ] a) = a ∘ₗ c ∧ (revOpAlg (g1Alg hβ b R)).mul.1 (c ⊗ₜ[ℂ] a) = a
 ∘ₗ c := by
 let A := g1Alg hβ b R
 refine ⟨congrArg A.mul.1 <| bg3_b1 A.carrier.1 A.carrier.1 (fun g f h _ => by
   rw [bg3_gs hβ b R g f h, A.carrier.1.toProj.map_one]; rfl) c a,
  congrArg A.mul.1 <| bg3_b2 A.carrier.1 A.carrier.1 (fun g f h _ => by
   rw [bg3_gs hβ b R g f h, inv_one, A.carrier.1.toProj.map_one]; rfl) c a⟩
private noncomputable def bg3_ti {β1 v : G → G → ℂ} (h₁ :
 IsNormTwoCocycle β1) (h₂ : IsNormTwoCocycle v) (b : Bool) (R₁ : ProjRep G β1) (R₂ : ProjRep G v) :
 AlgIso (tensorAlg (g1Alg h₁ b R₁) (g1Alg h₂ b R₂)) (g1Alg (bg3_nm h₁ h₂) b (bg3_pT R₁ R₂)) :=
 let A := g1Alg h₁ b R₁; let B := g1Alg h₂ b R₂; let AT := g1Alg (bg3_nm h₁ h₂) b (bg3_pT R₁
  R₂)
 let t := finBasis ℂ R₁.V; let s := finBasis ℂ R₂.V
 let l : ((R₁.V →ₗ[ℂ] R₁.V) ⊗[ℂ] (R₂.V →ₗ[ℂ] R₂.V)) →ₗ[ℂ] ((R₁.V ⊗[ℂ] R₂.V) →ₗ[ℂ] (R₁.V ⊗[ℂ] R₂.V))
  := lift ⟨⟨fun f => ⟨⟨TensorProduct.map f, map_add_right f⟩, fun c => map_smul_right c f⟩, fun a d
   => bg3_lx (map_add_left a d)⟩, fun c f => bg3_lx (map_smul_left c f)⟩
 let cf := fun j1 j2 z => (lid ℂ ℂ).toLinearMap (TensorProduct.map (t.coord j1) (s.coord j2) z)
 let qp : ((R₁.V ⊗[ℂ] R₂.V) →ₗ[ℂ] (R₁.V ⊗[ℂ] R₂.V)) →ₗ[ℂ] ((R₁.V →ₗ[ℂ] R₁.V) ⊗[ℂ] (R₂.V →ₗ[ℂ] R₂.V))
  := ⟨⟨fun F => ∑ i1, ∑ j1, ∑ i2, ∑ j2, cf j1 j2 (F (t i1 ⊗ₜ s i2)) • (rankOne (t.coord i1) (t j1)
     ⊗ₜ[ℂ] rankOne (s.coord i2) (s j2)),
    fun _ _ => by simp only [cf, LinearMap.add_apply, map_add, add_smul, sum_add_distrib]⟩,
   fun _ _ => by
    simp only [cf, LinearMap.smul_apply, map_smul, smul_assoc, smul_sum, RingHom.id_apply]⟩
 have hsc : ∀ {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  (a d : ℂ) (x : U) (y : W), (a * d) • (x ⊗ₜ[ℂ] y) = (a • x) ⊗ₜ[ℂ] (d • y) :=
  fun a d x y => by rw [mul_smul, ← tmul_smul, ← smul_tmul']
 have hψl : qp ∘ₗ l = .id := ext' fun r o => by
  have hf : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
   (e : Basis (Fin (finrank ℂ W)) ℂ W) (f : W →ₗ[ℂ] W), ∑ i, ∑ j, e.coord j (f (e i)) • rankOne
   (e.coord i) (e j) = f := fun e f => bg3_lx fun w =>
   by
    simp only [rankOne, LinearMap.sum_apply, LinearMap.smul_apply, smulRight_apply, coord_apply,
     smul_comm _ (e.repr w _), ← smul_sum, e.sum_repr]
    conv_rhs => rw [← e.sum_repr w, map_sum]
    simp only [map_smul]
  simp only [qp, l, cf, comp_apply, coe_mk, AddHom.coe_mk, lift.tmul, map_tmul, LinearEquiv.coe_coe,
   lid_tmul, smul_eq_mul, id_apply, hsc, ← tmul_sum, ← sum_tmul, hf t r, hf s o]
 have hφqp : l ∘ₗ qp = .id := bg3_lx fun F => ext' fun n m => by
  have hc : ∀ z, ∑ j1, ∑ j2, cf j1 j2 z • (t j1 ⊗ₜ[ℂ] s j2) = z := fun z => z.induction_on (by simp
   only [cf, map_zero, zero_smul, sum_const_zero])
   (fun u1 u2 => by simp only [cf, map_tmul, LinearEquiv.coe_coe, lid_tmul,
    smul_eq_mul, hsc, ← tmul_sum, ← sum_tmul, coord_apply, t.sum_repr, s.sum_repr])
   fun _ _ p q => by simp only [cf, map_add, add_smul, sum_add_distrib, p, q]
  have hs2 : ∀ (c a d : ℂ) (x : R₁.V) (y : R₂.V), c • ((a • x) ⊗ₜ[ℂ] (d • y)) = (a * d) • (c • (x
   ⊗ₜ[ℂ] y)) := fun c a d x y => by
   rw [← hsc, smul_comm]
  simp only [qp, l, comp_apply, coe_mk, AddHom.coe_mk, map_sum, map_smul, lift.tmul,
   LinearMap.sum_apply, LinearMap.smul_apply, map_tmul, rankOne, smulRight_apply, id_apply, hs2]
  refine (sum_congr rfl fun _ _ => sum_comm).trans ?_
  simp only [← smul_sum, hc, ← map_smul, ← map_sum, hsc, ← tmul_sum, ← sum_tmul, coord_apply,
   t.sum_repr, s.sum_repr]
 { toIso := bg3_ci (X := (tensorAlg A B).carrier) (Y := AT.carrier) l qp hψl hφqp
    (fun g => ext' fun r o => ext' fun n m => by
     have hi : (bg3_pT R₁ R₂).ρInv g (n ⊗ₜ m) = R₁.ρInv g n ⊗ₜ R₂.ρInv g m := by
      change (β1 g g⁻¹ * v g g⁻¹)⁻¹ • (R₁.ρ g⁻¹ n ⊗ₜ[ℂ] R₂.ρ g⁻¹ m) = _
      rw [mul_inv_rev, mul_comm, hsc]; rfl
     change _ = TensorProduct.map (R₁.ρ g) (R₂.ρ g) (TensorProduct.map r o
      ((bg3_pT R₁ R₂).ρInv g (n ⊗ₜ m))); rw [hi]; rfl)
    fun a => by
     classical
     refine bg3_g0 (U := (ydTensor A.carrier.1 B.carrier.1).toProj.V) (W := AT.carrier.1.toProj.V) l
      (fun c => ext' fun u w => (bg3_tR A.carrier.1 B.carrier.1
      (bg3_gp h₂ b R₂) c u w).trans <| by
      rw [bg3_gp h₁ b R₁]; by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte, id_apply,
       LinearMap.zero_apply, zero_tmul] <;> rfl) (bg3_gp _ b _) a
   map_mul :=
    let C := (R₁.V →ₗ[ℂ] R₁.V) ⊗[ℂ] (R₂.V →ₗ[ℂ] R₂.V)
    bg3_sx <| ext_threefold fun (r : R₁.V →ₗ[ℂ] R₁.V) (o : R₂.V →ₗ[ℂ] R₂.V) (y : C) =>
     congr($(ext' (g := (l ∘ₗ (tensorAlg A B).mul.1) ∘ₗ mk ℂ C C (r ⊗ₜ o)) (h := (AT.mul.1 ∘ₗ
      TensorProduct.map l l) ∘ₗ mk ℂ C C (r ⊗ₜ o)) fun g1 g2 =>
      by
       have hb := bg3_b1 B.carrier.1 A.carrier.1 (fun k f h _ => by
        rw [bg3_gs h₂ b R₂ k f h, A.carrier.1.toProj.map_one]; rfl) o g1
       change l (TensorProduct.map A.mul.1 B.mul.1 ((assoc ℂ _ _ _).symm (r ⊗ₜ assoc ℂ _ _ _
        ((ydBraid B.carrier.1 A.carrier.1).1 (o ⊗ₜ g1) ⊗ₜ g2)))) = _
       rw [hb]; exact map_comp r o g1 g2) y)
   map_one := bg3_sx <| bg3_lx fun (c : ℂ) =>
    let u : ℂ →ₗ[ℂ] _ := l ∘ₗ (tensorAlg A B).one.1; let v : ℂ →ₗ[ℂ] _ := AT.one.1
    ((congrArg u (mul_one c).symm).trans (_root_.map_smul u c (1 : ℂ))).trans <|
     (congrArg (c • ·) <| ext' fun n m => by
      change (l (((1 : ℂ) • .id) ⊗ₜ[ℂ] ((1 : ℂ) • .id))) (n ⊗ₜ m) =
       (1 : ℂ) • (n ⊗ₜ m); simp only [one_smul]; rfl).trans
     ((_root_.map_smul v c (1 : ℂ)).symm.trans (congrArg v (mul_one c))) }
private noncomputable def bg3_oi (hβ :
 IsNormTwoCocycle β) (b : Bool) (R : ProjRep G β) : AlgIso (opAlg (g1Alg hβ b R)) (g1Alg (bg3_ni hβ)
 b (prDual hβ R)) × AlgIso (revOpAlg (g1Alg hβ b R)) (g1Alg (bg3_ni hβ) b (prDual hβ R)) :=
 let A := g1Alg hβ b R; let AD := g1Alg (bg3_ni hβ) b (prDual hβ R)
 let l : (R.V →ₗ[ℂ] R.V) →ₗ[ℂ] Dual ℂ R.V →ₗ[ℂ] Dual ℂ R.V := ⟨⟨transpose, fun a d => bg3_lx fun e
   => bg3_lx fun w => e.map_add (a w) (d w)⟩,
  fun c f => bg3_lx fun e => bg3_lx fun w => e.map_smul c (f w)⟩
 have m : Injective l := fun _ _ h => bg3_lx fun w => (finBasis ℂ R.V).ext_elem fun i => congr($h
  ((finBasis ℂ R.V).coord i) w)
 let j := LinearEquiv.ofBijective l ⟨m, (injective_iff_surjective_of_finrank_eq_finrank <| by
  simp only [finrank_linearMap, finrank_self, mul_one]).1 m⟩
 let k := bg3_ci (X := A.carrier) (Y := AD.carrier) j.toLinearMap j.symm.toLinearMap (bg3_lx
  j.symm_apply_apply) (bg3_lx j.apply_symm_apply) (fun g => bg3_lx fun (f : R.V →ₗ[ℂ] _) => bg3_lx
  fun (e : Dual ℂ R.V) => bg3_lx fun v => by
   have hs : β g g⁻¹ = β g⁻¹ g := by
    simpa only [mul_inv_cancel, inv_mul_cancel, (hβ.2.1 g).1, (hβ.2.1 g).2, mul_one] using hβ.2.2 g
     g⁻¹ g
   let w : R.V := f (R.ρInv g v)
   have hw : R.ρInv g⁻¹ w = (β g⁻¹ g)⁻¹ • R.ρ g w := by dsimp [ProjRep.ρInv]; rw [inv_inv]
   change e (R.ρ g w) = (β g g⁻¹)⁻¹⁻¹ * e (R.ρInv g⁻¹ w)
   rw [inv_inv, hs, hw, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hβ.1 g⁻¹ g)])
  (fun a => by
   classical
   rw [bg3_gp hβ b R, bg3_gp _ b _]; split_ifs
   · rfl
   · exact (comp_zero _).trans (zero_comp _).symm)
 have n : (buildYDCat G b).comp A.one k.hom = AD.one :=
  bg3_sx <| bg3_lx fun (c : ℂ) => bg3_lx fun (e : Dual ℂ R.V) => bg3_lx (e.map_smul c)
 (⟨k, bg3_sx <| ext' fun (a : R.V →ₗ[ℂ] _) (d : R.V →ₗ[ℂ] _) =>
   congrArg j (bg3_om hβ b R a d).1, n⟩,
  ⟨k, bg3_sx <| ext' fun (a : R.V →ₗ[ℂ] _) (d : R.V →ₗ[ℂ] _) =>
   congrArg j (bg3_om hβ b R a d).2, n⟩)
end
private noncomputable def cobRep {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) (c :
 G → ℂ) (hc0 : ∀ g, c g ≠ 0) (hc : ∀ g h, β g h = c g * c h * (c (g * h))⁻¹) : ProjRep G β :=
 ⟨ℂ, inferInstance, inferInstance, inferInstance, fun g => c g • LinearMap.id, by
   have a := hc 1 1; rw [mul_one, (hβ.2.1 1).1, mul_assoc, mul_inv_cancel₀ (hc0 1), mul_one] at a
   rw [← a, one_smul], fun g h => bg3_lx fun z => by
   simp only [comp_apply, LinearMap.smul_apply, id_apply, smul_eq_mul, hc g h]; field_simp [hc0 (g *
    h)]⟩
section
variable {G : Type} [Group G] [Fintype G] {β : G → G → ℂ}
private noncomputable def bg3_ui (hβ : IsNormTwoCocycle β) (b : Bool) (c : G → ℂ) (hc0 : ∀ g, c g ≠
 0) (hc : ∀ g h, β g h = c g * c h * (c (g * h))⁻¹) : AlgIso (g1Alg hβ b (cobRep hβ c hc0 hc))
 (unitAlg (buildYDCat G b)) :=
 let R := cobRep hβ c hc0 hc; let ev : (ℂ →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := applyₗ 1
 let inc : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := smulRight (.id : ℂ →ₗ[ℂ] ℂ) .id
 have d : ∀ (f : ℂ →ₗ[ℂ] ℂ) z, f z = z * f 1 := fun f z => by
  simpa only [smul_eq_mul, mul_one] using f.map_smul z 1
 { toIso := bg3_ci (X := (g1Alg hβ b R).carrier) (Y := (unitAlg (buildYDCat G b)).carrier) ev inc
    (bg3_lx fun (f : ℂ →ₗ[ℂ] ℂ) => bg3_lx fun (z : ℂ) => (mul_comm _ z).trans (d f z).symm)
    (bg3_lx fun x : ℂ => show x * (1 : ℂ) = x from mul_one x)
    (fun g => bg3_lx fun (f : ℂ →ₗ[ℂ] ℂ) =>
    by
     let u : ℂ := R.ρInv g (1 : ℂ); change c g * f u = f 1
     rw [d f u, ← mul_assoc, show c g * u = 1 from R.ρ_ρInv_apply hβ g (1 : ℂ), one_mul])
    (fun a => by
     classical
     change ev ∘ₗ _ = (ydUnit G).proj a ∘ₗ ev; rw [bg3_gp hβ b R, bg3_uP (G := G)]; split_ifs
     · rfl
     · exact (comp_zero _).trans (zero_comp _).symm)
   map_mul := bg3_sx <| ext' fun (f1 : ℂ →ₗ[ℂ] ℂ) (f2 : ℂ →ₗ[ℂ] ℂ) =>
    (d f1 (f2 1)).trans (mul_comm _ _)
   map_one := bg3_sx <| bg3_lx fun c : ℂ => show c * (1 : ℂ) = c from mul_one c }
omit [Fintype G] in
private lemma bg3_c1 (hβ : IsNormTwoCocycle β) : IsCoboundary β
 ↔ ∃ R : ProjRep G β, finrank ℂ R.V = 1 :=
 ⟨fun ⟨c, a, hc⟩ => ⟨cobRep hβ c a hc, finrank_self ℂ⟩, fun ⟨R, h1⟩ => by
  let e := finBasisOfFinrankEq ℂ R.V h1; let c : G → ℂ := fun g => e.coord 0 (R.ρ g (e 0))
  have hρ : ∀ g, R.ρ g (e 0) = c g • e 0 := fun g => by
   simpa only [Fin.sum_univ_one, coord_apply, c] using (e.sum_repr (R.ρ g (e 0))).symm
  have a : ∀ g, c g ≠ 0 := fun g hg => e.ne_zero 0 <| by
   simpa only [R.ρInv_ρ_apply hβ, hg, zero_smul, map_zero] using congrArg (R.ρInv g) (hρ g)
  refine ⟨c, a, fun g h => ?_⟩
  have q : c h * c g = β g h * c (g * h) := by
   simpa only [comp_apply, LinearMap.smul_apply, hρ, map_smul, smul_smul, repr_self,
    Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one] using congrArg (fun u => e.repr u 0)
    congr($(R.map_mul g h) (e 0))
  exact ((mul_inv_eq_iff_eq_mul₀ (a _)).2 ((mul_comm _ _).trans q)).symm⟩
section
variable (hβ : IsNormTwoCocycle β) (b : Bool)
private lemma g1Az (R : ProjRep G β) (hR : R.IsNonzero) :
 (g1Alg hβ b R).IsAzumaya := by
 let A := g1Alg hβ b R; let o := bg3_oi hβ b R
 have d : (0 : ℕ) < finrank ℂ ℂ := (finrank_self ℂ).symm ▸ Nat.zero_lt_one
 have c : ∀ g h, (β g h)⁻¹ * β g h = (1 : ℂ) * 1 * 1⁻¹ := fun g h => by
  simp only [inv_mul_cancel₀ (hβ.1 g h), mul_one, inv_one]
 have a : ∀ g h, β g h * (β g h)⁻¹ = (1 : ℂ) * 1 * 1⁻¹ := fun g h => by
  simp only [mul_inv_cancel₀ (hβ.1 g h), mul_one, inv_one]
 exact ⟨opAlg A, revOpAlg A, tensorAlg (opAlg A) A, tensorAlg A (revOpAlg A), unitAlg (buildYDCat G
  b), isOp_op A, isROp_rOp A, isTA_tA _ _, isTA_tA _ _, isUA_uA _,
  meqTrans (meqIso <| (tAlgCgr o.1 (.refl A)).trans (bg3_ti _ hβ b _ R)) <|
   meqTrans ⟨g1MEq _ b _ (cobRep (bg3_nm (bg3_ni hβ) hβ) (fun _ => 1) (fun _ => one_ne_zero) c)
    (bg3_tN (bg3_dN hβ hR) hR) d⟩ (meqIso <| bg3_ui _ b _ _ c),
  meqTrans (meqIso <| (tAlgCgr (.refl A) o.2).trans (bg3_ti hβ _ b R _)) <|
   meqTrans ⟨g1MEq _ b _ (cobRep (bg3_nm hβ (bg3_ni hβ)) (fun _ => 1) (fun _ => one_ne_zero) a)
    (bg3_tN hR (bg3_dN hβ hR)) d⟩ (meqIso <| bg3_ui _ b _ _ a)⟩
private lemma g1Cls (R : ProjRep G β) (hR : R.IsNonzero) (Y :
 AlgObj (buildYDCat G b)) (hMY : MoritaEquiv (g1Alg hβ b R) Y) : ∃ (S : GradedProjRep G β) (hok : b
 = true → S.proj 1 = LinearMap.id), S.toProj.IsNonzero ∧ Nonempty (AlgIso Y (gEndAlg hβ b S hok)) :=
 by
 rcases hMY with ⟨F⟩; rcases yonedaRec F with ⟨M, la, hb, hu, hs0⟩
 let S := bg3_mg hβ R M; have hok := bg3_mo hβ R M; let B := buildYDCat G b
 let C := S.toProj.V →ₗ[ℂ] S.toProj.V; let D := Dual ℂ R.V
 let N := bg3_sr hβ b R S hok; let i := bg3_sm hβ b R M; let E := gEndAlg hβ b S hok
 let eR := finBasis ℂ R.V; let v0 := eR ⟨0, hR⟩; let l := eR.coord ⟨0, hR⟩
 have hav : l v0 = 1 := by
  simp only [l, v0, coord_apply, repr_self, single_eq_same]
 let aL : (C ⊗[ℂ] (S.toProj.V ⊗[ℂ] D)) →ₗ[ℂ] _ := lift ⟨⟨fun f => TensorProduct.map f .id, fun a d
  => map_add_left a d .id⟩, fun c f => map_smul_left c f .id⟩
 let aE : RightModHom (cLMod E.carrier N) N := ⟨⟨aL, fun g => bg3_eR fun (f : C) s j => congrArg
  (fun u => S.toProj.ρ g (f u) ⊗ₜ _) (S.toProj.ρInv_ρ_apply hβ g s), fun a => bg3_eR fun (f : C) s j
     => by
     classical
     have hs : ∀ h : G, (show C from (bg3_ge hβ S).proj h f) (S.proj (h⁻¹ * a) s) =
      S.proj a (f (S.proj (h⁻¹ * a) s)) := fun h => (bg3_ga hβ S h f _).trans <| by
      rw [bg3_ss (h⁻¹ * a) fun x hx => by rw [ydPApp, if_neg hx,
       map_zero, map_zero], ydPApp, if_pos rfl, mul_inv_cancel_left]
     change aL ((ydTensor E.carrier.1 N.carrier.1).proj a (f ⊗ₜ (s ⊗ₜ j))) = S.proj a (f s) ⊗ₜ j
     rw [ydTpTmul E.carrier.1 N.carrier.1 a f (s ⊗ₜ j)]
     refine (_root_.map_sum aL _ univ).trans ((sum_tmul univ _ j).symm.trans (congrArg (· ⊗ₜ j) ?_))
     exact ((sum_congr rfl fun h _ => hs h).trans
      (_root_.map_sum (S.proj a ∘ₗ f) _ univ).symm).trans <| congrArg (S.proj a ∘ₗ f) <|
      (Fintype.sum_equiv ⟨fun h => h⁻¹ * a, fun d => a * d⁻¹, fun _ => by group,
       fun _ => by group⟩ _ (fun d => S.proj d s) fun _ => rfl).trans (bg3_ps S s)⟩,
   bg3_sx <| bg3_eM fun _ _ _ _ => rfl⟩
 let p0 : S.toProj.V ⊗[ℂ] D →ₗ[ℂ] S.toProj.V := bg3_pr v0
 have hp0 : ∀ x, p0 (x ⊗ₜ l) = x := fun x => (congrArg (· • x) hav).trans (one_smul ℂ x)
 have hEb : ∀ V : B.Obj, Bijective fun f : B.Hom V E.carrier => (cLHom f (.id N)).comp aE := fun V
  => by
  have hθ : ∀ (k : RightModHom (cLMod V N) N) v s j, k.hom.1 (v ⊗ₜ (s ⊗ₜ j)) = p0 (k.hom.1 (v ⊗ₜ (s
   ⊗ₜ l))) ⊗ₜ[ℂ] j := fun k v s j => by
   have r : transpose (rankOne j v0) l = j := by rw [bg3_tr, hav, one_smul]
   exact (congrArg (fun u => k.hom.1 (v ⊗ₜ (s ⊗ₜ u))) r.symm).trans (congr(($k.comm).1 ((v ⊗ₜ (s ⊗ₜ
    l)) ⊗ₜ rankOne j v0)).symm.trans (bg3_aP R S j v0 _))
  refine ⟨fun f1 f2 h => bg3_sx <| bg3_lx fun v => bg3_lx fun (s : S.toProj.V) => by
    have q := congrArg p0 congr(($h).hom.1 (v ⊗ₜ (s ⊗ₜ l)))
    exact (hp0 _).symm.trans (q.trans (hp0 _)), fun k => ?_⟩
  let qL : V.1.toProj.V ⊗[ℂ] (S.toProj.V ⊗[ℂ] D) →ₗ[ℂ] S.toProj.V := p0 ∘ₗ k.hom.1
  let fn : V.1.toProj.V →ₗ[ℂ] C := ⟨⟨fun v => ⟨⟨fun s => qL (v ⊗ₜ (s ⊗ₜ l)),
      fun _ _ => by rw [add_tmul, tmul_add, map_add]⟩,
      fun c s => by change qL (v ⊗ₜ ((c • s) ⊗ₜ l)) = c • qL _; rw [← smul_tmul', tmul_smul,
       map_smul]⟩,
     fun a d => bg3_lx fun s => by change qL ((a + d) ⊗ₜ _) = qL _ + qL _; rw [add_tmul, map_add]⟩,
    fun c v => bg3_lx fun s => by change qL ((c • v) ⊗ₜ _) = c • qL _; rw [← smul_tmul', map_smul]⟩
  refine ⟨⟨fn, fun g => bg3_lx fun v => bg3_lx fun (s : S.toProj.V) => by
    let ag := transpose (R.ρ g) l
    have hg : transpose (R.ρInv g) ag = l := bg3_lx fun w => congrArg l (R.ρ_ρInv_apply hβ g w)
    have q := congr($(k.hom.2.1 g) (v ⊗ₜ (S.toProj.ρInv g s ⊗ₜ ag)))
    change k.hom.1 (V.1.toProj.ρ g v ⊗ₜ (S.toProj.ρ g (S.toProj.ρInv g s) ⊗ₜ transpose (R.ρInv g)
     ag)) = TensorProduct.map (S.toProj.ρ g) (transpose (R.ρInv g)) (k.hom.1 (v ⊗ₜ (S.toProj.ρInv g
     s ⊗ₜ ag))) at q
    rw [S.toProj.ρ_ρInv_apply hβ, hθ k v _ ag, map_tmul, hg] at q
    exact (congrArg p0 q).trans (hp0 _),
   fun a => bg3_lx fun v => bg3_lx fun (s : S.toProj.V) => by
    classical
    refine Eq.trans ?_ (bg3_ga hβ S a (fn v) s).symm
    have hs : ∀ x : G, fn (V.1.proj a v) (S.proj x s) = S.proj (a * x) (fn v (S.proj x s)) := fun x
     => by
      have q := congr($(k.hom.2.2 (a * x)) (v ⊗ₜ (S.proj x s ⊗ₜ l)))
      have hl : k.hom.1 ((ydTensor V.1 N.carrier.1).proj (a * x) (v ⊗ₜ (S.proj x s ⊗ₜ l))) = k.hom.1
       (V.1.proj a v ⊗ₜ (S.proj x s ⊗ₜ l)) := by
       rw [ydTpTmul V.1 N.carrier.1 _ v (S.proj x s ⊗ₜ l)]
       refine (_root_.map_sum k.hom.1 _ univ).trans ?_; rw [bg3_ss a fun y hy => ?_]
       · change k.hom.1 (V.1.proj a v ⊗ₜ (S.proj (a⁻¹ * (a * x)) (S.proj x s) ⊗ₜ l)) = _
         rw [inv_mul_cancel_left, ydPApp, if_pos rfl]
       · have h0 : S.proj (y⁻¹ * (a * x)) (S.proj x s) = 0 := by
          rw [ydPApp, if_neg fun e => hy (mul_right_cancel (eq_mul_of_inv_mul_eq e).symm)]
         exact (congrArg (fun u => k.hom.1 (V.1.proj y v ⊗ₜ (u ⊗ₜ l))) h0).trans
          (by rw [zero_tmul]; exact (congrArg k.hom.1 (tmul_zero _ _)).trans (map_zero _))
      change k.hom.1 ((ydTensor V.1 N.carrier.1).proj (a * x) (v ⊗ₜ (S.proj x s ⊗ₜ l))) =
       TensorProduct.map (S.proj (a * x)) .id _ at q
      rw [hl, hθ k v _ l, map_tmul, id_apply] at q; exact (congrArg p0 q).trans (hp0 _)
    exact (congrArg (fn (V.1.proj a v)) (bg3_ps S s).symm).trans ((map_sum (fn (V.1.proj a v)) _
     univ).trans (sum_congr rfl fun x _ => hs x))⟩,
   bg3_rx <| bg3_eR fun v s j => (hθ k v s j).symm⟩
 let o : RightModHom (cLMod Y.carrier N) N := (cLHom (B.id Y.carrier) i.hom).comp (la.comp i.inv)
 let H := S.toProj.V ⊗[ℂ] D; let iH : H →ₗ[ℂ] M.carrier.1.toProj.V := i.hom.hom.1
 let iI : M.carrier.1.toProj.V →ₗ[ℂ] H := i.inv.hom.1
 let laL : Y.carrier.1.toProj.V ⊗[ℂ] M.carrier.1.toProj.V →ₗ[ℂ] M.carrier.1.toProj.V := la.hom.1
 have he1 : ∀ m, iH (iI m) = m := fun m => congr(($i.inv_comp_hom).hom.1 m)
 have he2 : ∀ z, iI (iH z) = z := fun z => congr(($i.hom_comp_inv).hom.1 z)
 have hYb : ∀ V : B.Obj, Bijective fun f : B.Hom V Y.carrier => (cLHom f (.id N)).comp o := fun V =>
  by
  have st : ∀ f : B.Hom V Y.carrier, (cLHom f (.id N)).comp o = (cLHom (B.id V) i.hom).comp (((cLHom
   f (.id M)).comp la).comp i.inv) :=
   fun _ => bg3_rx <| TensorProduct.ext' fun _ _ => rfl
  simp_rw [st]
  exact Bijective.comp (g := fun p : RightModHom (cLMod V M) M => (cLHom (B.id V) i.hom).comp
   (p.comp i.inv)) ⟨fun _ _ h => i.symm.cancel_right ((cLIso V i).cancel_left h),
    fun r => ⟨(cLHom (B.id V) i.inv).comp (r.comp i.hom), bg3_rx <| ext' fun v (n : H) =>
     (congrArg (fun u => iI (iH (r.hom.1 (v ⊗ₜ u)))) (he2 n)).trans (he2 _)⟩⟩ (hb V)
 rcases (hEb Y.carrier).2 o with ⟨z2, hφ⟩; rcases (hYb E.carrier).2 aE with ⟨qp, hψ⟩
 have hcL : ∀ {U V W : B.Obj} (f : B.Hom U V) (g : B.Hom V W) (t : RightModHom (cLMod W N) N),
  (cLHom (B.comp f g) (.id N)).comp t = (cLHom f (.id N)).comp ((cLHom g (.id N)).comp t) :=
  fun _ _ _ => bg3_rx <| TensorProduct.ext' fun _ _ => rfl
 have hI : Nonempty (AlgIso Y E) := ⟨⟨⟨z2, qp,
    (hYb Y.carrier).1 <| (hcL z2 qp o).trans <| (congrArg _ hψ).trans <| hφ.trans <|
     bg3_rx <| TensorProduct.ext' fun _ _ => rfl,
    (hEb E.carrier).1 <| (hcL qp z2 aE).trans <| (congrArg _ hφ).trans <| hψ.trans <|
     bg3_rx <| TensorProduct.ext' fun _ _ => rfl⟩,
   (hEb _).1 <| (hcL Y.mul z2 aE).trans <| (congrArg _ hφ).trans <| by
    have h1 : (cLHom Y.mul (.id N)).comp o = (cLAsc Y.carrier Y.carrier N).comp ((cLHom (B.id
     Y.carrier) o).comp o) := by
     apply i.cancel_right
     have lh : ((cLHom Y.mul (.id N)).comp o).comp i.hom = (cLHom (B.id _) i.hom).comp ((cLHom Y.mul
      (.id M)).comp la) :=
      bg3_rx <| ext' fun _ (_ : H) => he1 _
     rw [lh, hs0]; refine bg3_rx <| ext_threefold fun y1 y2 (n : H) => ?_
     change laL (y1 ⊗ₜ laL (y2 ⊗ₜ iH n)) = iH (iI (laL (y1 ⊗ₜ iH (iI (laL (y2 ⊗ₜ iH n))))))
     rw [he1, he1]
    rw [h1]; refine bg3_rx <| ext_threefold fun y1 y2 (n : H) => ?_
    let oL : Y.carrier.1.toProj.V ⊗[ℂ] H →ₗ[ℂ] H := o.hom.1
    have ha : ∀ y (z : H), oL (y ⊗ₜ z) = aL (z2.1 y ⊗ₜ z) := fun y z =>
     congr(($hφ).hom.1 (y ⊗ₜ z)).symm
    let fy1 : C := z2.1 y1; let fy2 : C := z2.1 y2
    change oL (y1 ⊗ₜ oL (y2 ⊗ₜ n)) = aL ((fy1 ∘ₗ fy2) ⊗ₜ n)
    rw [ha, ha]; exact congr($(ext' (g := aL ∘ₗ (mk ℂ C H fy1 ∘ₗ (aL ∘ₗ mk ℂ C H fy2)))
     (h := aL ∘ₗ mk ℂ C H (fy1 ∘ₗ fy2)) fun _ _ => rfl) n),
   (hEb _).1 <| (hcL Y.one z2 aE).trans <| (congrArg _ hφ).trans <| by
    apply i.cancel_right
    have lh : ((cLHom Y.one (.id N)).comp o).comp i.hom = (cLHom (B.id B.unit) i.hom).comp ((cLHom
     Y.one (.id M)).comp la) :=
     bg3_rx <| ext' fun _ (_ : H) => he1 _
    rw [lh, hu]; exact bg3_rx <| bg3_eR fun (c : ℂ) s j =>
     (_root_.map_smul iH c (s ⊗ₜ j)).symm.trans (congrArg iH (smul_tmul' c s j).symm)⟩⟩
 refine ⟨S, hok, Nat.pos_of_ne_zero fun h0 => ?_, hI⟩; rcases hI with ⟨j⟩
 let _ : Subsingleton S.toProj.V := finrank_zero_iff.1 h0
 have hE0 : E.one = 0 := bg3_sx <| bg3_lx fun (_ : ℂ) => bg3_lx fun (_ : S.toProj.V) =>
  Subsingleton.elim _ _
 have hy0 : Y.one.1 (1 : ℂ) = 0 := by
  have e : Y.one = B.comp 0 j.toIso.inv := by
   rw [← hE0, ← j.map_one, B.comp_assoc, j.toIso.hom_inv, B.comp_id]
  exact congr(($e).1 (1 : ℂ)).trans (map_zero j.toIso.inv.1)
 let A := g1Alg hβ b R; let P : RightMod A := ⟨A.carrier, A.mul, A.mul_assoc, A.mul_one⟩
 let I := F.toFun P
 have hw : ∀ w : I.carrier.1.toProj.V, w = 0 := fun w => by
  have q : I.act.1 (w ⊗ₜ Y.one.1 (1 : ℂ)) = (1 : ℂ) • w := congr(($I.act_one).1 (w ⊗ₜ (1 : ℂ)))
  rw [hy0, one_smul] at q
  exact q.symm.trans ((congrArg I.act.1 (tmul_zero _ w)).trans (map_zero I.act.1))
 have hp : RightModHom.id P =
  ⟨0, bg3_sx <| ext' fun (_ : R.V →ₗ[ℂ] _) (_ : R.V →ₗ[ℂ] _) => rfl⟩ :=
  F.mapHom_inj <| bg3_rx <| bg3_lx fun _ => (hw _).trans (hw _).symm
 exact eR.ne_zero ⟨0, hR⟩ congr((show R.V →ₗ[ℂ] R.V from ($hp).hom.1 (.id : R.V →ₗ[ℂ] R.V)) v0)
private lemma g1TrivIff (R : ProjRep G β) (hR : R.IsNonzero) (U
 : AlgObj (buildYDCat G b)) (hU : IsUnitAlg U) : MoritaEquiv (g1Alg hβ b R) U ↔ IsCoboundary β := by
 have a := meqIso (isoUnit hU (isUA_uA _))
 refine ⟨fun hM => ?_, fun ⟨c, g, f⟩ => meqTrans ⟨g1MEq hβ b R (cobRep hβ c g f) hR (show 0 <
  finrank ℂ ℂ from (finrank_self ℂ).symm ▸ Nat.zero_lt_one)⟩
  (meqTrans (meqIso <| bg3_ui hβ b c g f) (meqSymm a))⟩
 rcases g1Cls hβ b R hR _ (meqTrans hM a) with ⟨S, _, _, ⟨d⟩⟩
 have e := (LinearEquiv.ofLinearMap d.toIso.hom.1 d.toIso.inv.1 congr(($d.toIso.inv_hom).1)
  congr(($d.toIso.hom_inv).1)).finrank_eq.symm.trans (finrank_self ℂ)
 change finrank ℂ (S.toProj.V →ₗ[ℂ] S.toProj.V) = 1 at e
 rw [finrank_linearMap] at e; exact (bg3_c1 hβ).2 ⟨S.toProj, by nlinarith⟩
end
private lemma g1Ord2 (hβ : IsTwoTorsionCocycle β) (hnc : ¬ IsCoboundary β) (b : Bool) (R : ProjRep G
 β) (hR : R.IsNonzero) : (g1Alg hβ.1 b R).HasMoritaOrderTwo :=
 ⟨⟨_, _, isTA_tA _ _, isUA_uA _, meqTrans (meqIso <| bg3_ti hβ.1 hβ.1 b R R) <|
   (g1TrivIff _ b _ (bg3_tN hR hR) _ (isUA_uA _)).2 hβ.2⟩,
  fun U hU hM => hnc ((g1TrivIff hβ.1 b R hR U hU).1 hM)⟩
private lemma g1AaTsd (hβ : IsSignCocycle β) (b : Bool) (R : ProjRep G β) (hR : R.IsNonzero) (htsd :
 R.IsTwistedSelfDual) : (g1Alg hβ.1 b R).IsAntiautomorphic ∧ (g1Alg hβ.1 b R).IsRevAntiautomorphic
 := by
 classical
 rcases (prEndAa hβ R hR).2 htsd with ⟨σ, h1, h, hG⟩; let A := g1Alg hβ.1 b R
 let e := bg3_ci (X := A.carrier) (Y := A.carrier) σ.toLinearMap σ.symm.toLinearMap (bg3_lx
  σ.symm_apply_apply) (bg3_lx σ.apply_symm_apply) (fun g => bg3_lx (hG g)) (fun a =>
  by
   rw [bg3_gp hβ.1 b R]; split_ifs
   · rfl
   · exact (comp_zero _).trans (zero_comp _).symm)
 have f : (buildYDCat G b).comp A.one e.hom = A.one :=
  bg3_sx <| bg3_lx fun (c : ℂ) =>
   (_root_.map_smul σ c (.id : R.V →ₗ[ℂ] R.V)).trans (congrArg (c • ·) h1)
 exact ⟨⟨opAlg A, isOp_op A, ⟨⟨e, bg3_sx <| ext' fun (a : R.V →ₗ[ℂ] _) (d : R.V →ₗ[ℂ] _) =>
   (h a d).trans (bg3_om hβ.1 b R (σ a) (σ d)).1.symm, f⟩⟩⟩,
  ⟨revOpAlg A, isROp_rOp A, ⟨⟨e, bg3_sx <| ext' fun (a : R.V →ₗ[ℂ] _) (d : R.V →ₗ[ℂ] _) =>
   (h a d).trans (bg3_om hβ.1 b R (σ a) (σ d)).2.symm, f⟩⟩⟩⟩
private lemma bg3_an (hβ : IsSignCocycle β) {b : Bool} {S : GradedProjRep G β}
 {hok : b = true → S.proj 1 = .id} (hS : S.toProj.IsNonzero) {m ma ml mr}
 (c : AlgIso (gEndAlg hβ.1 b S hok) ⟨(gEndAlg hβ.1 b S hok).carrier, m, (gEndAlg hβ.1 b S hok).one,
  ma, ml, mr⟩)
 (hQ : ∀ f1 f2 : S.toProj.V →ₗ[ℂ] S.toProj.V, m.1 (f1 ⊗ₜ[ℂ] f2) = f2 ∘ₗ f1) :
 S.toProj.IsTwistedSelfDual :=
 let σ : (S.toProj.V →ₗ[ℂ] S.toProj.V) ≃ₗ[ℂ] _ := .ofLinearMap c.toIso.hom.1 c.toIso.inv.1
  congr(($c.toIso.inv_hom).1) congr(($c.toIso.hom_inv).1)
 (prEndAa hβ S.toProj hS).1 ⟨σ, show σ (.id : S.toProj.V →ₗ[ℂ] _) = .id by
   simpa only [one_smul] using (congr(($c.map_one).1 (1 : ℂ)) :
    σ ((1 : ℂ) • (.id : S.toProj.V →ₗ[ℂ] _)) = (1 : ℂ) • (.id : S.toProj.V →ₗ[ℂ] _)),
  fun (a d : S.toProj.V →ₗ[ℂ] _) => congr(($c.map_mul).1 (a ⊗ₜ d)).trans (hQ (σ a) (σ d)), fun g f
  => congr($(c.toIso.hom.2.1 g) f)⟩
end
private noncomputable def mkRep (G : Type) [Group G] [Fintype G] : RepModel G where
 cat := buildYDCat G true
 isSymmetric := bg3_sy G
 endAlg := fun hβ R _ => g1Alg hβ true R
 toRep := fun X => X.1.toProj
 hom_unit_iff := fun X => by
  classical
  refine ⟨fun hp => ?_, fun ⟨v, hv, hf⟩ => ?_⟩
  · let _ := nontrivial_of_finrank_pos hp
    rcases exists_ne (0 : (buildYDCat G true).Hom (buildYDCat G true).unit X) with ⟨b, i⟩
    exact ⟨b.1 (1 : ℂ), fun h0 => i <| bg3_sx <| bg3_lx fun (c : ℂ) =>
      let u : ℂ →ₗ[ℂ] X.1.toProj.V := b.1
      ((congrArg u (mul_one c).symm).trans (_root_.map_smul u c (1 : ℂ))).trans
       (by rw [show u 1 = 0 from h0, smul_zero]; rfl),
     fun g => congr($(b.2.1 g) (1 : ℂ)).symm⟩
  · let b : (buildYDCat G true).Hom (buildYDCat G true).unit X :=
     ⟨smulRight (.id : ℂ →ₗ[ℂ] ℂ) v, fun g => bg3_lx fun (c : ℂ) =>
       (congrArg (c • ·) (hf g).symm).trans (_root_.map_smul (X.1.toProj.ρ g) c v).symm,
      fun a => by
       change _ ∘ₗ (ydUnit G).proj a = X.1.proj a ∘ₗ _
       rw [bg3_uP (G := G), bg3_p1 (X.2 rfl)]; split_ifs
       · rfl
       · exact (comp_zero _).trans (zero_comp _).symm⟩
    let _ : Nontrivial ((buildYDCat G true).Hom (buildYDCat G true).unit X) := ⟨⟨b, 0, fun h => hv
     ((one_smul ℂ v).symm.trans congr(($h).1 (1 : ℂ)))⟩⟩
    exact finrank_pos
 endAlg_carrier_equiv := fun hβ R _ => ⟨.refl ℂ _, fun g (f : R.V →ₗ[ℂ] R.V) => bg3_lx fun v =>
  congrArg (fun u => R.ρ g (f u)) (R.ρInv_ρ_apply hβ g v)⟩
 endAlg_sep_azumaya := fun hβ R hR => ⟨g1Sep hβ true R hR, g1Az hβ true R hR⟩
 endAlg_morita := fun hβ R₁ R₂ h₁ h₂ => ⟨g1MEq hβ true R₁ R₂ h₁ h₂⟩
 endAlg_trivial_iff := fun hβ R hR => g1TrivIff hβ true R hR
 endAlg_classify := fun hβ R hR Y hMY => by
  classical
  rcases g1Cls hβ true R hR Y hMY with ⟨S, hok, hS, ⟨e⟩⟩
  have he : ∀ a, (gEndAlg hβ true S hok).carrier.1.proj a = (g1Alg hβ true S.toProj).carrier.1.proj
   a := fun a => bg3_lx fun (f : S.toProj.V →ₗ[ℂ] _) => bg3_lx fun v =>
    (bg3_ga hβ S a f v).trans <| Eq.trans (by
     simp only [bg3_p1 (hok rfl)]
     rw [bg3_ss 1 fun x hx => by simp only [if_neg hx,
      LinearMap.zero_apply, map_zero], mul_one, if_pos rfl, id_apply]
     by_cases ha : a = 1 <;> simp only [ha, ↓reduceIte, id_apply, LinearMap.zero_apply])
     congr($(g1PApp hβ true S.toProj a f) v).symm
  let idE : (S.toProj.V →ₗ[ℂ] S.toProj.V) →ₗ[ℂ] _ := .id
  exact ⟨S.toProj, hS, ⟨e.trans ⟨bg3_ci (X := (gEndAlg hβ true S hok).carrier)
   (Y := (g1Alg hβ true S.toProj).carrier) idE idE rfl rfl (fun _ => rfl)
   (fun a => (id_comp _).trans ((he a).trans (comp_id _).symm)),
   bg3_sx <| ext' fun (_ : S.toProj.V →ₗ[ℂ] _) (_ : S.toProj.V →ₗ[ℂ] _) => rfl,
   bg3_sx <| bg3_lx fun (_ : ℂ) => rfl⟩⟩⟩
 endAlg_dict := fun hβ R hR =>
  ⟨((gEndUmc hβ.1 true (@prToGr G _ _ (Classical.decEq G) _ R) (fun _ => if_pos rfl) hR).1).trans
    ⟨fun ⟨k, j⟩ => ⟨k, fun W hW => j W hW fun a v hv => by
      dsimp only [prToGr]; split_ifs
      · exact hv
      · exact W.zero_mem⟩, fun ⟨k, j⟩ => ⟨k, fun W hW _ => j W hW⟩⟩,
   fun _ => ⟨fun ⟨_, h, ⟨e⟩⟩ => bg3_an hβ hR (e.trans (isoOp h (isOp_op _))) fun (a d : R.V →ₗ[ℂ]
    R.V) => (bg3_om hβ.1 true R a d).1, fun h => (g1AaTsd hβ true R hR h).1⟩⟩
private noncomputable def mkDrin (G : Type) [Group G] [Fintype G] : DrinfeldCenterModel G where
 cat := buildYDCat G false
 isNondegenerate := ydNondeg G
 toRep := fun X => X.1.toProj
 gradeProj := fun X => X.1.proj
 gradeProj_spec := fun X => ⟨X.1.proj_idem, X.1.proj_orth, X.1.proj_sum, X.1.proj_conj⟩
 gradeOneEndAlg := fun hβ R _ => g1Alg hβ false R
 endAlg_sep_azumaya := fun hβ R hR => ⟨g1Sep hβ false R hR, g1Az hβ false R hR⟩
 endAlg_trivial_iff := fun hβ R hR => g1TrivIff hβ false R hR
private lemma bg3_pw {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) (c : G) : ∀ m : ℕ,
 R.ρ c ^ m = (∏ j ∈ range m, β c (c ^ j)) • R.ρ (c ^ m)
 | 0 => by simp only [pow_zero, range_zero, prod_empty, one_smul, R.map_one]; rfl
 | m + 1 => by rw [pow_succ', bg3_pw R c m, prod_range_succ, pow_succ', End.mul_eq_comp,
  comp_smul, R.map_mul, smul_smul, mul_comm]
private lemma bg3_nt {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) (hR : R.IsNonzero) {c :
 G} {k : ℕ} (hk : Even k) (hcomm : ∃ x y : G, x * y * x⁻¹ * y⁻¹ = c) (hpow : c ^ k = 1) (hprod : ∏ j
 ∈ range k, β c (c ^ j) = -1) {qw : ℂ} (hω : R.ρ c = qw • .id) (ht : R.IsTwistedSelfDual) : False :=
 by
 have e := bg3_pw R c k; rw [hpow, R.map_one, hprod, hω] at e
 change (qw • (1 : End ℂ R.V)) ^ k = (-1 : ℂ) • .id at e; rw [smul_pow, one_pow] at e
 let b := finBasis ℂ R.V; let f := b ⟨0, hR⟩
 have a : qw ^ k = -1 := by
  simpa only [f, End.one_apply, LinearMap.smul_apply, id_apply, map_smul, map_neg, coord_apply,
   repr_self, single_eq_same, smul_eq_mul, mul_one] using congrArg (b.coord ⟨0, hR⟩) congr($e f)
 rcases ht with ⟨χ, T, hT⟩
 have ⟨w0, i⟩ : ∃ w, T f w ≠ 0 := by
  by_contra h; push Not at h
  exact b.ne_zero ⟨0, hR⟩ (T.injective ((bg3_lx h).trans (map_zero T).symm))
 have g : χ c = 1 := by
  rcases hcomm with ⟨x, y, rfl⟩; simp only [map_mul, map_inv]
  rw [mul_right_comm (χ x) (χ y), mul_inv_cancel, one_mul, mul_inv_cancel]
 have q := hT c f w0
 simp only [hω, g, Units.val_one, one_mul, LinearMap.smul_apply, id_apply, map_smul, smul_eq_mul]
  at q
 have d : qw ^ 2 = 1 := mul_right_cancel₀ i (by linear_combination q)
 rcases hk with ⟨m, rfl⟩; rw [← two_mul, pow_mul, d, one_pow] at a; norm_num at a
private lemma ccPrObs {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsSignCocycle β) (c : G) (k : ℕ)
 (hk : Even k) (hcent : ∀ g : G, c * g = g * c) (hβc : ∀ g : G, β c g = β g c) (hcomm : ∃ x y : G, x
 * y * x⁻¹ * y⁻¹ = c) (hpow : c ^ k = 1) (hprod : (∏ j ∈ Finset.range k, β c (c ^ j)) = -1) : (∀ R :
 ProjRep G β, R.IsIrreducible → ¬ R.IsTwistedSelfDual) ∧ ¬ IsCoboundary β := by
 have o : ∀ R : ProjRep G β, R.IsIrreducible → ¬ R.IsTwistedSelfDual := fun R hR ht =>
  let ⟨_, l⟩ := prSchur R hR (R.ρ c) fun g => by rw [R.map_mul, R.map_mul, hcent g, hβc g]
  bg3_nt R hR.1 hk hcomm hpow hprod l ht
 refine ⟨o, fun ⟨f, b, n⟩ => ?_⟩
 let R := cobRep hβ.1 f b n; have e : finrank ℂ R.V = 1 := finrank_self ℂ
 have m : f 1 = 1 := by
  have q := n 1 1; rw [mul_one, (hβ.1.2.1 1).1, mul_assoc, mul_inv_cancel₀ (b 1), mul_one] at q
  exact q.symm
 exact o R ⟨show 0 < finrank ℂ R.V from e.symm ▸ Nat.zero_lt_one, fun W _ =>
   (Nat.le_one_iff_eq_zero_or_eq_one.1 (e ▸ W.finrank_le)).imp Submodule.finrank_eq_zero.1 fun h
   => Submodule.eq_top_of_finrank_eq (h.trans e.symm)⟩
  ⟨⟨⟨fun g => Units.mk0 (f g * f g) (mul_ne_zero (b g) (b g)),
     Units.ext <| by simp only [Units.val_mk0, m, mul_one, Units.val_one]⟩,
    fun g h => Units.ext <| by
      have i := (hβ.2 g h).symm; rw [n g h] at i; dsimp only [Units.val_mul, Units.val_mk0]
      field_simp [b (g * h)] at i; linear_combination i⟩,
   show ℂ ≃ₗ[ℂ] Dual ℂ ℂ from ⟨⟨⟨(· • .id), fun a d => add_smul a d _⟩,
     fun a v => mul_smul a v _⟩, (· 1), mul_one, fun z1 => bg3_lx fun w => by
      simpa only [LinearMap.smul_apply, id_apply, smul_eq_mul, mul_one, mul_comm] using
       (z1.map_smul w 1).symm⟩,
   fun g (v w : ℂ) => by change (f g * v) * (f g * w) = f g * f g * (v * w); ring⟩
private lemma ccDrinObs {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsSignCocycle β) (c :
 G) (k : ℕ) (hk : Even k) (hcent : ∀ g : G, c * g = g * c) (hβc : ∀ g : G, β c g = β g c) (hcomm : ∃
 x y : G, x * y * x⁻¹ * y⁻¹ = c) (hpow : c ^ k = 1) (hprod : (∏ j ∈ Finset.range k, β c (c ^ j)) =
 -1) (hder : ∀ x y : G, ∃ m : ℕ, x * y * x⁻¹ * y⁻¹ = c ^ m) (R : ProjRep G β) (hR : R.IsNonzero) (Y
 : AlgObj (buildYDCat G false)) (hMY : MoritaEquiv (g1Alg hβ.1 false R) Y) : (Y.IsConnected → ¬
 Y.IsAntiautomorphic ∧ ¬ Y.IsRevAntiautomorphic) ∧ ((Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) →
 2 ≤ Y.unitMultiplicity) := by
 rcases g1Cls hβ.1 false R hR Y hMY with ⟨S, hok, hS, ⟨b⟩⟩
 let B := buildYDCat G false; let E := gEndAlg hβ.1 false S hok
 have n : Y.unitMultiplicity = E.unitMultiplicity := (LinearEquiv.ofLinearMap
  ⟨⟨(B.comp · b.toIso.hom), fun a d => B.comp_add_left a d _⟩, fun c a => B.comp_smul_left c a _⟩
  ⟨⟨(B.comp · b.toIso.inv), fun a d => B.comp_add_left a d _⟩, fun c a => B.comp_smul_left c a _⟩
  (bg3_lx fun _ => (B.comp_assoc _ _ _).trans ((congrArg _ b.toIso.inv_hom).trans (B.comp_id _)))
  (bg3_lx fun _ =>
   (B.comp_assoc _ _ _).trans ((congrArg _ b.toIso.hom_inv).trans (B.comp_id _)))).finrank_eq
 have o := gEndUmc hβ.1 false S hok hS
 have s : Y.IsConnected → ¬ Y.IsAntiautomorphic ∧ ¬ Y.IsRevAntiautomorphic := fun hYc => by
  have l := o.1.1 (n.symm.trans hYc)
  rcases (gprSchur hβ.1 S hS).1 l (S.toProj.ρ c)
   (fun g => by rw [S.toProj.map_mul, S.toProj.map_mul, hcent g, hβc g])
   (fun x => bg3_lx fun v => by
    simpa only [comp_apply, hcent x, mul_inv_cancel_right] using S.proj_conj c x v) with ⟨qw, p⟩
  have u : ∀ (m : ℕ) (f : S.toProj.V →ₗ[ℂ] _), E.carrier.1.toProj.ρ (c ^ m) f = f := fun m f => by
   have z := bg3_pw S.toProj c m; rw [p] at z
   change (qw • (1 : End ℂ S.toProj.V)) ^ m = _ at z; rw [smul_pow, one_pow] at z
   have r : S.toProj.ρ (c ^ m) = ((∏ j ∈ range m, β c (c ^ j))⁻¹ * qw ^ m) • .id := by
    rw [mul_smul, show qw ^ m • (.id : S.toProj.V →ₗ[ℂ] _) = _ from z, smul_smul,
     inv_mul_cancel₀ (prod_ne_zero_iff.2 fun j _ => hβ.1.1 c _), one_smul]
   change S.toProj.ρ (c ^ m) ∘ₗ (f ∘ₗ S.toProj.ρInv (c ^ m)) = f
   rw [r, smul_comp, id_comp, ← comp_smul, ← id_comp (S.toProj.ρInv _), ← smul_comp, ← r,
    S.toProj.ρ_comp_ρInv hβ.1, comp_id]
  rcases gprSingle S l with ⟨g0, t⟩
  have q : ∀ a (f : S.toProj.V →ₗ[ℂ] _), E.carrier.1.proj a f ≠ 0 → ∃ m, a = c ^ m := fun a f hn
   => by
   by_contra h; refine hn <| bg3_lx fun v => (bg3_ga hβ.1 S a f v).trans <|
    sum_eq_zero fun x _ => ?_
   by_cases hx : ∃ i, x = i * g0 * i⁻¹
   · by_cases ha : ∃ w, a * x = w * g0 * w⁻¹
     · rcases hx with ⟨i, hx⟩; rcases ha with ⟨w, ha⟩
       rcases hder (w * i⁻¹) (i * g0 * i⁻¹) with ⟨m, s⟩
       exact (h ⟨m, (show a = _ by rw [show a = a * x * x⁻¹ by group, ha, hx]; group).trans
        s⟩).elim
     · rw [not_imp_comm.1 (t.2 _) ha, LinearMap.zero_apply]
   · rw [not_imp_comm.1 (t.2 x) hx, LinearMap.zero_apply, map_zero, map_zero]
  have ki := bg3_nt S.toProj hS hk hcomm hpow hprod p
  exact ⟨fun ⟨_, h, ⟨bI⟩⟩ => ki <| bg3_an hβ hS
    (b.symm.trans <| bI.trans <| (isoOp h (isOp_op Y)).trans (opCgr b)) fun a d =>
    congrArg E.mul.1 <| bg3_b1 E.carrier.1 E.carrier.1 (fun g f hn => by
     rcases q g f hn with ⟨m, rfl⟩; exact u m) a d, fun ⟨_, h, ⟨bI⟩⟩ => ki <| bg3_an hβ hS
    (b.symm.trans <| bI.trans <| (isoROp h (isROp_rOp Y)).trans (rOpCgr b)) fun a d =>
    congrArg E.mul.1 <| bg3_b2 E.carrier.1 E.carrier.1 (fun g f hn => by
     rcases q g f hn with ⟨m, rfl⟩
     have hi : (c ^ m)⁻¹ = c ^ (k * m - m) := mul_left_cancel (a := c ^ m) <| by
      rw [mul_inv_cancel, ← pow_add]; rcases m.eq_zero_or_pos with rfl | _
      · simp only [mul_zero, Nat.sub_zero, add_zero, pow_zero]
      · have hk' : 0 < k := Nat.pos_of_ne_zero fun e => by
         subst e; simp only [Finset.range_zero, prod_empty] at hprod; norm_num at hprod
        rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left m hk'), pow_mul, hpow, one_pow]
     exact hi ▸ u _) a d⟩
 exact ⟨s, fun ho => n ▸ o.2 fun l => ho.elim (s (n.trans (o.1.2 l))).1 (s (n.trans
  (o.1.2 l))).2⟩
end
section
open Finset LinearMap Complex ZMod HeisenbergQuot Module
private instance instNeZeroTwoMulHeis (k : ℕ) [hk : NeZero k] : NeZero (2 * k) :=
 ⟨mul_ne_zero two_ne_zero hk.1⟩
private noncomputable instance instFintypeConjClassesHeis {H : Type} [Monoid H] [Finite H] :
 Fintype (ConjClasses H) :=
 let _ : Finite (ConjClasses H) := Finite.of_surjective ConjClasses.mk ConjClasses.exists_rep
 Fintype.ofFinite _
private lemma bg4_zc (B : BraidedFusionCat) {X Y Z : B.Obj} (g : B.Hom Y Z) :
 B.comp (0 : B.Hom X Y) g = 0 := by simpa only [zero_smul] using B.comp_smul_left 0 0 g
private lemma bg4_cz (B : BraidedFusionCat) {X Y Z : B.Obj} (f : B.Hom X Y) :
 B.comp f (0 : B.Hom Y Z) = 0 := by simpa only [zero_smul] using B.comp_smul_right 0 f 0
private lemma bg4_sc (B : BraidedFusionCat) {X Y Z : B.Obj} {ι : Type} (s : Finset ι)
 (f : ι → B.Hom X Y) (g : B.Hom Y Z) : B.comp (∑ i ∈ s, f i) g = ∑ i ∈ s, B.comp (f i) g := by
 classical
 exact s.induction_on (by simp only [sum_empty, bg4_zc]) fun _ _ h i => by
  simp only [sum_insert h, B.comp_add_left, i]
private lemma bg4_cs (B : BraidedFusionCat) {X Y Z : B.Obj} {ι : Type} (s : Finset ι)
 (f : B.Hom X Y) (g : ι → B.Hom Y Z) : B.comp f (∑ i ∈ s, g i) = ∑ i ∈ s, B.comp f (g i) := by
 classical
 exact s.induction_on (by simp only [sum_empty, bg4_cz]) fun _ _ h i => by
  simp only [sum_insert h, B.comp_add_right, i]
private lemma bg4_ct {k : ℕ} [NeZero k] (x : ZMod (2 * k)) :
 (x.val : ZMod k) = castHom (dvd_mul_left k 2) (ZMod k) x := by
 simpa only [map_natCast] using congrArg (castHom (dvd_mul_left k 2) (ZMod k)) x.natCast_zmod_val
private instance instGroupHeisenbergQuot (k : ℕ) [NeZero k] : Group (HeisenbergQuot k) where
 mul := HeisenbergQuot.mulOp
 one := ⟨0, 0, 0⟩
 inv p := ⟨-p.a, -p.b, -p.d +
  castHom (dvd_mul_left k 2) (ZMod k) p.a * castHom (dvd_mul_left k 2) (ZMod k) p.b⟩
 mul_assoc p q r := by
  cases p; cases q; cases r; change mulOp (mulOp _ _) _ = mulOp _ (mulOp _ _)
  simp only [mulOp, Nat.cast_mul, bg4_ct, map_add, add_assoc, HeisenbergQuot.mk.injEq, true_and]
  ring
 one_mul p := by cases p; change mulOp ⟨0, 0, 0⟩ _ = _; simp [mulOp]
 mul_one p := by cases p; change mulOp _ ⟨0, 0, 0⟩ = _; simp [mulOp]
 inv_mul_cancel p := by
  cases p; change mulOp ⟨_, _, _⟩ _ = ⟨0, 0, 0⟩
  simp only [mulOp, Nat.cast_mul, bg4_ct, map_neg, neg_add_cancel, HeisenbergQuot.mk.injEq,
   true_and]; ring
private def bg4_hE (k : ℕ) : HeisenbergQuot k ≃ ZMod (2 * k) × ZMod (2 * k) × ZMod k where
 toFun p := (p.a, p.b, p.d)
 invFun t := ⟨t.1, t.2.1, t.2.2⟩
 left_inv p := by cases p; rfl
 right_inv t := by rcases t with ⟨_, _, _⟩; rfl
private instance instFintypeHeisenbergQuot (k : ℕ) [NeZero k] : Fintype (HeisenbergQuot k) :=
 Fintype.ofEquiv _ (bg4_hE k).symm
private lemma heisCard (k : ℕ) [NeZero k] : Fintype.card (HeisenbergQuot k) = 4 * k ^ 3 := by
 simp only [Fintype.card_congr (bg4_hE k), Fintype.card_prod, ZMod.card]; ring
private lemma bg4_n2 (n : ℕ) : (-1 : ℂ) ^ n = (-1) ^ (n % 2) := by
 conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
  one_pow, one_mul]
private lemma bg4_m2 {k : ℕ} [NeZero k] (m : ℕ) : (m : ZMod (2 * k)) =
 ((m : ZMod k).val : ZMod (2 * k)) +
  ((if m % (2 * k) < k then 0 else 1 : ℕ) : ZMod (2 * k)) * k := by
 have hk := NeZero.pos k; have : m % (2 * k) < 2 * k := Nat.mod_lt m (by omega)
 rw [val_natCast, ← natCast_mod m (2 * k), ← Nat.mod_mod_of_dvd m (dvd_mul_left k 2)]
 split_ifs with h
 · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.mod_eq_of_lt h]
 · have e : m % (2 * k) % k = m % (2 * k) - k := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
   rw [Nat.cast_one, one_mul, e, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
private lemma bg4_zw {k : ℕ} [NeZero k] {ζ : ℂ} (hζ : ζ ^ k = -1) {a b m : ℕ}
 (hc : (a : ZMod (2 * k)) = (m : ZMod (2 * k)) + b) :
 ζ ^ a = (if m % (2 * k) < k then 1 else -1) * ζ ^ ((m : ZMod k).val + b) := by
 have h2 : ζ ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, hζ]; norm_num
 have hm n : ζ ^ (n % (2 * k)) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n (2 * k), pow_add, pow_mul, h2, one_pow, one_mul]
 let ε := if m % (2 * k) < k then 0 else 1
 have he : (a : ZMod (2 * k)) = (((m : ZMod k).val + b + ε * k : ℕ) : ZMod (2 * k)) := by
  rw [hc, bg4_m2 (k := k) m]; simp only [ε, Nat.cast_add, Nat.cast_mul]; ring
 rw [← hm, (natCast_eq_natCast_iff' _ _ _).1 he, hm, pow_add, mul_comm ε, pow_mul, hζ,
  mul_comm]; congr 1; dsimp only [ε]; split_ifs <;> simp only [pow_zero, pow_one]
private lemma bg4_mS {G : Type} [Group G] {k : ℕ} [NeZero k] (d : G → ZMod k)
 (c : G → G → ℕ) (d1 : d 1 = 0) (c1 : ∀ p, c 1 p = 0 ∧ c p 1 = 0)
 (hd : ∀ p q, d (p * q) = d p + d q + c p q)
 (ca : ∀ p q r, ((c p q + c (p * q) r : ℕ) : ZMod (2 * k)) = c q r + c p (q * r))
 (β : G → G → ℂ)
 (hβ : ∀ p q, β p q = if ((d p).val + (d q).val + c p q) % (2 * k) < k then 1 else -1) :
 IsSignCocycle β := by
 have hk := NeZero.pos k
 let e p q := if ((d p).val + (d q).val + c p q) % (2 * k) < k then 0 else 1
 have s p q : β p q = (-1 : ℂ) ^ e p q := by rw [hβ]; dsimp only [e]; split_ifs <;> simp
 have l p q : ((d p).val : ZMod (2 * k)) + (d q).val + c p q =
   ((d (p * q)).val : ZMod (2 * k)) + (e p q : ZMod (2 * k)) * k := by
  have : (((d p).val + (d q).val + c p q : ℕ) : ZMod k) = d (p * q) := by simp [hd]
  simpa only [this, Nat.cast_add] using bg4_m2 (k := k) ((d p).val + (d q).val + c p q)
 have u p : (d p).val % (2 * k) < k := by have := (d p).val_lt; rwa [Nat.mod_eq_of_lt (by omega)]
 refine ⟨⟨fun p q => by rw [s]; norm_num, fun p =>
   ⟨by simp [hβ, d1, (c1 p).1, u], by simp [hβ, d1, (c1 p).2, u]⟩, fun p q r => ?_⟩,
  fun p q => by rw [hβ]; split_ifs <;> norm_num⟩
 simp only [s, ← pow_add]; have w := l p (q * r); rw [← mul_assoc] at w
 have z : (((e p q + e (p * q) r) * k : ℕ) : ZMod (2 * k)) = ((e q r + e p (q * r)) * k : ℕ) :=
  add_left_cancel (a := ((d (p * q * r)).val : ZMod (2 * k))) (by
   have hc := ca p q r; simp only [Nat.cast_mul, Nat.cast_add] at hc ⊢
   linear_combination -l p q - l (p * q) r + l q r + w + hc)
 rw [natCast_eq_natCast_iff', Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at z
 rw [bg4_n2, Nat.eq_of_mul_eq_mul_right hk z, ← bg4_n2]
private lemma heisSign (k : ℕ) [NeZero k] : IsSignCocycle (heisenbergSignCocycle k) :=
 bg4_mS (·.d) (fun p q => p.a.val * q.b.val) rfl
  (fun _ => ⟨by simp [show (1 : HeisenbergQuot k).a = 0 from rfl],
   by simp [show (1 : HeisenbergQuot k).b = 0 from rfl]⟩)
  (fun _ _ => rfl) (fun p q r => by
   simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]
   change p.a * q.b + (p.a + q.a) * r.b = q.a * r.b + p.a * (q.b + r.b); ring) _ (fun _ _ => rfl)
private lemma bg4_hc {k : ℕ} [NeZero k] (x y : HeisenbergQuot k) :
 let π := castHom (dvd_mul_left k 2) (ZMod k)
 x * y * x⁻¹ * y⁻¹ = ⟨0, 0, π x.a * π y.b - π y.a * π x.b⟩ := by
 change mulOp (mulOp (mulOp x y) ⟨_, _, _⟩) ⟨_, _, _⟩ = _
 simp only [mulOp, Nat.cast_mul, bg4_ct, map_add, map_neg, HeisenbergQuot.mk.injEq]
 exact ⟨by ring, by ring, by ring⟩
private lemma heisCGen (k : ℕ) [NeZero k] :
 let c := HeisenbergQuot.centralGen k
 (∀ p : HeisenbergQuot k, c * p = p * c) ∧
 (∀ p : HeisenbergQuot k, heisenbergSignCocycle k c p = heisenbergSignCocycle k p c) ∧
 (∃ x y : HeisenbergQuot k, x * y * x⁻¹ * y⁻¹ = c) ∧ (∀ m : ℕ, c ^ m = ⟨0, 0, (m : ZMod k)⟩) ∧
 c ^ k = 1 ∧ (2 ≤ k → (∏ j ∈ Finset.range k, heisenbergSignCocycle k c (c ^ j)) = -1) ∧
 (∀ x y : HeisenbergQuot k, ∃ m : ℕ, x * y * x⁻¹ * y⁻¹ = c ^ m) := by
 intro c
 have hp (m : ℕ) : c ^ m = ⟨0, 0, m⟩ := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero]; rfl
  | succ n ih =>
   rw [pow_succ, ih]; change mulOp _ ⟨0, 0, 1⟩ = _
   simp only [mulOp, add_zero, val_zero, zero_mul, Nat.cast_zero, Nat.cast_succ]
 refine ⟨fun p => by
   cases p; change mulOp ⟨0, 0, 1⟩ _ = mulOp _ ⟨0, 0, 1⟩; simp [mulOp, add_comm (1 : ZMod k)],
  fun p => by simp [heisenbergSignCocycle, c, centralGen, add_comm (1 : ZMod k).val],
  ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, by rw [bg4_hc]; simp; rfl⟩,
  hp, by rw [hp, CharP.cast_eq_zero]; rfl, fun hk2 => ?_,
  fun x y => ⟨_, by rw [bg4_hc, hp, natCast_zmod_val]⟩⟩
 let _ : Fact (1 < k) := ⟨hk2⟩
 have hv j (hj : j < k) : heisenbergSignCocycle k c (c ^ j) = if 1 + j < k then 1 else -1 := by
  rw [hp]; simp only [heisenbergSignCocycle, c, centralGen, val_one k,
   val_zero, zero_mul, add_zero, val_natCast, Nat.mod_eq_of_lt hj,
   Nat.mod_eq_of_lt (by omega : 1 + j < 2 * k)]
 rw [congrArg Finset.range (show k = k - 1 + 1 by omega), prod_range_succ,
  prod_eq_one fun j hj => by rw [mem_range] at hj; rw [hv j (by omega), if_pos (by omega)],
  one_mul, hv (k - 1) (by omega), if_neg (by omega)]
private noncomputable def bg4_z (k : ℕ) (conj : Bool) : ℂ :=
 exp ((if conj then -1 else 1) * (Real.pi : ℂ) * I / (k : ℂ))
private lemma bg4_zp (k : ℕ) [NeZero k] (conj : Bool) :
 let ζ := bg4_z k conj
 ζ ≠ 0 ∧ ζ ^ k = -1 ∧ (∀ m : ℕ, ζ ^ (m % (2 * k)) = ζ ^ m) ∧
 (∀ a : ZMod (2 * k), a ≠ 0 → ∑ t : ZMod (2 * k), ζ ^ (t.val * a.val) = 0) := by
 have hk := NeZero.pos k
 have kc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
 intro ζ
 have zk : ζ ^ k = -1 := by
  cases conj <;> simp [ζ, bg4_z, ← exp_nat_mul, mul_div_cancel₀ _ kc, exp_neg, exp_pi_mul_I]
 have h2 : ζ ^ (2 * k) = 1 := by rw [mul_comm, pow_mul, zk]; norm_num
 have hm m : ζ ^ (m % (2 * k)) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m (2 * k), pow_add, pow_mul, h2, one_pow, one_mul]
 refine ⟨exp_ne_zero _, zk, hm, fun a ha => ?_⟩
 have n1 : ζ ^ a.val ≠ 1 := fun h1 => by
  dsimp only [ζ, bg4_z] at h1; rw [← exp_nat_mul, exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have h2 : (if conj then -(a.val : ℤ) else a.val) = 2 * k * n :=
   Int.cast_injective (α := ℂ) <| mul_right_cancel₀
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) <| by
     have t := congrArg (· * (k : ℂ)) hn; rw [mul_assoc, div_mul_cancel₀ _ kc] at t
     cases conj <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, one_mul, neg_one_mul] at t ⊢ <;> linear_combination t
  have d : 2 * k ∣ a.val := ⟨n.natAbs, by
   have t := congrArg Int.natAbs h2; cases conj <;> simpa only [Bool.false_eq_true, ↓reduceIte,
    Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul, Int.reduceAbs] using t⟩
  exact ha (by rw [← a.natCast_zmod_val, Nat.eq_zero_of_dvd_of_lt d a.val_lt, Nat.cast_zero])
 refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 n1)
 rw [sub_mul, one_mul, mul_sum, sub_eq_zero,
  ← Fintype.sum_equiv (.addRight 1) _ (fun t : ZMod (2 * k) => ζ ^ (t.val * a.val)) fun _ =>
   rfl]; refine sum_congr rfl fun t _ => ?_
 dsimp only [Equiv.coe_addRight]
 rw [← pow_add, ← hm, ← hm ((t + 1).val * a.val)]; congr 1; rw [← natCast_eq_natCast_iff']
 simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]; ring
private noncomputable def schrRep (k : ℕ) [NeZero k] (conj : Bool) :
 ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k) := let ζ := bg4_z k conj
 { V := ZMod (2 * k) → ℂ, addCommGroup := inferInstance, module := inferInstance,
   finiteDimensional := inferInstance,
   ρ := fun p =>
    { toFun := fun f x => ζ ^ (p.d.val + p.b.val * x.val) * f (x + p.a)
      map_add' := fun f g => funext fun _ => mul_add _ (f _) (g _)
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ },
   map_one := LinearMap.ext fun f => funext fun x => by
    change ζ ^ ((0 : ZMod k).val + (0 : ZMod (2 * k)).val * x.val) * f (x + 0) = f x
    simp only [val_zero, zero_mul, add_zero, pow_zero, one_mul],
   map_mul := fun p q => LinearMap.ext fun f => funext fun x => by
    change ζ ^ _ * (ζ ^ _ * f (x + p.a + q.a)) =
     heisenbergSignCocycle k p q * (ζ ^ ((p * q).d.val + (p * q).b.val * x.val) *
      f (x + (p.a + q.a)))
    rw [add_assoc x, ← mul_assoc, ← mul_assoc, ← pow_add]; congr 1
    have hd : ((p.d.val + q.d.val + p.a.val * q.b.val : ℕ) : ZMod k) = (p * q).d := by
     change _ = p.d + q.d + _; simp only [Nat.cast_add, natCast_zmod_val]
    rw [← hd]; exact bg4_zw (k := k) (bg4_zp k conj).2.1 (by
     change _ = _ + (((p.b + q.b).val * x.val : ℕ) : ZMod (2 * k))
     simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]; ring) }
private lemma schrDim (k : ℕ) [NeZero k] (conj : Bool) :
 Module.finrank ℂ (schrRep k conj).V = 2 * k := (finrank_pi (R := ℂ)).trans (ZMod.card (2 *
  k))
private lemma bg4_fI {G α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
 (ρ : G → (α → ℂ) →ₗ[ℂ] α → ℂ)
 (pr : ∀ z : α, ∃ (g : α → G) (c : α → ℂ), ∀ f x,
  ∑ t, c t * ρ (g t) f x = (if x = z then (Fintype.card α : ℂ) else 0) * f x)
 (tr : ∀ z y : α, ∃ h, ρ h (fun x => if x = z then 1 else 0) = fun x => if x = y then 1 else 0) :
 0 < finrank ℂ (α → ℂ) ∧ ∀ W : Submodule ℂ (α → ℂ), (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ :=
 ⟨by rw [finrank_pi]; exact Fintype.card_pos, fun W hW =>
  (eq_or_ne W ⊥).imp_right fun hb => eq_top_iff.2 fun u _ => by
   rcases Submodule.exists_mem_ne_zero_of_ne_bot hb with ⟨f, fw, f0⟩
   have ⟨z, x0⟩ : ∃ x, f x ≠ 0 := by by_contra h; push Not at h; exact f0 (funext h)
   rcases pr z with ⟨g, c, gc⟩
   have c0 : (Fintype.card α : ℂ) * f z ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) x0
   have hδ : (fun x => if x = z then (1 : ℂ) else 0) ∈ W := by
    convert W.smul_mem ((Fintype.card α : ℂ) * f z)⁻¹
     (W.sum_mem (t := univ) fun t _ => W.smul_mem (c t) (hW (g t) f fw)) using 1
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gc]; split_ifs with h
    · subst h; rw [inv_mul_cancel₀ c0]
    · simp only [zero_mul, mul_zero]
   rw [show u = ∑ y, u y • fun x => if x = y then (1 : ℂ) else 0 from funext fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
     mem_univ, ↓reduceIte]]
   exact W.sum_mem fun y _ => W.smul_mem _ (by rcases tr z y with ⟨h, hh⟩; exact hh ▸ hW h _ hδ)⟩
private lemma schrIrr (k : ℕ) [NeZero k] (conj : Bool) : (schrRep k conj).IsIrreducible := by
 rcases bg4_zp k conj with ⟨z0, _, hm, ho⟩
 refine bg4_fI (α := ZMod (2 * k)) (schrRep k conj).ρ (fun z => ⟨fun t => ⟨0, t, 0⟩,
  fun t => (bg4_z k conj ^ (t.val * z.val))⁻¹, fun f x => ?_⟩)
  (fun z y => ⟨⟨z - y, 0, 0⟩, funext fun x => ?_⟩)
 · rw [show (∑ t : ZMod (2 * k), _) = ∑ t : ZMod (2 * k),
     bg4_z k conj ^ (t.val * (x - z).val) * f x from sum_congr rfl fun t _ => by
    change (bg4_z k conj ^ _)⁻¹ * (_ ^ ((0 : ZMod k).val + t.val * x.val) * f (x + 0)) = _
    rw [val_zero, zero_add, add_zero, ← mul_assoc]; congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ z0), ← pow_add, ← hm (t.val * x.val), ← hm (_ + _)];
     congr 1
    rw [← natCast_eq_natCast_iff']
    simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]; ring, ← sum_mul]
   split_ifs with h
   · subst h; simp only [sub_self, val_zero, mul_zero, pow_zero, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
   · rw [ho _ (sub_ne_zero.2 h)]
 · change _ ^ ((0 : ZMod k).val + (0 : ZMod (2 * k)).val * _) *
    (if x + (z - y) = z then (1 : ℂ) else 0) = _
   simp only [val_zero, zero_mul, add_zero, pow_zero, one_mul, ← add_sub_assoc,
    sub_eq_iff_eq_add, add_comm z, add_left_inj]
private noncomputable def bg4_ds {G : Type} [Group G] {β : G → G → ℂ}
 (R₁ R₂ : ProjRep G β) : ProjRep G β where
 V := R₁.V × R₂.V
 addCommGroup := inferInstance
 module := inferInstance
 finiteDimensional := inferInstance
 ρ g := (R₁.ρ g).prodMap (R₂.ρ g)
 map_one := LinearMap.ext fun _ => by simp only [prodMap_apply, R₁.map_one, R₂.map_one, id_apply,
  Prod.mk.eta]
 map_mul g h := LinearMap.ext fun _ => Prod.ext
  (DFunLike.congr_fun (R₁.map_mul g h) _) (DFunLike.congr_fun (R₂.map_mul g h) _)
private lemma bg4_u2 {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
 (b : Bool) (R₁ R₂ : ProjRep G β) (h₁ : R₁.IsIrreducible) (h₂ : R₂.IsIrreducible)
 (n1 : ∀ f : R₁.V →ₗ[ℂ] R₂.V, (∀ g, f ∘ₗ R₁.ρ g = R₂.ρ g ∘ₗ f) → f = 0)
 (n2 : ∀ f : R₂.V →ₗ[ℂ] R₁.V, (∀ g, f ∘ₗ R₂.ρ g = R₁.ρ g ∘ₗ f) → f = 0) :
 (g1Alg hβ b (bg4_ds R₁ R₂)).unitMultiplicity = 2 := by
 classical
 let R := bg4_ds R₁ R₂; let B := buildYDCat G b
 let d (p : ℂ × ℂ) : R.V →ₗ[ℂ] R.V := (p.1 • LinearMap.id).prodMap (p.2 • LinearMap.id)
 let E : ℂ × ℂ →ₗ[ℂ] B.Hom B.unit (g1Alg hβ b R).carrier :=
  { toFun := fun p => ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (d p),
     fun g => LinearMap.ext fun (c : ℂ) => LinearMap.ext fun ⟨u, w⟩ => Prod.ext
      (by change c • p.1 • u = R₁.ρ g (c • p.1 • R₁.ρInv g u)
          rw [map_smul, map_smul, R₁.ρ_ρInv_apply hβ])
      (by change c • p.2 • w = R₂.ρ g (c • p.2 • R₂.ρInv g w)
          rw [map_smul, map_smul, R₂.ρ_ρInv_apply hβ]),
     fun a => LinearMap.ext fun (c : ℂ) => by
      have u : (show ℂ from (ydUnit G).proj a c) = if a = 1 then c else 0 := ydUpApp a c
      refine (congrArg (· • d p) u).trans (Eq.trans ?_ (g1PApp hβ b R a (c • d p)).symm)
      split_ifs <;> simp only [zero_smul]⟩
    map_add' := fun p q => Subtype.ext <| LinearMap.ext fun (c : ℂ) => LinearMap.ext fun x =>
     Prod.ext (by change c • (p.1 + q.1) • x.1 = _; rw [add_smul, smul_add]; rfl)
      (by change c • (p.2 + q.2) • x.2 = _; rw [add_smul, smul_add]; rfl)
    map_smul' := fun r p => Subtype.ext <| LinearMap.ext fun (c : ℂ) => LinearMap.ext fun x =>
     Prod.ext (by change c • (r * p.1) • x.1 = _; rw [mul_smul, smul_comm]; rfl)
      (by change c • (r * p.2) • x.2 = _; rw [mul_smul, smul_comm]; rfl) }
 refine (LinearEquiv.ofBijective E ⟨fun p q h => ?_, fun φ => ?_⟩).finrank_eq.symm.trans
  (by rw [finrank_prod, finrank_self])
 · have ev := DFunLike.congr_fun (Subtype.ext_iff.1 h) (1 : ℂ)
   let b1 := finBasis ℂ R₁.V ⟨0, h₁.1⟩; let b2 := finBasis ℂ R₂.V ⟨0, h₂.1⟩
   have e1 : (1 : ℂ) • p.1 • b1 = (1 : ℂ) • q.1 • b1 :=
    congrArg Prod.fst (LinearMap.congr_fun ev (b1, 0))
   have e2 : (1 : ℂ) • p.2 • b2 = (1 : ℂ) • q.2 • b2 :=
    congrArg Prod.snd (LinearMap.congr_fun ev (0, b2))
   rw [one_smul, one_smul] at e1 e2
   exact Prod.ext (smul_left_injective ℂ ((finBasis ℂ R₁.V).ne_zero _) e1)
    (smul_left_injective ℂ ((finBasis ℂ R₂.V).ne_zero _) e2)
 · let F : R.V →ₗ[ℂ] R.V := φ.1 (1 : ℂ)
   have hF g x : F (R.ρ g x) = R.ρ g (F x) := by
    have e : R.ρ g (F (R.ρInv g (R.ρ g x))) = F (R.ρ g x) :=
     (LinearMap.congr_fun (DFunLike.congr_fun (φ.2.1 g) (1 : ℂ)) (R.ρ g x)).symm
    rwa [R.ρInv_ρ_apply hβ, eq_comm] at e
   have h1 g u : F (R₁.ρ g u, 0) = R.ρ g (F (u, 0)) :=
    (Prod.ext rfl (R₂.ρ g).map_zero : R.ρ g (u, 0) = (R₁.ρ g u, 0)) ▸ hF g (u, 0)
   have h2 g w : F (0, R₂.ρ g w) = R.ρ g (F (0, w)) :=
    (Prod.ext (R₁.ρ g).map_zero rfl : R.ρ g (0, w) = (0, R₂.ρ g w)) ▸ hF g (0, w)
   rcases prSchur R₁ h₁ (fst ℂ _ _ ∘ₗ F ∘ₗ inl ℂ _ _)
    (fun g => LinearMap.ext fun u => congrArg Prod.fst (h1 g u)) with ⟨c₁, e₁⟩
   rcases prSchur R₂ h₂ (snd ℂ _ _ ∘ₗ F ∘ₗ inr ℂ _ _)
    (fun g => LinearMap.ext fun w => congrArg Prod.snd (h2 g w)) with ⟨c₂, e₂⟩
   have z1 := n1 (snd ℂ _ _ ∘ₗ F ∘ₗ inl ℂ _ _) fun g => LinearMap.ext fun u =>
    congrArg Prod.snd (h1 g u)
   have z2 := n2 (fst ℂ _ _ ∘ₗ F ∘ₗ inr ℂ _ _) fun g => LinearMap.ext fun w =>
    congrArg Prod.fst (h2 g w)
   refine ⟨(c₁, c₂), Subtype.ext <| LinearMap.ext fun (c : ℂ) => LinearMap.ext fun ⟨u, w⟩ => ?_⟩
   have hs : F (u, w) = (c₁ • u, c₂ • w) :=
    ((congrArg F (Prod.ext (add_zero u).symm (zero_add w).symm : _ = (u, 0) + (0, w))).trans
     (F.map_add _ _)).trans <| Prod.ext
      (by have a : (F (u, 0)).1 = c₁ • u := DFunLike.congr_fun e₁ u
          have b : (F (0, w)).1 = 0 := DFunLike.congr_fun z2 w
          exact (congrArg₂ (· + ·) a b).trans (add_zero _))
      (by have a : (F (u, 0)).2 = 0 := DFunLike.congr_fun z1 u
          have b : (F (0, w)).2 = c₂ • w := DFunLike.congr_fun e₂ w
          exact (congrArg₂ (· + ·) a b).trans (zero_add _))
   have hc : φ.1 (c • (1 : ℂ)) = c • F := φ.1.map_smul c (1 : ℂ)
   rw [show c • (1 : ℂ) = c from mul_one c] at hc
   exact (congrArg (c • ·) hs.symm).trans (LinearMap.congr_fun hc (u, w)).symm
private lemma schrPair (k : ℕ) [NeZero k] (hk2 : 2 ≤ k) (b : Bool) :
 let Z := g1Alg (heisSign k).1 b (bg4_ds (schrRep k false) (schrRep k true))
 (bg4_ds (schrRep k false) (schrRep k true)).IsNonzero ∧
 (bg4_ds (schrRep k false) (schrRep k true)).IsTwistedSelfDual ∧
 Z.IsSeparable ∧ Z.IsAntiautomorphic ∧ Z.IsRevAntiautomorphic ∧ Z.unitMultiplicity = 2 := by
 let R₁ := schrRep k false; let R₂ := schrRep k true; let RP := bg4_ds R₁ R₂
 have hk := NeZero.pos k; let _ : Fact (1 < k) := ⟨hk2⟩
 have hnz : RP.IsNonzero := by
  change 0 < finrank ℂ (R₁.V × R₂.V); rw [finrank_prod, schrDim, schrDim]; omega
 have ht : RP.IsTwistedSelfDual := by
  let Φ : RP.V →ₗ[ℂ] Module.Dual ℂ RP.V := mk₂ ℂ
   (fun p q => ∑ x : ZMod (2 * k), (p.1 x * q.2 x + p.2 x * q.1 x))
   (fun p r q => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by
     change (p.1 x + r.1 x) * q.2 x + (p.2 x + r.2 x) * q.1 x = _; ring)
   (fun c p q => by
    rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => by
     change c * p.1 x * _ + c * p.2 x * _ = _; ring)
   (fun p q r => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by
     change _ * (q.2 x + r.2 x) + _ * (q.1 x + r.1 x) = _; ring)
   (fun c p q => by
    rw [smul_eq_mul, mul_sum]; exact sum_congr rfl fun x _ => by
     change _ * (c * q.2 x) + _ * (c * q.1 x) = _; ring)
  let e (y x : ZMod (2 * k)) : ℂ := if x = y then 1 else 0
  have se (f : ZMod (2 * k) → ℂ) y : ∑ x, f x * e y x = f y :=
   (sum_eq_single y (fun _ _ n => by simp [e, n]) fun a => (a (mem_univ y)).elim).trans
    (by simp [e])
  have hi : Function.Injective Φ := fun p r h => Prod.ext
   (funext fun y => by
    have q : (∑ x, (p.1 x * e y x + p.2 x * 0)) = ∑ x, (r.1 x * e y x + r.2 x * 0) :=
     DFunLike.congr_fun h (0, e y); simp only [mul_zero, add_zero] at q; rwa [se p.1, se r.1] at q)
   (funext fun y => by
    have q : (∑ x, (p.1 x * 0 + p.2 x * e y x)) = ∑ x, (r.1 x * 0 + r.2 x * e y x) :=
     DFunLike.congr_fun h (e y, 0); simp only [mul_zero, zero_add] at q; rwa [se p.2, se r.2] at q)
  refine ⟨1, .ofBijective Φ ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank
   Subspace.dual_finrank_eq.symm).1 hi⟩, fun g p q => ?_⟩
  have z m : bg4_z k false ^ m * bg4_z k true ^ m = 1 := by
   rw [← mul_pow, bg4_z, bg4_z, ← exp_add, show _ + _ = (0 : ℂ) by
    simp only [Bool.false_eq_true, ↓reduceIte]; ring, exp_zero, one_pow]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  refine (sum_congr rfl fun x _ => ?_).trans (Fintype.sum_equiv (.addRight g.a) _ _ fun _ => rfl)
  let a := p.1 (x + g.a); let b := p.2 (x + g.a); let c := q.1 (x + g.a); let d := q.2 (x + g.a)
  let m := g.d.val + g.b.val * x.val
  change bg4_z k false ^ m * a * (bg4_z k true ^ m * d) +
   bg4_z k true ^ m * b * (bg4_z k false ^ m * c) = a * d + b * c
  linear_combination (a * d + b * c) * z m
 have aa := g1AaTsd (heisSign k) b RP hnz ht
 have hn d (f : (schrRep k d).V →ₗ[ℂ] (schrRep k (!d)).V)
   (hf : ∀ g, f ∘ₗ (schrRep k d).ρ g = (schrRep k (!d)).ρ g ∘ₗ f) : f = 0 := by
  have ne : bg4_z k false ≠ bg4_z k true := fun e => by
   have i := congrArg im e
   simp only [bg4_z, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, neg_div, ← ofReal_natCast,
    ← ofReal_div, mul_div_right_comm, ← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg] at i
   linarith [Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (Nat.cast_pos.2 hk))
    (div_lt_self Real.pi_pos (Nat.one_lt_cast.2 hk2))]
  have r j u : (schrRep k j).ρ (centralGen k) u = bg4_z k j • u := funext fun y => by
   change _ ^ ((1 : ZMod k).val + (0 : ZMod (2 * k)).val * _) * u (y + 0) = _ * u y
   simp [val_one k]
  refine LinearMap.ext fun v => funext fun x => ?_
  have c : f ((schrRep k d).ρ _ v) x = (schrRep k (!d)).ρ _ (f v) x :=
   congr_fun (DFunLike.congr_fun (hf (centralGen k)) v) x
  rw [r d v, r (!d) (f v), map_smul] at c
  exact (mul_eq_zero.1 (by rw [sub_mul]; exact sub_eq_zero.2 c)).resolve_left <| sub_ne_zero.2
   (by cases d; exacts [ne, ne.symm])
 exact ⟨hnz, ht, g1Sep (heisSign k).1 b RP hnz, aa.1, aa.2,
  bg4_u2 (heisSign k).1 b R₁ R₂ (schrIrr k false) (schrIrr k true) (hn false) (hn true)⟩
private noncomputable def oddPauli (k : ℕ) [NeZero k] (hk : Odd k) :
 ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k) where
 V := Fin 2 → ℂ
 addCommGroup := inferInstance
 module := inferInstance
 finiteDimensional := inferInstance
 ρ p :=
  { toFun := fun v => (-1 : ℂ) ^ p.d.val • fun i : Fin 2 =>
     (if p.b.val % 2 = 1 ∧ i = 1 then (-1 : ℂ) else 1) * v (if p.a.val % 2 = 1 then i + 1 else i),
    map_add' := fun _ _ => funext fun _ => by
     simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    map_smul' := fun _ _ => funext fun _ => by
     simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
 map_one := LinearMap.ext fun v => funext fun i => by
  change (-1 : ℂ) ^ (0 : ZMod k).val * ((if (0 : ZMod (2 * k)).val % 2 = 1 ∧ _ then _ else _) *
   v (if (0 : ZMod (2 * k)).val % 2 = 1 then _ else _)) = v i; simp
 map_mul p q := LinearMap.ext fun v => funext fun i => by
  have hp (x y : ZMod (2 * k)) : (x + y).val % 2 = (x.val % 2 + y.val % 2) % 2 := by
   rw [val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k), Nat.add_mod]
  let M := p.d.val + q.d.val + p.a.val * q.b.val
  have hd : (M : ZMod k) = (p * q).d := by
   change _ = p.d + q.d + _; simp only [M, Nat.cast_add, natCast_zmod_val]
  have hs : heisenbergSignCocycle k p q * (-1 : ℂ) ^ (p * q).d.val =
    (-1 : ℂ) ^ p.d.val * (-1 : ℂ) ^ q.d.val * (-1 : ℂ) ^ (p.a.val % 2 * (q.b.val % 2)) := by
   have h := bg4_zw (k := k) hk.neg_one_pow (a := M) (m := M) (b := 0) (by rw [Nat.cast_zero,
    add_zero])
   rw [hd, add_zero] at h; dsimp only [heisenbergSignCocycle]
   rw [← h, pow_add, pow_add]; congr 1; rw [bg4_n2, Nat.mul_mod, ← bg4_n2]
  change (-1 : ℂ) ^ p.d.val * (_ * ((-1 : ℂ) ^ q.d.val * (_ * _))) =
   heisenbergSignCocycle k p q * ((-1 : ℂ) ^ (p * q).d.val *
    ((if (p.b + q.b).val % 2 = 1 ∧ i = 1 then -1 else 1) *
     v (if (p.a + q.a).val % 2 = 1 then i + 1 else i)))
  rw [← mul_assoc (heisenbergSignCocycle k p q), hs, hp p.a q.a, hp p.b q.b]
  rcases p.a.val.mod_two_eq_zero_or_one with a | a <;>
   rcases q.a.val.mod_two_eq_zero_or_one with b | b <;>
   rcases p.b.val.mod_two_eq_zero_or_one with c | c <;>
   rcases q.b.val.mod_two_eq_zero_or_one with d | d <;> fin_cases i <;>
   (simp only [a, b, c, d, Fin.zero_eta, Fin.mk_one, Fin.isValue, show (0 : Fin 2) + 1 = 1 from rfl,
     show (1 : Fin 2) + 1 = 0 from rfl, zero_ne_one, and_self, and_false, and_true,
     ↓reduceIte, Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul, pow_zero, pow_one]; ring)
private lemma oddProps (k : ℕ) [NeZero k] (hk : Odd k) :
 let R := oddPauli k hk
 Module.finrank ℂ R.V = 2 ∧ R.IsIrreducible ∧ ¬ IsCoboundary (heisenbergSignCocycle k) ∧
 R.IsTwistedSelfDual ∧ ∃ (Φ : R.V →ₗ[ℂ] R.V →ₗ[ℂ] ℂ),
  (∀ v, (∀ w, Φ v w = 0) → v = 0) ∧ (∀ v w, Φ w v = Φ v w) ∧
  ∀ g v w, Φ (R.ρ g v) (R.ρ g w) = Φ v w := by
 have _ : Fact (1 < 2 * k) := ⟨by have := NeZero.pos k; omega⟩
 intro R
 have fr : finrank ℂ R.V = 2 := (finrank_pi (R := ℂ)).trans (Fintype.card_fin 2)
 let x : HeisenbergQuot k := ⟨1, 0, 0⟩; let y : HeisenbergQuot k := ⟨0, 1, 0⟩
 have hX (v : R.V) : R.ρ x v = ![v 1, v 0] := funext fun i => by
  change (-1 : ℂ) ^ (0 : ZMod k).val * ((if (0 : ZMod (2 * k)).val % 2 = 1 ∧ _ then _ else _) *
   v (if (1 : ZMod (2 * k)).val % 2 = 1 then _ else _)) = _
  rw [val_one]; fin_cases i <;> simp [show (1 : Fin 2) + 1 = 0 from rfl]
 have hZ (v : R.V) : R.ρ y v = ![v 0, -v 1] := funext fun i => by
  change (-1 : ℂ) ^ (0 : ZMod k).val * ((if (1 : ZMod (2 * k)).val % 2 = 1 ∧ _ then _ else _) *
   v (if (0 : ZMod (2 * k)).val % 2 = 1 then _ else _)) = _; rw [val_one]; fin_cases i <;> simp
 have hi : R.IsIrreducible := ⟨by change 0 < finrank ℂ R.V; omega, fun W hW =>
  (eq_or_ne W ⊥).imp_right fun hb => eq_top_iff.2 fun u _ => by
   rcases Submodule.exists_mem_ne_zero_of_ne_bot hb with ⟨v, vw, v0⟩
   obtain ⟨w, ww, w0⟩ : ∃ w ∈ W, w 0 ≠ 0 := by
    by_cases h0 : v 0 = 0
    · exact ⟨R.ρ x v, hW x v vw, by
       rw [hX]; exact fun h1 => v0 (funext fun i => by fin_cases i <;> assumption)⟩
    · exact ⟨v, vw, h0⟩
   have u0 : (![1, 0] : R.V) ∈ W := by
    suffices (2 * w 0)⁻¹ • (w + R.ρ y w) = ![1, 0] from
     this ▸ W.smul_mem _ (W.add_mem ww (hW y w ww))
    refine funext fun i => ?_; change (2 * w 0)⁻¹ * (w i + R.ρ y w i) = _; rw [hZ]
    fin_cases i; exacts [by dsimp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp [w0]; ring,
     by simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring]
   have u1 : (![0, 1] : R.V) ∈ W := (show R.ρ x ![1, 0] = ![0, 1] from
    (hX _).trans (funext fun i => by fin_cases i <;> rfl)) ▸ hW x _ u0
   rw [show u = u 0 • (![1, 0] : R.V) + u 1 • ![0, 1] from funext fun i => by
    change u i = u 0 * _ + u 1 * _; fin_cases i <;> simp]
   exact W.add_mem (W.smul_mem _ u0) (W.smul_mem _ u1)⟩
 have nc : ¬ IsCoboundary (heisenbergSignCocycle k) := fun ⟨f, f0, hf⟩ => by
  let T (g : HeisenbergQuot k) : R.V →ₗ[ℂ] R.V := (f g)⁻¹ • R.ρ g
  have tm g h v : T (g * h) v = T g (T h v) := by
   simp only [T, LinearMap.smul_apply, map_smul]
   rw [← comp_apply, R.map_mul, LinearMap.smul_apply, smul_smul, smul_smul, hf]
   congr 1; have := f0 g; have := f0 h; have := f0 (g * h); field_simp
  have h1 : f 1 = 1 := by
   have := hf 1 1; rw [mul_one, ((heisSign k).1.2.1 1).1, mul_assoc, mul_inv_cancel₀ (f0 1),
    mul_one] at this; exact this.symm
  let c := centralGen k
  have xy : x * y = c * (y * x) := by
   change mulOp x y = mulOp c (mulOp y x); simp [x, y, c, centralGen, mulOp]
  let e0 : R.V := ![1, 0]; let e1 : R.V := ![0, 1]
  have tc : T c e1 = -e1 := by
   have q := (tm x y e0).symm.trans ((congrArg (T · _) xy).trans ((tm c _ _).trans
    (congrArg _ (tm y x _))))
   have he : (![0, -(1 : ℂ)] : R.V) = -e1 := funext fun i => by
    change _ = -(e1 i); fin_cases i <;> simp [e1]
   have ty : T y e0 = (f y)⁻¹ • e0 := congrArg ((f y)⁻¹ • ·) ((hZ _).trans
    (funext fun i => by fin_cases i <;> simp [e0]))
   have tx : T x e0 = (f x)⁻¹ • e1 := congrArg ((f x)⁻¹ • ·) ((hX _).trans
    (funext fun i => by fin_cases i <;> rfl))
   have te : T y e1 = -((f y)⁻¹ • e1) := by
    rw [← smul_neg]; exact congrArg ((f y)⁻¹ • ·) ((hZ _).trans he)
   rw [ty, map_smul, tx, map_smul, te, smul_neg, map_neg, map_smul, map_smul, smul_smul, smul_smul,
    mul_comm (f y)⁻¹, ← smul_neg] at q
   exact neg_eq_iff_eq_neg.1 (smul_right_injective R.V
    (mul_ne_zero (inv_ne_zero (f0 x)) (inv_ne_zero (f0 y))) q.symm)
  have tp m : T (c ^ m) e1 = (-1 : ℂ) ^ m • e1 := by
   induction m with
   | zero => simp only [pow_zero, T, h1, inv_one, one_smul, R.map_one, id_apply]
   | succ n ih => rw [pow_succ', tm, ih, map_smul, tc, smul_neg, pow_succ, mul_neg_one, neg_smul]
  have q := congr_fun ((heisCGen k).2.2.2.2.1 ▸ tp k) 1
  simp only [T, h1, inv_one, one_smul, R.map_one, id_apply, hk.neg_one_pow, neg_smul] at q
  exact absurd q (by change ¬(1 : ℂ) = -1; norm_num)
 let Φ : R.V →ₗ[ℂ] R.V →ₗ[ℂ] ℂ := mk₂ ℂ (fun v w => v 0 * w 0 + v 1 * w 1)
  (fun a b c => by change (a 0 + b 0) * _ + (a 1 + b 1) * _ = _; ring)
  (fun a b c => by change a * b 0 * _ + a * b 1 * _ = a * _; ring)
  (fun a b c => by change _ * (b 0 + c 0) + _ * (b 1 + c 1) = _; ring)
  (fun a b c => by change _ * (a * c 0) + _ * (a * c 1) = a * _; ring)
 have nd v (hv : ∀ w, Φ v w = 0) : v = 0 := funext fun i => by
  fin_cases i
  · change v 0 = 0; have q : v 0 * 1 + v 1 * 0 = 0 := hv ![1, 0]; simpa using q
  · change v 1 = 0; have q : v 0 * 0 + v 1 * 1 = 0 := hv ![0, 1]; simpa using q
 have hv g v w : Φ (R.ρ g v) (R.ρ g w) = Φ v w := by
  have hs : (-1 : ℂ) ^ g.d.val * (-1) ^ g.d.val = 1 := by rw [← pow_add, ← two_mul, bg4_n2]; simp
  let s := (-1 : ℂ) ^ g.d.val
  change s * (_ * v _) * (s * _) + s * (_ * v _) * (s * _) = v 0 * w 0 + v 1 * w 1
  rcases g.a.val.mod_two_eq_zero_or_one with a | a <;>
   rcases g.b.val.mod_two_eq_zero_or_one with b | b <;>
   simp only [a, b, zero_ne_one, and_self, and_false, false_and, ↓reduceIte, zero_add,
    show (1 : Fin 2) + 1 = 0 from rfl] <;>
   linear_combination (v 0 * w 0 + v 1 * w 1) * hs
 have hj : Function.Injective Φ := fun _ _ h => sub_eq_zero.1 (nd _ fun _ => by simp [h])
 exact ⟨fr, hi, nc, ⟨1, .ofBijective Φ ⟨hj,
  (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hj⟩,
  fun g v w => by simp only [MonoidHom.one_apply, Units.val_one, one_mul]; exact hv g v w⟩, Φ,
   nd, fun _ _ => by dsimp only [Φ, mk₂_apply]; ring,
  hv⟩
private lemma bg4_nR (B : BraidedFusionCat) (W : Type) [AddCommGroup W] [Module ℂ W]
 [FiniteDimensional ℂ W] (α : W → ∀ X, B.Hom X X)
 (ha : ∀ w₁ w₂ X, α (w₁ + w₂) X = α w₁ X + α w₂ X)
 (hs : ∀ (c : ℂ) w X, α (c • w) X = c • α w X)
 (hn : ∀ w {X Y} (f : B.Hom X Y), B.comp f (α w Y) = B.comp (α w X) f)
 (hi : ∀ w, (∀ X, α w X = 0) → w = 0)
 (su : ∀ η : ∀ X, B.Hom X X, (∀ {X Y} (f : B.Hom X Y), B.comp f (η Y) = B.comp (η X) f) →
  ∃ w, ∀ X, α w X = η X) : B.rank = finrank ℂ W := by
 let _ := B.simpleFintype
 have h0 i : B.id (B.simple i) ≠ 0 := fun e => zero_ne_one <| by
  have _ : Subsingleton (B.Hom (B.simple i) (B.simple i)) :=
   ⟨fun f g => by rw [← B.comp_id f, ← B.comp_id g, e, bg4_cz, bg4_cz]⟩
  exact finrank_zero_of_subsingleton.symm.trans (B.simple_end_finrank i)
 have sc i e : ∃ c : ℂ, e = c • B.id (B.simple i) := (Submodule.mem_span_singleton.1 <|
  (Submodule.eq_top_of_finrank_eq ((finrank_span_singleton (h0 i)).trans
   (B.simple_end_finrank i).symm)).symm ▸ Submodule.mem_top).imp fun _ => Eq.symm
 let T : W →ₗ[ℂ] B.SimpleIdx → ℂ :=
  { toFun := fun w i => (sc i (α w _)).choose
    map_add' := fun u v => funext fun i => smul_left_injective ℂ (h0 i) <| by
     dsimp only; rw [← (sc i _).choose_spec, ha, (sc i (α u _)).choose_spec,
     (sc i (α v _)).choose_spec, ← add_smul]; rfl
    map_smul' := fun c w => funext fun i => smul_left_injective ℂ (h0 i) <| by
     dsimp only [RingHom.id_apply]; rw [← (sc i _).choose_spec, hs,
      (sc i (α w _)).choose_spec, smul_smul]; rfl }
 have hb : Function.Bijective T := ⟨fun u v h => sub_eq_zero.1 <| hi (u - v) fun X => by
   rcases B.semisimple X with ⟨_, ix, jn, pr, _, _, ht⟩
   rw [← B.id_comp (α _ X), ← ht, bg4_sc]; refine sum_eq_zero fun r _ => ?_
   have e : α (u - v) _ = T (u - v) (ix r) • _ := (sc (ix r) _).choose_spec
   rw [map_sub, h, sub_self, Pi.zero_apply, zero_smul] at e
   rw [B.comp_assoc, hn, e, bg4_zc, bg4_cz], fun d => by
   let s X := (B.semisimple X).choose_spec; let z X := (s X).choose_spec.choose_spec
   let q X := (s X).choose; let j X := (s X).choose_spec.choose; let p X := (z X).choose
   have t X : ∑ r, B.comp (p X r) (j X r) = B.id X := (z X).choose_spec.2.2
   let η X := ∑ r, d (q X r) • B.comp (p X r) (j X r)
   rcases su η (fun {X Y} f => by
    have L : B.comp f (η Y) = ∑ a, ∑ b, d (q Y b) •
      B.comp (p X a) (B.comp (B.comp (j X a) (B.comp f (p Y b))) (j Y b)) := by
     conv_lhs => rw [← B.id_comp f, ← t X]
     rw [bg4_sc, bg4_sc]; refine sum_congr rfl fun a _ => ?_
     dsimp only [η]; rw [bg4_cs]; refine sum_congr rfl fun b _ => ?_
     rw [B.comp_smul_right]; simp only [B.comp_assoc]
    have R : B.comp (η X) f = ∑ a, ∑ b, d (q X a) •
      B.comp (p X a) (B.comp (B.comp (j X a) (B.comp f (p Y b))) (j Y b)) := by
     conv_lhs => rw [← B.comp_id f, ← t Y]
     dsimp only [η]; rw [bg4_sc]; refine sum_congr rfl fun a _ => ?_
     rw [B.comp_smul_left, bg4_cs, bg4_cs, smul_sum]; refine sum_congr rfl fun b _ => ?_
     simp only [B.comp_assoc]
    rw [L, R]; refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases e : q X a = q Y b
    · rw [e]
    · rw [(B.simple_hom_subsingleton _ _ e).elim (B.comp (j X a) _) 0, bg4_zc, bg4_cz,
       smul_zero, smul_zero]) with ⟨w, o⟩
   refine ⟨w, funext fun i => smul_left_injective ℂ (h0 i) ?_⟩
   have e : α w _ = T w i • _ := (sc i _).choose_spec
   dsimp only; rw [← e, o]; dsimp only [η]; conv_rhs => rw [← t (B.simple i), smul_sum]
   refine sum_congr rfl fun r _ => ?_
   by_cases e : q (B.simple i) r = i
   · rw [e]
   · rw [(B.simple_hom_subsingleton _ _ e).elim (j _ r) 0, bg4_cz, smul_zero, smul_zero]⟩
 exact ((LinearEquiv.ofBijective T hb).finrank_eq.trans (finrank_fintype_fun_eq_card ℂ)).symm
private lemma ydTrueRk (G : Type) [Group G] [Fintype G] :
 (buildYDCat G true).rank = Fintype.card (ConjClasses G) := by
 classical
 let B := buildYDCat G true
 have hp (X : B.Obj) a : X.1.proj a = if a = 1 then LinearMap.id else 0 := by
  split_ifs with h
  · exact h ▸ X.2 rfl
  · rw [← comp_id (X.1.proj a), ← X.2 rfl, X.1.proj_orth a 1 h]
 have pc {X Y : B.Obj} (f : X.1.toProj.V →ₗ[ℂ] Y.1.toProj.V) a :
   f ∘ₗ X.1.proj a = Y.1.proj a ∘ₗ f := by rw [hp, hp]; split_ifs <;> simp
 let α (φ : ConjClasses G → ℂ) (X : B.Obj) : B.Hom X X :=
  ⟨∑ g, φ (.mk g) • X.1.toProj.ρ g, fun k => LinearMap.ext fun v => by
   simp only [comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
   refine (Fintype.sum_equiv (MulAut.conj k).toEquiv _ _ fun g => ?_).symm
   have a := DFunLike.congr_fun (X.1.toProj.map_mul k g) v
   have b := DFunLike.congr_fun (X.1.toProj.map_mul (k * g * k⁻¹) k) v
   simp only [comp_apply, one_smul, inv_mul_cancel_right] at a b
   dsimp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
   rw [← ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨k, rfl⟩), a, ← b], pc _⟩
 let R : B.Obj := ⟨prToGr (twReg G (ntcOne G)), fun _ => if_pos rfl⟩
 let δ : G → ℂ := fun x => if x = 1 then 1 else 0
 refine (bg4_nR B (ConjClasses G → ℂ) α
  (fun a b _ => Subtype.ext <| by
   change (∑ x, (a _ + b _) • _) = (∑ x, _) + ∑ x, _; simp only [add_smul, sum_add_distrib])
  (fun c a _ => Subtype.ext <| by
   change (∑ x, (c * a _) • _) = c • ∑ x, _; simp only [mul_smul, smul_sum])
  (fun φ {_ _} f => Subtype.ext <| by
   change (∑ x, φ (.mk x) • _) ∘ₗ f.1 = f.1 ∘ₗ ∑ x, φ (.mk x) • _
   simp only [lm_sum_comp, lm_comp_sum, smul_comp, comp_smul, f.2.1])
  (fun φ h0 => funext fun c => by
   rcases c.exists_rep with ⟨g, rfl⟩
   change _ = (0 : ℂ); rw [← show (α φ R).1 δ g = 0 from congr_fun (DFunLike.congr_fun (congrArg
    Subtype.val (h0 R))
    δ) g]
   refine ((congr_fun (LinearMap.sum_apply univ (fun x => φ (.mk x) • R.1.toProj.ρ x) δ) g).trans
    ((Finset.sum_apply _ _ _).trans ?_)).symm
   have hs x : (φ (.mk x) • R.1.toProj.ρ x) δ g = if x = g then φ (.mk x) else 0 := by
    change φ (.mk x) * (1 * if x⁻¹ * g = 1 then 1 else 0) = _
    simp [inv_mul_eq_one]
   simp [hs])
  fun η hη => ?_).trans (finrank_fintype_fun_eq_card ℂ)
 let ψ : G → ℂ := (η R).1 δ
 refine ⟨fun c => c.liftOn' ψ fun g _ h => ?_, fun X => Subtype.ext <| LinearMap.ext fun v => ?_⟩
 · rcases isConj_iff.1 h with ⟨k, rfl⟩
   let hr : B.Hom R R := ⟨⟨⟨fun f x => f (x * k), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun w =>
    LinearMap.ext fun f => funext fun x => by
     change (1 : ℂ) * f (w⁻¹ * (x * k)) = 1 * f (w⁻¹ * x * k); rw [mul_assoc], pc _⟩
   have a := congr_fun (DFunLike.congr_fun (Subtype.ext_iff.1 (hη hr)) (R.1.toProj.ρ k δ)) (k *
    g * k⁻¹)
   have b := congr_fun (DFunLike.congr_fun ((η R).2.1 k) δ) (k * g)
   change (η R).1 (hr.1 _) _ = (η R).1 _ (k * g * k⁻¹ * k) at a
   change _ = 1 * ψ (k⁻¹ * (k * g)) at b
   rw [show hr.1 (R.1.toProj.ρ k δ) = δ from funext fun x => by
    change (1 : ℂ) * (if k⁻¹ * (x * k) = 1 then 1 else 0) = δ x
    simp only [one_mul, δ]; exact if_congr ⟨fun q => by
     rw [inv_mul_eq_iff_eq_mul, mul_one] at q; exact mul_right_cancel (q.trans (one_mul k).symm),
     fun q => by simp [q]⟩ rfl rfl, inv_mul_cancel_right] at a
   rw [one_mul, inv_mul_cancel_left] at b; exact (a.trans b).symm
 · let mv : B.Hom R X := ⟨⟨⟨fun (f : G → ℂ) => ∑ g, f g • X.1.toProj.ρ g v,
    fun a b => by rw [← sum_add_distrib]; exact sum_congr rfl fun g _ => add_smul (a g) (b g) _⟩,
    fun c a => by rw [smul_sum]; exact sum_congr rfl fun g _ => mul_smul c (a g) _⟩, fun k =>
     LinearMap.ext fun f => by
    change (∑ g, ((1 : ℂ) * f (k⁻¹ * g)) • _) = X.1.toProj.ρ k (∑ g, _)
    simp only [one_mul, map_sum, map_smul]
    refine (Fintype.sum_equiv (.mulLeft k) _ _ fun g => ?_).symm
    simpa [comp_apply] using congrArg (f g • ·) (DFunLike.congr_fun (X.1.toProj.map_mul k g) v),
     pc _⟩
   have hm : (η X).1 (mv.1 δ) = mv.1 ψ := DFunLike.congr_fun (Subtype.ext_iff.1 (hη mv)) δ
   rw [show mv.1 δ = v by change (∑ g, δ g • _) = v; simp [δ, X.1.toProj.map_one]] at hm
   exact (LinearMap.sum_apply univ (fun g => ψ g • X.1.toProj.ρ g) v).trans hm.symm
private def bg4_W (G : Type) [Group G] : Submodule ℂ (G × G → ℂ) where
 carrier := {φ | (∀ g h, g * h ≠ h * g → φ (g, h) = 0) ∧
  ∀ k g h, φ (k * g * k⁻¹, k * h * k⁻¹) = φ (g, h)}
 add_mem' a b := ⟨fun g h n => by simp [a.1 g h n, b.1 g h n], fun k g h => by simp [a.2 k g h, b.2
  k g h]⟩
 zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
 smul_mem' _ {_} a := ⟨fun g h n => by simp [a.1 g h n], fun k g h => by simp [a.2 k g h]⟩
private lemma bg4_fR (G : Type) [Group G] [Fintype G] :
 (buildYDCat G false).rank = finrank ℂ (bg4_W G) := by
 classical
 let B := buildYDCat G false; let W := bg4_W G
 let α (φ : W) (X : B.Obj) : B.Hom X X := ⟨∑ p : G × G, φ.1 p • X.1.toProj.ρ p.1 ∘ₗ X.1.proj p.2,
  fun k => LinearMap.ext fun v => by
   simp only [comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
   refine (Fintype.sum_equiv ((MulAut.conj k).toEquiv.prodCongr (MulAut.conj k).toEquiv) _ _
    fun ⟨g, h⟩ => ?_).symm
   have e1 := DFunLike.congr_fun (X.1.toProj.map_mul k g) (X.1.proj h v)
   have e2 := DFunLike.congr_fun (X.1.toProj.map_mul (k * g * k⁻¹) k) (X.1.proj h v)
   simp only [comp_apply, one_smul, inv_mul_cancel_right] at e1 e2
   change _ = φ.1 (k * g * k⁻¹, k * h * k⁻¹) • (X.1.toProj.ρ (k * g * k⁻¹)) _
   rw [φ.2.2 k g h]; congr 1; rw [e1, ← e2]; exact congrArg _ (X.1.proj_conj k h v),
  fun a => LinearMap.ext fun v => by
   simp only [comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
   refine sum_congr rfl fun ⟨g, h⟩ _ => ?_
   by_cases hc : g * h = h * g
   · have hp := (X.1.proj_conj g h v).symm; rw [hc, mul_inv_cancel_right] at hp
     dsimp only; congr 1; rw [ydPApp, eq_comm (a := h)]
     by_cases ha : a = h
     · rw [if_pos ha, ha, ← hp, ydPApp, if_pos rfl]
     · rw [if_neg ha, map_zero, ← hp, ydPApp, if_neg ha]
   · rw [φ.2.1 g h hc, zero_smul, zero_smul]⟩
 let R : B.Obj := ⟨grReg G (ntcOne G), Bool.noConfusion⟩
 let δ (h : G) (p : G × G) : ℂ := if p.1 = h ∧ p.2 = 1 then 1 else 0
 have hρ u (F : G × G → ℂ) x y : R.1.toProj.ρ u F (x, y) = F (u⁻¹ * x * u, u⁻¹ * y) := one_mul _
 have hp a (F : G × G → ℂ) x y : R.1.proj a F (x, y) = if x = a then F (x, y) else 0 := by
  change @ite _ (x = a) (Classical.decEq G x a) _ 0 = _; split_ifs <;> rfl
 refine bg4_nR B W α
  (fun a b _ => Subtype.ext <| by
   change (∑ x : G × G, (a.1 x + b.1 x) • _) = (∑ x, _) + ∑ x, _; simp only [add_smul,
    sum_add_distrib])
  (fun c a _ => Subtype.ext <| by
   change (∑ x : G × G, (c * a.1 x) • _) = c • ∑ x, _; simp only [mul_smul, smul_sum])
  (fun φ {_ _} f => Subtype.ext <| LinearMap.ext fun v => by
   simp only [α, B, buildYDCat, comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul]
   exact sum_congr rfl fun ⟨g, h⟩ _ => congrArg (φ.1 _ • ·) <|
    (congrArg _ (DFunLike.congr_fun (f.2.2 h) v)).symm.trans (DFunLike.congr_fun (f.2.1 g)
     _).symm)
  (fun φ h0 => Subtype.ext <| funext fun ⟨g, h⟩ => by
   by_cases hc : g * h = h * g
   · have e : (α φ R).1 (δ h) (h, g) = 0 :=
      congr_fun (DFunLike.congr_fun (Subtype.ext_iff.1 (h0 R)) (δ h)) (h, g)
     change _ = (0 : ℂ); rw [← e]
     refine (Eq.trans ?_ ((congr_fun (LinearMap.sum_apply univ (fun p : G × G =>
      φ.1 p • R.1.toProj.ρ p.1 ∘ₗ R.1.proj p.2) (δ h)) (h, g)).trans
      ((Finset.sum_apply _ _ _).trans (sum_eq_single (g, h) (fun ⟨x, y⟩ _ n => ?_)
       fun a => (a (mem_univ _)).elim))).symm)
     · refine ((congrArg (φ.1 _ * ·) ((hρ g _ h g).trans (hp h _ _ _))).trans ?_).symm
       simp [δ, show g⁻¹ * h * g = h by rw [mul_assoc, ← hc, inv_mul_cancel_left]]
     · refine (congrArg (φ.1 _ * ·) ((hρ x _ h g).trans (hp y _ _ _))).trans ?_
       by_cases hx : x = g
       · subst hx; rw [show x⁻¹ * h * x = h by rw [mul_assoc, ← hc, inv_mul_cancel_left]]
         simp [δ, show ¬h = y from fun q => n (Prod.ext rfl q.symm)]
       · simp [δ, inv_mul_eq_one, hx]
   · exact φ.2.1 g h hc)
  fun η hη => ?_
 let φ (p : G × G) : ℂ := (η R).1 (δ p.2) (p.2, p.1)
 have hW : φ ∈ W := ⟨fun g h hn => by
   let pr : B.Hom R R := ⟨⟨⟨fun F p => if p.2⁻¹ * p.1 * p.2 = h then F p else 0,
    fun a b => funext fun p => by
     change (if _ then a p + b p else 0) = (if _ then a p else 0) + if _ then b p else 0
     split_ifs <;> simp only [add_zero]⟩,
    fun c a => funext fun p => by
     change (if _ then c * a p else 0) = c * if _ then a p else 0
     split_ifs <;> simp only [mul_zero]⟩,
    fun u => LinearMap.ext fun F => funext fun ⟨x, y⟩ => by
     refine (if_congr Iff.rfl (hρ u F x y) rfl).trans (Eq.trans ?_ (hρ u _ x y).symm)
     exact if_congr (by dsimp only; rw [show (u⁻¹ * y)⁻¹ * (u⁻¹ * x * u) * (u⁻¹ * y) =
      y⁻¹ * x * y by group]) rfl rfl,
    fun a => LinearMap.ext fun F => funext fun ⟨x, y⟩ => by
     refine (if_congr Iff.rfl (hp a F x y) rfl).trans
      (Eq.trans ?_ (hp a (fun p => if p.2⁻¹ * p.1 * p.2 = h then F p else 0) x y).symm)
     dsimp only; split_ifs <;> rfl⟩
   have hd : pr.1 (δ h) = δ h := funext fun ⟨_, _⟩ => by
    change (if _ then δ h _ else 0) = δ h _; split_ifs with h1
    · rfl
    · exact (if_neg fun q : _ ∧ _ => h1 (by rw [q.1, q.2]; group)).symm
   have e := congr_fun (DFunLike.congr_fun (Subtype.ext_iff.1 (hη pr)) (δ h)) (h, g)
   change (η R).1 (pr.1 _) _ = if g⁻¹ * h * g = h then _ else 0 at e
   rw [hd] at e; exact e.trans (if_neg fun q => hn (by (conv_lhs => rw [← q]); group)),
  fun k g h => by
   let sh : B.Hom R R := ⟨⟨⟨fun F p => F (p.1, p.2 * k), fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun u => LinearMap.ext fun F => funext fun ⟨x, y⟩ =>
     (hρ u F x (y * k)).trans ((congrArg (fun z => F (_, z)) (mul_assoc _ _ _).symm).trans
      (hρ u (fun p => F (p.1, p.2 * k)) x y).symm),
    fun a => LinearMap.ext fun F => funext fun ⟨x, y⟩ =>
     (hp a F x (y * k)).trans (hp a (fun p => F (p.1, p.2 * k)) x y).symm⟩
   have hd : sh.1 (R.1.toProj.ρ k (δ h)) = δ (k * h * k⁻¹) := funext fun ⟨x, y⟩ =>
    (hρ k (δ h) x (y * k)).trans (if_congr (and_congr
     ⟨fun q : _ = h => by rw [← q]; group, fun q : x = _ => by rw [q]; group⟩
     ⟨fun q : k⁻¹ * (y * k) = 1 => mul_right_cancel
      (((inv_mul_eq_iff_eq_mul.1 q).trans (mul_one k)).trans (one_mul k).symm),
      fun q : y = 1 => by change k⁻¹ * (y * k) = 1; simp [q]⟩) rfl rfl)
   have a := congr_fun (DFunLike.congr_fun (Subtype.ext_iff.1 (hη sh)) (R.1.toProj.ρ k (δ h)))
    (k * h * k⁻¹, k * g * k⁻¹)
   have b := congr_fun (DFunLike.congr_fun ((η R).2.1 k) (δ h)) (k * h * k⁻¹, k * g)
   change (η R).1 (sh.1 _) _ = (η R).1 _ (_, k * g * k⁻¹ * k) at a
   rw [hd, inv_mul_cancel_right] at a
   refine a.trans (b.trans ((hρ k _ _ _).trans ?_))
   rw [inv_mul_cancel_left, show k⁻¹ * (k * h * k⁻¹) * k = h by group]⟩
 refine ⟨⟨φ, hW⟩, fun X => Subtype.ext <| LinearMap.ext fun v => ?_⟩
 conv_rhs => rw [show v = ∑ h, X.1.proj h v by simpa only [LinearMap.sum_apply, id_apply] using
  (DFunLike.congr_fun X.1.proj_sum v).symm, map_sum]
 refine ((LinearMap.sum_apply univ _ v).trans ((Fintype.sum_prod_type _).trans sum_comm)).trans
  (sum_congr rfl fun h _ => ?_)
 let mv : B.Hom R X := ⟨⟨⟨fun (F : G × G → ℂ) => ∑ g, F (g * h * g⁻¹, g) • X.1.toProj.ρ g (X.1.proj
  h v),
   fun a b => by rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_smul (a _) (b _) _⟩,
   fun c a => by rw [smul_sum]; exact sum_congr rfl fun _ _ => mul_smul c (a _) _⟩,
  fun k => LinearMap.ext fun F => by
   refine ((sum_congr rfl fun g _ => congrArg (· • _) (hρ k F (g * h * g⁻¹) g)).trans
    (Fintype.sum_equiv (.mulLeft k) _ _ fun g => ?_).symm).trans
     (map_sum (X.1.toProj.ρ k) _ _).symm
   simpa only [Equiv.coe_mulLeft, inv_mul_cancel_left, comp_apply, one_smul, map_smul,
    show k⁻¹ * (k * g * h * (k * g)⁻¹) * k = g * h * g⁻¹ by group] using
    congrArg (F (g * h * g⁻¹, g) • ·) (DFunLike.congr_fun (X.1.toProj.map_mul k g) (X.1.proj h v)),
  fun a => LinearMap.ext fun F => by
   refine (sum_congr rfl fun g _ => ?_).trans (map_sum (X.1.proj a) _ _).symm
   refine (congrArg (· • _) (hp a F (g * h * g⁻¹) g)).trans ?_
   rw [map_smul, X.1.proj_conj, ydPApp, eq_comm (a := a)]
   split_ifs with e
   · rw [e]
   · rw [zero_smul, smul_zero]⟩
 have hm : (η X).1 (mv.1 (δ h)) = mv.1 ((η R).1 (δ h)) :=
  DFunLike.congr_fun (Subtype.ext_iff.1 (hη mv)) _
 rw [show mv.1 (δ h) = X.1.proj h v from
  (sum_eq_single 1 (fun g _ n => by
    change (if _ ∧ g = 1 then (1 : ℂ) else 0) • _ = 0; rw [if_neg fun q => n q.2, zero_smul])
   fun a => (a (mem_univ 1)).elim).trans (by
    change (if _ ∧ (1 : G) = 1 then (1 : ℂ) else 0) • X.1.toProj.ρ 1 _ = _
    rw [if_pos ⟨by group, rfl⟩, one_smul, X.1.toProj.map_one, id_apply])] at hm
 rw [hm]; refine sum_congr rfl fun g _ => ?_
 by_cases hc : g * h = h * g
 · exact congrArg (fun z => (η R).1 (δ h) (z, g) • X.1.toProj.ρ g (X.1.proj h v))
    (show h = g * h * g⁻¹ by rw [hc, mul_inv_cancel_right])
 · have hd : R.1.proj (g * h * g⁻¹) (δ h) = 0 := funext fun ⟨x, y⟩ => (hp _ _ x y).trans <| by
    split_ifs with h1
    · exact if_neg fun q : x = h ∧ _ => hc (by
       have t := q.1.symm.trans h1; conv_rhs => rw [t, inv_mul_cancel_right])
    · rfl
   have e := congr_fun (DFunLike.congr_fun ((η R).2.2 (g * h * g⁻¹)) (δ h)) (g * h * g⁻¹, g)
   change (η R).1 (R.1.proj _ (δ h)) _ = R.1.proj _ _ _ at e
   rw [hd, map_zero] at e; have e' := e.trans ((hp _ _ _ _).trans (if_pos rfl))
   dsimp only [LinearMap.smul_apply, comp_apply]
   rw [hW.1 g h hc, ← e', zero_smul]; exact (zero_smul ℂ _).symm
private instance instGroupK32 : Group K32 := instGroupHeisenbergQuot 2
private instance instFintypeK32 : Fintype K32 := instFintypeHeisenbergQuot 2
private instance instDecEqK32 : DecidableEq K32 :=
 fun p q => decidable_of_iff (bg4_hE 2 p = bg4_hE 2 q) (bg4_hE 2).injective.eq_iff
private lemma z2Cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
 fin_cases x; exacts [Or.inl rfl, Or.inr rfl]
private lemma bg4_pR {G α : Type} [Group G] [Fintype G] [Fintype α] [DecidableEq α]
 (q : α → Prop) [DecidablePred q] (s : G → α → α) (hm : ∀ g h x, s (g * h) x = s g (s h x))
 (hq : ∀ g x, q (s g x) ↔ q x) (V : Submodule ℂ (α → ℂ))
 (hV : ∀ φ, φ ∈ V ↔ (∀ x, ¬q x → φ x = 0) ∧ ∀ g x, φ (s g x) = φ x) :
 (finrank ℂ V : ℂ) = (Fintype.card G : ℂ)⁻¹ * ∑ g, ∑ x, if q x ∧ s g x = x then (1 : ℂ) else 0 := by
 let N := (Fintype.card G : ℂ)⁻¹
 have c0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
 let P : (α → ℂ) →ₗ[ℂ] α → ℂ := ⟨⟨fun (φ : α → ℂ) x => if q x then N * ∑ g, φ (s g x) else 0,
  fun a b => funext fun x => by
   change (if q x then N * ∑ g, (a (s g x) + b (s g x)) else 0) =
    (if q x then _ else 0) + if q x then _ else 0
   split_ifs <;> simp only [sum_add_distrib, mul_add, add_zero]⟩,
  fun c a => funext fun x => by
   change (if q x then N * ∑ g, c * a (s g x) else 0) = c * if q x then _ else 0
   split_ifs <;> simp only [← mul_sum, mul_left_comm, mul_zero]⟩
 have h1 φ : P φ ∈ V := (hV _).2 ⟨fun _ h => if_neg h, fun k x => by
  change (if q (s k x) then _ else 0) = if q x then _ else 0; rw [if_congr (hq k x) rfl rfl]
  split_ifs
  · exact congrArg (_ * ·) <| Fintype.sum_equiv (.mulRight k) _ _ fun g => by
     dsimp only [Equiv.coe_mulRight]; rw [hm]
  · rfl⟩
 have h2 φ (h : φ ∈ V) : P φ = φ := funext fun x => by
  rcases (hV φ).1 h with ⟨hn, hi⟩; change (if q x then _ else 0) = _; split_ifs with c
  · simp only [N, hi _ x, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ c0]
  · exact (hn x c).symm
 let b₁ := finBasis ℂ V; let b₂ := Pi.basisFun ℂ α
 have t := Matrix.trace_mul_comm (toMatrix b₂ b₁ (P.codRestrict V h1)) (toMatrix b₁ b₂ V.subtype)
 rw [← toMatrix_comp, ← toMatrix_comp, show P.codRestrict V h1 ∘ₗ V.subtype = .id from
  LinearMap.ext fun φ => Subtype.ext (h2 φ φ.2), toMatrix_id, Matrix.trace_one, Fintype.card_fin,
  show V.subtype ∘ₗ P.codRestrict V h1 = P from rfl] at t
 rw [t]; conv_rhs => rw [sum_comm, mul_sum]
 refine sum_congr rfl fun x _ => ?_
 change P (Pi.single x 1) x = _; by_cases h : q x <;> simp [P, N, Pi.single_apply, h]
private lemma k32Props :
 Fintype.card K32 = 32 ∧ (buildYDCat K32 true).rank = 20 ∧
 (buildYDCat K32 false).rank = 352 ∧ ∃ g₀ : K32, Fintype.card {h : K32 // h * g₀ = g₀ * h} = 16 ∧
  ∀ h₁ h₂ : K32, h₁ * g₀ = g₀ * h₁ → h₂ * g₀ = g₀ * h₂ → h₁ * h₂ = h₂ * h₁ := by
 classical
 let π := castHom (dvd_mul_left 2 2) (ZMod 2)
 let v (p : K32) : ZMod 2 × ZMod 2 := (π p.a, π p.b)
 let ω (p q : K32) := π p.a * π q.b - π q.a * π p.b
 have h32 : Fintype.card K32 = 32 := (heisCard 2).trans (by norm_num)
 have hc p q : p * q = q * p ↔ ω p q = 0 := by
  have e : p * q * p⁻¹ * q⁻¹ = _ := bg4_hc (k := 2) p q
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, e]
  exact ⟨congrArg HeisenbergQuot.d, fun h => by change (⟨0, 0, ω p q⟩ : K32) = ⟨0, 0, 0⟩; rw [h]⟩
 have v0 {g} (h : v g = 0) p : ω g p = 0 := by
  simp only [ω, (Prod.mk.inj h).1, (Prod.mk.inj h).2, zero_mul, mul_zero, sub_self]
 have ab {g p q} (hg : v g ≠ 0) (hp : ω g p = 0) (hq : ω g q = 0) : ω p q = 0 := by
  have hl {x} (hx : ω g x = 0) : v x = 0 ∨ v x = v g := by
   have w : ∀ a b c d : ZMod 2, (a, b) ≠ 0 → a * d - c * b = 0 → (c, d) = 0 ∨ (c, d) = (a, b) := by
    intro a b c d h1 h2
    rcases z2Cases a with rfl | rfl <;> rcases z2Cases b with rfl | rfl <;>
     rcases z2Cases c with rfl | rfl <;> rcases z2Cases d with rfl | rfl
    all_goals first | exact (h1 rfl).elim | exact .inl rfl | exact .inr rfl |
     exact (one_ne_zero h2).elim
   exact w _ _ _ _ hg hx
  rcases hl hp with e | e
  · exact v0 e q
  · rcases hl hq with f | f <;> simp [ω, (Prod.mk.inj e).1, (Prod.mk.inj e).2,
     (Prod.mk.inj f).1, (Prod.mk.inj f).2, mul_comm]
 have k0 : (univ.filter fun p : K32 => v p = 0).card = 8 := by
  let s : Finset (ZMod 4) := {0, 2}
  have hs (x : ZMod 4) : π x = 0 ↔ x ∈ s := by
   simp only [s, mem_insert, mem_singleton]; fin_cases x <;>
    exact ⟨fun h => by first | exact .inl rfl | exact .inr rfl | exact (one_ne_zero h).elim,
     fun h => by rcases h with h | h <;> first | rfl | cases congrArg Fin.val h⟩
  rw [show (univ.filter fun p : K32 => v p = 0).card = (s ×ˢ s ×ˢ (univ : Finset (ZMod 2))).card
   from card_nbij' (fun p => (p.a, p.b, p.d)) (fun t => ⟨t.1, t.2.1, t.2.2⟩)
    (fun p h => by rcases Prod.mk.inj (mem_filter.1 h).2 with ⟨a, b⟩
                   exact mem_product.2 ⟨(hs _).1 a, mem_product.2 ⟨(hs _).1 b, mem_univ _⟩⟩)
    (fun ⟨a, b, _⟩ h => mem_filter.2 ⟨mem_univ _,
     Prod.ext ((hs a).2 (mem_product.1 h).1) ((hs b).2 (mem_product.1 (mem_product.1 h).2).1)⟩)
    (fun ⟨_, _, _⟩ _ => rfl) fun ⟨_, _, _⟩ _ => rfl, card_product, card_product,
   card_pair fun h => by cases congrArg Fin.val h]; rfl
 have k1 : (univ.filter fun p : K32 => ¬v p = 0).card = 24 := by
  linarith [card_filter_add_card_filter_not (s := univ) fun p : K32 => v p = 0,
   k0, (card_univ (α := K32)).trans h32]
 have hC {g} (hg : v g ≠ 0) : (univ.filter fun p : K32 => ω g p = 0).card = 16 := by
  have ⟨u, hu⟩ : ∃ u : K32, ω g u = 1 := by
   rcases z2Cases (π g.a) with a | a
   · exact ⟨⟨1, 0, 0⟩, by dsimp only [ω]; rw [a, show π g.b = 1 from
      (z2Cases _).resolve_left fun b => hg (Prod.ext a b)]; rfl⟩
   · exact ⟨⟨0, 1, 0⟩, by simp [ω, a]⟩
  have hw p : ω g (p * u) = ω g p + 1 := by
   change π g.a * π (p.b + u.b) - π (p.a + u.a) * π g.b = _; simp only [map_add]
   linear_combination hu
  have he : (univ.filter fun p => ω g p = 0).card = (univ.filter fun p => ¬ω g p = 0).card :=
   card_nbij' (· * u) (· * u⁻¹)
    (fun p h => mem_filter.2 ⟨mem_univ _, by rw [hw, (mem_filter.1 h).2]; exact one_ne_zero⟩)
    (fun q h => mem_filter.2 ⟨mem_univ _, by
     have t := hw (q * u⁻¹)
     rw [inv_mul_cancel_right, (z2Cases _).resolve_left (mem_filter.1 h).2] at t
     exact add_right_cancel (t.symm.trans (zero_add 1).symm)⟩)
    (fun _ _ => mul_inv_cancel_right _ _) fun _ _ => inv_mul_cancel_right _ _
  linarith [card_filter_add_card_filter_not (s := univ) fun p : K32 => ω g p = 0, he,
   (card_univ (α := K32)).trans h32]
 have cf g : (univ.filter fun p : K32 => g * p = p * g).card = if v g = 0 then 32 else 16 := by
  simp only [hc]; split_ifs with h
  · simp only [v0 h, filter_true, card_univ, h32]
  · exact hC h
 have s6 : ∑ g : K32, ((univ.filter fun p => g * p = p * g).card : ℂ) = 640 := by
  simp only [cf, Nat.cast_ite, sum_ite, sum_const, nsmul_eq_mul, k0, k1]; norm_num
 have h20 : Fintype.card (ConjClasses K32) = 20 := by
  let V : Submodule ℂ (K32 → ℂ) := ⟨⟨⟨{φ | ∀ g p, φ (g * p * g⁻¹) = φ p},
   fun a b g p => by simp [a g p, b g p]⟩, fun _ _ => rfl⟩, fun _ {_} a g p => by simp [a g p]⟩
  have r := bg4_pR (fun _ => True) (fun g p : K32 => g * p * g⁻¹) (fun _ _ _ => by group)
   (fun _ _ => .rfl) V fun _ => ⟨fun h => ⟨by simp, h⟩, And.right⟩
  let e : (ConjClasses K32 → ℂ) ≃ₗ[ℂ] V := ⟨⟨⟨fun φ => ⟨fun p => φ (.mk p), fun g _ =>
   congrArg φ (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, rfl⟩).symm)⟩, fun _ _ => rfl⟩,
   fun _ _ => rfl⟩, fun ψ c => c.liftOn' ψ.1 fun _ _ h => by
   rcases isConj_iff.1 h with ⟨g, rfl⟩; exact (ψ.2 g _).symm,
   fun _ => funext fun c => by rcases c.exists_rep with ⟨_, rfl⟩; rfl, fun _ => rfl⟩
  rw [← e.finrank_eq, finrank_fintype_fun_eq_card ℂ, h32] at r
  simp only [true_and, mul_inv_eq_iff_eq_mul, sum_boole, s6] at r; norm_num at r; exact_mod_cast r
 have r3 : (buildYDCat K32 false).rank = 352 := by
  let s (g : K32) (x : K32 × K32) := (g * x.1 * g⁻¹, g * x.2 * g⁻¹)
  have r := bg4_pR (fun x : K32 × K32 => x.1 * x.2 = x.2 * x.1) s
   (fun _ _ _ => Prod.ext (by dsimp only [s]; group) (by dsimp only [s]; group)) (fun k ⟨a, b⟩ => by
    dsimp only [s]; simpa only [map_mul, MulAut.conj_apply] using
     (MulAut.conj k).injective.eq_iff (a := a * b) (b := b * a))
   (bg4_W K32) fun _ => ⟨fun ⟨a, b⟩ => ⟨fun _ => a _ _, fun k _ => b k _ _⟩,
    fun ⟨a, b⟩ => ⟨fun _ _ => a (_, _), fun k _ _ => b k (_, _)⟩⟩
  have hf g : (∑ x, if x.1 * x.2 = x.2 * x.1 ∧ s g x = x then (1 : ℂ) else 0) =
    if v g = 0 then 640 else 256 := by
   rw [Fintype.sum_prod_type]; simp only [s, Prod.mk.injEq, mul_inv_eq_iff_eq_mul]; split_ifs with d
   · simp only [hc g, v0 d, and_self, and_true, sum_boole, s6]
   · simp only [hc, and_iff_right_of_imp fun h : ω g _ = 0 ∧ ω g _ = 0 => ab d h.1 h.2, ite_and,
      sum_ite_irrel, sum_const_zero, sum_boole, sum_ite, sum_const, add_zero, nsmul_eq_mul, hC d]
     norm_num
  rw [h32] at r; simp only [hf, sum_ite, sum_const, nsmul_eq_mul, k0, k1] at r; norm_num at r
  rw [bg4_fR]; exact_mod_cast r
 let z : K32 := ⟨1, 0, 0⟩
 have g0 : v z ≠ 0 := fun h => one_ne_zero (Prod.mk.inj h).1
 refine ⟨h32, (ydTrueRk K32).trans h20, r3, z, ?_,
  fun _ _ a b => (hc _ _).2 (ab g0 ((hc _ _).1 a.symm) ((hc _ _).1 b.symm))⟩
 rw [← hC g0, ← Fintype.card_coe]; exact Fintype.card_congr (.subtypeEquivRight fun _ => by
  simp only [mem_filter, mem_univ, true_and, ← hc, eq_comm])
private instance instGroupK512 : Group K512 where
 mul := K512.mulOp
 one := ⟨0, 0, 0, 0, 0⟩
 inv p := let π : ZMod 4 →+* ZMod 2 := castHom (dvd_mul_left 2 2) (ZMod 2)
  ⟨-p.a, -p.b, -p.u, -p.v, -p.d + π p.a * π p.b + π p.u * π p.v⟩
 mul_assoc p q r := by
  cases p; cases q; cases r; change K512.mulOp (K512.mulOp _ _) _ = K512.mulOp _ (K512.mulOp _ _)
  simp only [K512.mulOp, Nat.cast_add, Nat.cast_mul, bg4_ct (k := 2), map_add, add_assoc,
   K512.mk.injEq, true_and]; ring
 one_mul p := by cases p; change K512.mulOp ⟨0, 0, 0, 0, 0⟩ _ = _; simp [K512.mulOp]
 mul_one p := by cases p; change K512.mulOp _ ⟨0, 0, 0, 0, 0⟩ = _; simp [K512.mulOp]
 inv_mul_cancel p := by
  cases p; change K512.mulOp _ _ = ⟨0, 0, 0, 0, 0⟩
  simp only [K512.mulOp, Nat.cast_add, Nat.cast_mul, bg4_ct (k := 2), map_neg, neg_add_cancel,
   K512.mk.injEq, true_and]; ring
private def bg4_kE : K512 ≃ ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 × ZMod 2 where
 toFun p := (p.a, p.b, p.u, p.v, p.d)
 invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
 left_inv p := by cases p; rfl
 right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl
private instance instFintypeK512 : Fintype K512 := Fintype.ofEquiv _ bg4_kE.symm
private lemma k512_props :
 Fintype.card K512 = 512 ∧ IsSignCocycle k512SignCocycle ∧
 (∀ g : K512, K512.centralInv * g = g * K512.centralInv) ∧
 (∀ g : K512, k512SignCocycle K512.centralInv g = k512SignCocycle g K512.centralInv) ∧
 K512.centralInv ^ 2 = 1 ∧ k512SignCocycle K512.centralInv K512.centralInv = -1 ∧
 (∀ x y : K512, ∃ m : ℕ, x * y * x⁻¹ * y⁻¹ = K512.centralInv ^ m) ∧ (∀ g : K512, ∃ x y : K512,
  x * g = g * x ∧ y * g = g * y ∧ x * y * x⁻¹ * y⁻¹ = K512.centralInv) := by
 let π := castHom (dvd_mul_left 2 2) (ZMod 2)
 let ω (x y : K512) := π x.a * π y.b - π y.a * π x.b + (π x.u * π y.v - π y.u * π x.v)
 have E (x y : K512) : x * y * x⁻¹ * y⁻¹ = ⟨0, 0, 0, 0, ω x y⟩ := by
  change K512.mulOp (K512.mulOp (K512.mulOp x y) ⟨_, _, _, _, _⟩) ⟨_, _, _, _, _⟩ = _
  simp only [K512.mulOp, Nat.cast_add, Nat.cast_mul, bg4_ct (k := 2), map_add, map_neg,
   K512.mk.injEq, ω, π]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
 have C (x y : K512) : x * y = y * x ↔ ω x y = 0 := by
  rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, E]
  exact ⟨congrArg K512.d, fun h => by rw [h]; rfl⟩
 refine ⟨by simp only [Fintype.card_congr bg4_kE, Fintype.card_prod, ZMod.card],
  bg4_mS (k := 2) (·.d) (fun p q => p.a.val * q.b.val + p.u.val * q.v.val) rfl
   (fun _ => ⟨by change 0 * _ + 0 * _ = 0; simp, by change _ * 0 + _ * 0 = 0; simp⟩)
   (fun _ _ => rfl)
   (fun p q r => by
    simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]
    change p.a * q.b + p.u * q.v + ((p.a + q.a) * r.b + (p.u + q.u) * r.v) =
     _ + (p.a * (q.b + r.b) + p.u * (q.v + r.v)); ring) _
   (fun _ _ => by simp only [k512SignCocycle, add_assoc]),
  fun g => by simp [C, ω, K512.centralInv],
  fun g => by simp [k512SignCocycle, K512.centralInv, add_comm], rfl,
  by simp only [k512SignCocycle, K512.centralInv, val_one, val_zero]; norm_num,
  fun x y => by rcases z2Cases (ω x y) with h | h; exacts [⟨0, by simp [E, h]; rfl⟩,
   ⟨1, by simp [E, h]; rfl⟩], fun g => ?_⟩
 have K (a b : ZMod 4) (h : ¬(π a = 0 ∧ π b = 0)) : ∃ p q, π a * π q - π p * π b = 1 := by
  rcases z2Cases (π a) with ha | ha
  · exact ⟨1, 0, by rw [ha, (z2Cases _).resolve_left fun hb => h ⟨ha, hb⟩]; rfl⟩
  · exact ⟨0, 1, by simp [ha]⟩
 by_cases h1 : π g.a = 0 ∧ π g.b = 0
 · exact ⟨⟨1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, by simp [C, ω, h1], by simp [C, ω, h1],
    by simp [E, ω, K512.centralInv]⟩
 · by_cases h2 : π g.u = 0 ∧ π g.v = 0
   · exact ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩, by simp [C, ω, h2], by simp [C, ω, h2],
      by simp [E, ω, K512.centralInv]⟩
   · rcases K g.a g.b h1 with ⟨p, q, h3⟩; rcases K g.u g.v h2 with ⟨r, s, h4⟩
     exact ⟨⟨g.a, g.b, 0, 0, 0⟩, ⟨p, q, r, s, 0⟩, by simp [C, ω], (C _ _).2 (by
      rw [show ω ⟨p, q, r, s, 0⟩ g = -(π g.a * π q - π p * π g.b) - (π g.u * π s - π r * π g.v) by
       dsimp only [ω]; ring, h3, h4]; rfl), by simp [E, ω, h3, K512.centralInv]⟩
private noncomputable def k512Rep (conj : Bool) : ProjRep K512 k512SignCocycle :=
 let ζ : ℂ := if conj then -I else I
 { V := ZMod 4 × ZMod 4 → ℂ
   addCommGroup := inferInstance
   module := inferInstance
   finiteDimensional := inferInstance
   ρ := fun p =>
    { toFun := fun f xy =>
       ζ ^ (p.d.val + p.b.val * xy.1.val + p.v.val * xy.2.val) * f (xy.1 + p.a, xy.2 + p.u),
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _,
      map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
   map_one := LinearMap.ext fun f => funext fun ⟨x, y⟩ => by
    change ζ ^ (0 + 0 * x.val + 0 * y.val) * f (x + 0, y + 0) = f (x, y)
    simp only [zero_mul, add_zero, pow_zero, one_mul]
   map_mul := fun p q => LinearMap.ext fun f => funext fun ⟨x, y⟩ => by
    have hζ : ζ ^ 2 = -1 := by
     cases conj <;> simp only [ζ, Bool.false_eq_true, ↓reduceIte, neg_sq, I_sq]
    change ζ ^ _ * (ζ ^ _ * f (x + p.a + q.a, y + p.u + q.u)) = k512SignCocycle p q *
     (ζ ^ ((p * q).d.val + (p * q).b.val * x.val + (p * q).v.val * y.val) *
      f (x + (p.a + q.a), y + (p.u + q.u)))
    rw [add_assoc x, add_assoc y, ← mul_assoc, ← mul_assoc, ← pow_add]; congr 1
    let M := p.d.val + q.d.val + p.a.val * q.b.val + p.u.val * q.v.val
    have hd : (M : ZMod 2) = (p * q).d := by
     change _ = p.d + q.d + _; simp only [M, Nat.cast_add, natCast_zmod_val, add_assoc]
    rw [add_assoc (p * q).d.val, ← hd]; exact bg4_zw (k := 2) hζ (by
     change _ = _ + (((p.b + q.b).val * x.val + (p.v + q.v).val * y.val : ℕ) : ZMod 4)
     simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]; ring) }
private lemma k512Irr (conj : Bool) : (k512Rep conj).IsIrreducible := by
 let z : ℂ := if conj then -I else I
 have q : z = bg4_z 2 conj := by
  have e : exp ((Real.pi : ℂ) * I / 2) = I := by
   rw [show (Real.pi : ℂ) * I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]; simp
  cases conj <;> simp [z, bg4_z, neg_div, exp_neg, e]
 rcases bg4_zp 2 conj with ⟨u, _, hm, ho⟩; rw [← q] at u hm ho
 refine bg4_fI (α := ZMod 4 × ZMod 4) (k512Rep conj).ρ (fun ⟨c, d⟩ => ⟨fun p => ⟨0, p.1, 0, p.2, 0⟩,
  fun p => (z ^ (p.1.val * c.val + p.2.val * d.val))⁻¹, fun f ⟨x, y⟩ => ?_⟩)
  (fun ⟨c, d⟩ ⟨a, b⟩ => ⟨⟨c - a, 0, d - b, 0, 0⟩, funext fun ⟨x, y⟩ => ?_⟩)
 · rw [Fintype.sum_prod_type, show (∑ s : ZMod 4, ∑ t : ZMod 4, _) = ∑ s : ZMod 4, ∑ t : ZMod 4,
      z ^ (s.val * (x - c).val) * z ^ (t.val * (y - d).val) * f (x, y) from
    sum_congr rfl fun s _ => sum_congr rfl fun t _ => by
     change (z ^ _)⁻¹ * (z ^ (0 + s.val * x.val + t.val * y.val) * f (x + 0, y + 0)) = _
     rw [zero_add, add_zero, add_zero, ← mul_assoc, ← pow_add]; congr 1
     rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ u), ← pow_add, ← hm (s.val * x.val + _),
      ← hm (_ + _)]; congr 1; rw [← natCast_eq_natCast_iff']
     simp only [Nat.cast_add, Nat.cast_mul, natCast_zmod_val]; ring]
   simp only [← sum_mul, ← mul_sum, Prod.mk.injEq, Fintype.card_prod, ZMod.card]
   by_cases hx : x = c <;> by_cases hy : y = d <;>
    simp only [hx, hy, and_self, and_false, false_and, ↓reduceIte, sub_self, val_zero, mul_zero,
     pow_zero, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
     zero_mul, ne_eq, sub_eq_zero, not_false_eq_true, ho]
   ring
 · change z ^ (0 + 0 * _ + 0 * _) * (if (x + (c - a), y + (d - b)) = (c, d) then 1 else 0) = _
   simp only [zero_mul, add_zero, pow_zero, one_mul, Prod.mk.injEq, ← add_sub_assoc,
    sub_eq_iff_eq_add, add_comm c, add_comm d, add_left_inj]
end
section
open Complex LinearMap TensorProduct Finset Module
private lemma bg5_z {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsTwoTorsionCocycle β) :
 ∃ (β' : G → G → ℂ) (s : G → ℂ), IsSignCocycle β' ∧ (∀ g, s g ≠ 0) ∧ s 1 = 1 ∧
  ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹ := by
 classical
 rcases hβ.2 with ⟨c, hc0, hc⟩
 have hc1 : c 1 = 1 := by
  have q := hc 1 1; dsimp only at q
  rw [(hβ.1.2.1 1).1, mul_one, mul_one, mul_assoc, mul_inv_cancel₀ (hc0 1), mul_one] at q
  exact q.symm
 have hq : ∀ g, ∃ z : ℂ, z * z = c g := fun g => by
  rcases IsAlgClosed.exists_pow_nat_eq (c g) (by norm_num : 0 < 2) with ⟨z, hz⟩
  exact ⟨z, by rwa [sq] at hz⟩
 let s : G → ℂ := fun g => if g = 1 then 1 else (hq g).choose
 have hs2 : ∀ g, s g * s g = c g := fun g => by
  dsimp only [s]; split_ifs with h
  · rw [h, mul_one, hc1]
  · exact (hq g).choose_spec
 have hs0 : ∀ g, s g ≠ 0 := fun g h => hc0 g (by rw [← hs2 g, h, zero_mul])
 have hs1 : s 1 = 1 := if_pos rfl
 let β' : G → G → ℂ := fun g h => β g h * (s g)⁻¹ * (s h)⁻¹ * s (g * h)
 have hsq : ∀ g h, β' g h * β' g h = 1 := fun g h => by
  have e := hc g h; rw [← hs2 g, ← hs2 h, ← hs2 (g * h)] at e; dsimp only [β']
  have := hs0 g; have := hs0 h; have := hs0 (g * h); field_simp at e ⊢; linear_combination e
 refine ⟨β', s, ⟨⟨fun g h z => zero_ne_one (by have q := hsq g h; rwa [z, zero_mul] at q), fun g =>
  ⟨by dsimp only [β']; rw [(hβ.1.2.1 g).1, hs1, inv_one, one_mul g, one_mul, one_mul, mul_comm (s
   g)⁻¹, mul_inv_cancel₀ (hs0 g)],
   by dsimp only [β']; rw [(hβ.1.2.1 g).2, hs1, inv_one, mul_one g, one_mul, mul_one,
    inv_mul_cancel₀ (hs0 g)]⟩, fun g h k => by
    dsimp only [β']
    have := hs0 g; have := hs0 h; have := hs0 k; have := hs0 (g * h)
    have := hs0 (h * k); have := hs0 (g * h * k); have e := hβ.1.2.2 g h k
    field_simp; simp only [← mul_assoc] at e ⊢; linear_combination e * s (g * h * k)⟩, hsq⟩,
  hs0, hs1, fun g h => by dsimp only [β']; field_simp [hs0 g, hs0 h, hs0 (g * h)]⟩
private noncomputable def bg5_g {G : Type} [Group G] {β β' : G → G → ℂ} {s : G → ℂ}
 (hs0 : ∀ g, s g ≠ 0) (hs1 : s 1 = 1) (hr : ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹)
 (R : ProjRep G β') : ProjRep G β :=
 ⟨R.V, R.addCommGroup, R.module, R.finiteDimensional, fun g => s g • R.ρ g,
  by rw [hs1, one_smul, R.map_one], fun g h => ext fun v => by
    change s g • R.ρ g (s h • R.ρ h v) = β g h • (s (g * h) • R.ρ (g * h) v)
    rw [map_smul, smul_comm (s g), show R.ρ g (R.ρ h v) = β' g h • R.ρ (g * h) v from
     LinearMap.congr_fun (R.map_mul g h) v, smul_smul, smul_smul, smul_smul, hr g h]
    have := hs0 (g * h); congr 1; field_simp⟩
private lemma bg5_u {G : Type} [Group G] {β β' : G → G → ℂ} {s : G → ℂ}
 (hs0 : ∀ g, s g ≠ 0) (hr : ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹) (g h : G) :
 β' g h = β g h * (s g)⁻¹ * (s h)⁻¹ * ((s (g * h))⁻¹)⁻¹ := by
 have := hs0 g; have := hs0 h; have := hs0 (g * h); rw [hr g h]; field_simp
private noncomputable def bg5_M {G : Type} [Group G] {β β' : G → G → ℂ} {s : G → ℂ}
 (hs0 : ∀ g, s g ≠ 0) (hs1 : s 1 = 1) (hr : ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹)
 (R : ProjRep G β) : ProjRep G β' :=
 bg5_g (fun g => inv_ne_zero (hs0 g)) (by rw [hs1, inv_one]) (bg5_u hs0 hr) R
private noncomputable def bg5_v {G : Type} [Group G] [Fintype G] {β β' : G → G → ℂ} {s : G → ℂ}
 (hβ : IsNormTwoCocycle β) (hβ' : IsNormTwoCocycle β') (hs0 : ∀ g, s g ≠ 0) (hs1 : s 1 = 1)
 (hr : ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹) (b : Bool) (R : ProjRep G β') :
 AlgIso (g1Alg hβ b (bg5_g hs0 hs1 hr R)) (g1Alg hβ' b R) :=
 let _ := R.addCommGroup; let _ := R.module
 have hG : ∀ g (f : R.V →ₗ[ℂ] R.V), (g1Alg hβ b (bg5_g hs0 hs1 hr R)).carrier.1.toProj.ρ g f =
   (g1Alg hβ' b R).carrier.1.toProj.ρ g f := fun g f => ext fun v => by
  change (s g • R.ρ g) (f ((β g g⁻¹)⁻¹ • (s g⁻¹ • R.ρ g⁻¹ v))) = R.ρ g (f ((β' g g⁻¹)⁻¹ • R.ρ g⁻¹
   v))
  simp only [hr g g⁻¹, mul_inv_cancel, hs1, inv_one, mul_one, map_smul, LinearMap.smul_apply,
   smul_smul]
  have := hs0 g; have := hs0 g⁻¹; have := hβ'.1 g g⁻¹; congr 1; field_simp
 let A1 := g1Alg hβ b (bg5_g hs0 hs1 hr R); let A2 := g1Alg hβ' b R
 let u : A1.carrier.1.toProj.V →ₗ[ℂ] A2.carrier.1.toProj.V := LinearMap.id
 let w : A2.carrier.1.toProj.V →ₗ[ℂ] A1.carrier.1.toProj.V := LinearMap.id
 ⟨⟨⟨u, fun g => ext (hG g), fun _ => rfl⟩, ⟨w, fun g => ext fun f => (hG g f).symm, fun _ => rfl⟩,
   Subtype.ext rfl, Subtype.ext rfl⟩,
  Subtype.ext (TensorProduct.ext' fun _ _ => rfl), Subtype.ext (ext fun _ => rfl)⟩
private lemma bg5_J {G : Type} [Group G] {β β' : G → G → ℂ} {s : G → ℂ} (hs0 : ∀ g, s g ≠ 0)
 (hr : ∀ g h, β g h = β' g h * s g * s h * (s (g * h))⁻¹) : IsCoboundary β ↔ IsCoboundary β' := by
 have fwd {α γ : G → G → ℂ} {t : G → ℂ} (ht : ∀ g, t g ≠ 0)
   (hq : ∀ g h, α g h = γ g h * t g * t h * (t (g * h))⁻¹) : IsCoboundary γ → IsCoboundary α :=
  fun ⟨c, hc0, hc⟩ => ⟨fun g => c g * t g, fun g => mul_ne_zero (hc0 g) (ht g),
   fun g h => by rw [hq g h, hc g h]; have := ht (g * h); have := hc0 (g * h); field_simp⟩
 exact ⟨fwd (fun g => inv_ne_zero (hs0 g)) (bg5_u hs0 hr), fwd hs0 hr⟩
private lemma bg5_w {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
 (f : V →ₗ[ℂ] Dual ℂ V) (h : Function.Injective f) : Function.Bijective f :=
 ⟨h, (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 h⟩
private lemma bg5_I {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsSignCocycle β)
 (R : ProjRep G β) (hp : R.IsNonzero) (hl : finrank ℂ R.V ≤ 2) : R.IsTwistedSelfDual := by
 change 0 < finrank ℂ R.V at hp
 rcases (show finrank ℂ R.V = 1 ∨ finrank ℂ R.V = 2 by omega) with h1 | h2
 · let e := finBasisOfFinrankEq ℂ R.V h1; let c : G → ℂ := fun g => e.coord 0 (R.ρ g (e 0))
   have h1v : ∀ v, v = e.coord 0 v • e 0 := fun v => by
    simpa [Fin.sum_univ_one] using (e.sum_repr v).symm
   have hρ : ∀ g v, R.ρ g v = c g • v := fun g v => by
    conv_lhs => rw [h1v v, map_smul, h1v (R.ρ g (e 0)), smul_comm, ← h1v v]
   have hc0 : ∀ g, c g ≠ 0 := fun g z => e.ne_zero 0 (by
    simpa [R.ρInv_ρ_apply hβ.1, z] using congrArg (R.ρInv g) (hρ g (e 0)))
   have hcm : ∀ g h, c g * c h = β g h * c (g * h) := fun g h => by
    simpa only [comp_apply, LinearMap.smul_apply, hρ, map_smul, Basis.coord_apply, Basis.repr_self,
     Finsupp.single_eq_same, smul_eq_mul, mul_one] using congrArg (e.coord 0) (LinearMap.congr_fun
     (R.map_mul g h) (e 0))
   let Φ : R.V →ₗ[ℂ] Dual ℂ R.V := smulRight (e.coord 0) (e.coord 0)
   have hi : Function.Injective Φ := fun u v h => e.ext_elem fun i => by
    rw [Subsingleton.elim i 0]; simpa [Φ] using LinearMap.congr_fun h (e 0)
   exact ⟨⟨⟨fun g => Units.mk0 (c g * c g) (mul_ne_zero (hc0 g) (hc0 g)),
     Units.ext (by simp [c, R.map_one])⟩, fun g h => Units.ext (by
      simp only [Units.val_mul, Units.val_mk0]
      linear_combination -(c (g * h)) ^ 2 * hβ.2 g h +
       (c g * c h + β g h * c (g * h)) * (hcm g h).symm)⟩,
    LinearEquiv.ofBijective Φ (bg5_w Φ hi), fun g v w => by
     change e.coord 0 (R.ρ g v) * e.coord 0 (R.ρ g w) = c g * c g * (e.coord 0 v * e.coord 0 w)
     simp only [hρ, map_smul, smul_eq_mul]; ring⟩
 · let e := finBasisOfFinrankEq ℂ R.V h2; let M : G → Matrix (Fin 2) (Fin 2) ℂ := fun g => toMatrix
    e e (R.ρ g)
   have hM1 : M 1 = 1 := by simp [M, R.map_one]
   have hdm : ∀ g h, (M (g * h)).det = (M g).det * (M h).det := fun g h => by
    have := congrArg Matrix.det (show M g * M h = β g h • M (g * h) by simp [M, ← toMatrix_comp,
     R.map_mul])
    rwa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, sq, hβ.2 g h, one_mul, eq_comm] at this
   have hd0 : ∀ g, (M g).det ≠ 0 := fun g z => one_ne_zero (by
    have := hdm g g⁻¹; rwa [mul_inv_cancel, hM1, Matrix.det_one, z, zero_mul] at this)
   let Φ : R.V →ₗ[ℂ] Dual ℂ R.V := smulRight (e.coord 0) (e.coord 1) - smulRight (e.coord 1)
    (e.coord 0)
   have hi : Function.Injective Φ := fun u v h => e.ext_elem fun i => by
    have e0 := LinearMap.congr_fun h (e 0); have e1 := LinearMap.congr_fun h (e 1)
    simp only [Φ, LinearMap.sub_apply, smulRight_apply, LinearMap.smul_apply, Basis.coord_apply,
     Basis.repr_self,
     smul_eq_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : (0 : Fin 2) ≠ 1),
     Finsupp.single_eq_of_ne (by omega : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero, zero_sub,
     neg_inj] at e0 e1
    fin_cases i
    · exact e1
    · exact e0
   refine ⟨⟨⟨fun g => Units.mk0 (M g).det (hd0 g), Units.ext (by simp [hM1])⟩,
     fun g h => Units.ext (hdm g h)⟩, LinearEquiv.ofBijective Φ (bg5_w Φ hi), fun g v w => ?_⟩
   have hc : ∀ u i, e.coord i (R.ρ g u) = M g i 0 * e.coord 0 u + M g i 1 * e.coord 1 u := fun u i
    => by
    conv_lhs => rw [show u = e.coord 0 u • e 0 + e.coord 1 u • e 1 by
     have q := (e.sum_repr u).symm; rwa [Fin.sum_univ_two] at q]
    simp only [map_add, map_smul, smul_eq_mul, M, toMatrix_apply, Basis.coord_apply]; ring
   change e.coord 0 (R.ρ g v) * e.coord 1 (R.ρ g w) - e.coord 1 (R.ρ g v) * e.coord 0 (R.ρ g w) =
    (M g).det * (e.coord 0 v * e.coord 1 w - e.coord 1 v * e.coord 0 w)
   rw [hc v 0, hc v 1, hc w 0, hc w 1, Matrix.det_fin_two]; ring
private lemma bg5_F {z : ℂ} (hz : z * z = 1) {n : ℕ} (hn : Odd n) : z ^ n = z := by
 rcases hn with ⟨m, rfl⟩; rw [pow_add, pow_mul, sq, hz, one_pow, one_mul, pow_one]
private lemma bg5_H {α : Type} (A : Finset α) (τ : α → α)
 (hτ : ∀ x ∈ A, τ x ∈ A ∧ τ x ≠ x ∧ τ (τ x) = x) : Even A.card := by
 classical
 revert hτ; refine A.strongInductionOn fun A ih hτ => ?_
 rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
 · exact ⟨0, rfl⟩
 · rcases hτ x hx with ⟨ht, hn, hi⟩; let B := (A.erase x).erase (τ x)
   have hc : A.card = B.card + 2 := by
    have h1 := card_erase_add_one (mem_erase.2 ⟨hn, ht⟩); have h2 := card_erase_add_one hx
    change B.card + 1 = (A.erase x).card at h1; omega
   rcases ih B (Finset.ssubset_iff_subset_ne.2 ⟨(erase_subset _ _).trans (erase_subset _ _),
    fun e => by rw [e] at hc; omega⟩) (fun y hy => by
     rcases mem_erase.1 hy with ⟨h1, hy⟩; rcases mem_erase.1 hy with ⟨h2, hy⟩
     rcases hτ y hy with ⟨ty, yn, yi⟩
     exact ⟨mem_erase.2 ⟨fun e => h2 (by rw [← yi, e, hi]),
      mem_erase.2 ⟨fun e => h1 (by rw [← yi, e]), ty⟩⟩, yn, yi⟩) with ⟨r, hr⟩
   exact ⟨r + 1, by omega⟩
private lemma bg5_C {G : Type} [Group G] [Fintype G] (hn4 : ¬ (4 ∣ Fintype.card G))
 {β : G → G → ℂ} (hβ : IsTwoTorsionCocycle β) : IsCoboundary β := by
 classical
 rcases bg5_z hβ with ⟨β', s, hβ', hs0, _, hrel⟩; rw [bg5_J hs0 hrel]
 by_cases ho : Odd (Fintype.card G)
 · let P : G → ℂ := fun h => ∏ x : G, β' h x
   have hP2 : ∀ h, P h * P h = 1 := fun h => by
    dsimp only [P]; rw [← prod_mul_distrib]; exact prod_eq_one fun x _ => hβ'.2 h x
   have hP0 : ∀ h, P h ≠ 0 := fun h z => zero_ne_one (by rw [← hP2 h, z, zero_mul])
   refine ⟨P, hP0, fun a b => ?_⟩
   have q : (∏ k, (β' a b * β' (a * b) k)) = ∏ k, (β' b k * β' a (b * k)) :=
    prod_congr rfl fun k _ => hβ'.1.2.2 a b k
   simp only [prod_mul_distrib, prod_const, card_univ, bg5_F (hβ'.2 a b) ho] at q
   rw [show (∏ k, β' a (b * k)) = P a from Fintype.prod_equiv (Equiv.mulLeft b) _ _ fun _ =>
    rfl] at q
   rw [eq_mul_inv_iff_mul_eq₀ (hP0 (a * b)), mul_comm (P a)]; exact q
 · rcases Nat.not_odd_iff_even.1 ho with ⟨m, hm⟩
   have hmo : Odd m := Nat.not_even_iff_odd.1 fun ⟨r, hr⟩ => hn4 ⟨r, by omega⟩
   have ⟨r, hr⟩ : Even (univ.filter fun g : G => g * g ≠ 1).card :=
    bg5_H _ (·⁻¹) fun g hg => ⟨mem_filter.2 ⟨mem_univ _, fun h => (mem_filter.1 hg).2
     (inv_injective (by rw [mul_inv_rev, h, inv_one]))⟩,
     fun h => (mem_filter.1 hg).2 (by simpa [h] using mul_inv_cancel g), inv_inv g⟩
   have hp := card_filter_add_card_filter_not (s := (univ : Finset G)) (fun g : G => g * g = 1)
   have h0 : 0 < (univ.filter fun g : G => g * g = 1).card :=
    card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, mul_one 1⟩⟩
   rw [card_univ] at hp; change _ + (univ.filter fun g : G => g * g ≠ 1).card = _ at hp
   rcases exists_mem_ne (by omega : 1 < (univ.filter fun g : G => g * g = 1).card) 1 with ⟨t, ht,
    ht1⟩
   have ht2 : t * t = 1 := (mem_filter.1 ht).2
   rcases IsAlgClosed.exists_pow_nat_eq (β' t t) (by norm_num : 0 < 2) with ⟨ζ, hζ⟩; rw [sq] at hζ
   have hζ0 : ζ ≠ 0 := fun z => hβ'.1.1 t t (by simpa [z] using hζ.symm)
   let mkW : ℂ → Submodule ℂ (G → ℂ) := fun ε =>
    { carrier := {f | ∀ x, f (x * t) = ε * β' x t * f x}, zero_mem' := fun _ => by simp,
      add_mem' := @fun _ _ ha hb x => by simp only [Pi.add_apply, ha x, hb x, mul_add],
      smul_mem' := @fun c _ ha x => by simp only [Pi.smul_apply, smul_eq_mul, ha x]; ring }
   let Rr := twReg G hβ'.1
   have hWG : ∀ g (f : mkW ζ), Rr.ρ g f.1 ∈ mkW ζ := fun g f x => by
    change β' g (g⁻¹ * (x * t)) * f.1 (g⁻¹ * (x * t)) = ζ * β' x t * (β' g (g⁻¹ * x) * f.1 (g⁻¹ *
     x))
    rw [← mul_assoc g⁻¹ x t, f.2 (g⁻¹ * x)]
    have e := hβ'.1.2.2 g (g⁻¹ * x) t; rw [mul_inv_cancel_left] at e
    linear_combination -ζ * f.1 (g⁻¹ * x) * e
   let Ri : ProjRep G β' := ⟨mkW ζ, inferInstance, inferInstance, inferInstance,
    fun g => ⟨⟨fun f => ⟨Rr.ρ g f.1, hWG g f⟩, fun a b => Subtype.ext (map_add (Rr.ρ g) a.1 b.1)⟩,
     fun c a => Subtype.ext (map_smul (Rr.ρ g) c a.1)⟩,
    ext fun f => Subtype.ext (by change Rr.ρ 1 f.1 = f.1; rw [Rr.map_one]; rfl),
    fun g h => ext fun f => Subtype.ext (LinearMap.congr_fun (Rr.map_mul g h) f.1)⟩
   have hsp : ∀ ε : ℂ, ε * ε = β' t t → ∀ (f : G → ℂ),
     (fun y => (2 : ℂ)⁻¹ * (f y + ε⁻¹ * β' y t * f (y * t))) ∈ mkW ε := fun ε hε f x => by
    have hε0 : ε ≠ 0 := fun z => hβ'.1.1 t t (by simpa [z] using hε.symm)
    have e := hβ'.1.2.2 x t t; rw [ht2, (hβ'.1.2.1 x).2, mul_one] at e
    dsimp only; rw [mul_assoc x t t, ht2, mul_one]
    have h2 : ε⁻¹ * β' (x * t) t = ε * β' x t := mul_left_cancel₀ (mul_ne_zero hε0 (hβ'.1.1 x t))
     (by field_simp [hε0]; rw [e]; linear_combination -β' t t * hβ'.2 x t - (β' x t) ^ 2 * hε)
    rw [h2]; field_simp [hε0]; linear_combination -f (x * t) * hβ'.2 x t
   have hu : ∀ x, ζ⁻¹ * β' x t * (ζ * β' x t) = 1 := fun x => by
    field_simp [hζ0]; linear_combination hβ'.2 x t
   have hnz : (-ζ)⁻¹ = -ζ⁻¹ := by field_simp [hζ0]
   have ed : (mkW ζ × mkW (-ζ)) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := fun p => p.1.1 + p.2.1
      map_add' := fun p q => funext fun x => add_add_add_comm (p.1.1 x) (q.1.1 x) (p.2.1 x) (q.2.1
       x),
      map_smul' := fun c p => funext fun x => (mul_add c (p.1.1 x) (p.2.1 x)).symm,
      invFun := fun f => (⟨_, hsp ζ hζ f⟩, ⟨_, hsp (-ζ) (by rw [neg_mul_neg]; exact hζ) f⟩),
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => Prod.ext
       (Subtype.ext (funext fun x => by
        simp only [Pi.add_apply, ha x, hb x]
        linear_combination (2 : ℂ)⁻¹ * (a x - b x) * hu x))
       (Subtype.ext (funext fun x => by
        simp only [Pi.add_apply, ha x, hb x, hnz]
        linear_combination (2 : ℂ)⁻¹ * (b x - a x) * hu x)),
      right_inv := fun f => funext fun x => by
       simp only [Pi.add_apply, hnz]; ring }
   let rel : Setoid G := ⟨fun x y => y = x ∨ y = x * t, fun _ => Or.inl rfl,
    fun h => h.elim (Or.inl ∘ Eq.symm) fun e => Or.inr (by rw [e, mul_assoc, ht2, mul_one]),
    fun h₁ h₂ => by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
     simp [mul_assoc, ht2]⟩
   let sg : G → ℂ := fun x => if x = (@Quotient.mk G rel x).out then 1 else -1
   have hsg : ∀ x, sg (x * t) = -sg x := fun x => by
    have hq : @Quotient.mk G rel (x * t) = @Quotient.mk G rel x :=
     @Quotient.sound G rel _ _ (Or.inr (by rw [mul_assoc, ht2, mul_one]))
    have hne : x * t ≠ x := fun e => ht1 (mul_left_cancel (e.trans (mul_one x).symm))
    have ho' : (@Quotient.mk G rel x).out = x ∨ (@Quotient.mk G rel x).out = x * t :=
     @Quotient.exact G rel _ _ (Quotient.out_eq (@Quotient.mk G rel x)).symm
    dsimp only [sg]; rw [hq]; split_ifs with h1 h2 h2
    · exact (hne (h1.trans h2.symm)).elim
    · norm_num
    · norm_num
    · exact (ho'.elim (fun e => h2 e.symm) fun e => h1 e.symm).elim
   have ew : mkW ζ ≃ₗ[ℂ] mkW (-ζ) :=
    { toFun := fun f => ⟨fun x => sg x * f.1 x, fun x => by dsimp only; rw [hsg x, f.2 x]; ring⟩,
      map_add' := fun _ _ => Subtype.ext (funext fun _ => mul_add _ _ _),
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => by simp [mul_left_comm]),
      invFun := fun f => ⟨fun x => sg x * f.1 x, fun x => by dsimp only; rw [hsg x, f.2 x]; ring⟩,
      left_inv := fun _ => Subtype.ext (funext fun _ => by dsimp only [sg]; split_ifs <;> ring),
      right_inv := fun _ => Subtype.ext (funext fun _ => by dsimp only [sg]; split_ifs <;> ring) }
   have hfr : finrank ℂ Ri.V = m := by
    have := ed.finrank_eq; rw [finrank_prod, ← ew.finrank_eq,
     Module.finrank_fintype_fun_eq_card] at this
    change finrank ℂ (mkW ζ) = m; omega
   let c : G → ℂ := fun g => LinearMap.det (Ri.ρ g)
   have hcm : ∀ g h, c g * c h = β' g h * c (g * h) := fun g h => by
    simpa [c, LinearMap.det_smul, bg5_F (hβ'.2 g h) (hfr ▸ hmo)] using
     congrArg LinearMap.det (Ri.map_mul g h)
   have hc0 : ∀ g, c g ≠ 0 := fun g z => hβ'.1.1 g g⁻¹ (by
    simpa [z, show c 1 = 1 by simp [c, Ri.map_one]] using (hcm g g⁻¹).symm)
   exact ⟨c, hc0, fun g h => by rw [hcm g h, mul_assoc, mul_inv_cancel₀ (hc0 (g * h)), mul_one]⟩
private lemma bg5_f {G : Type} [Group G] {β : G → G → ℂ} (hβ : IsSignCocycle β) :
 IsTwoTorsionCocycle β :=
 ⟨hβ.1, 1, fun _ => one_ne_zero, fun g h => by simp [hβ.2 g h]⟩
private lemma bg5_R {G : Type} [Group G] [Fintype G] (hlt : Fintype.card G < 32)
 {β : G → G → ℂ} (hβ : IsSignCocycle β) : ∃ R : ProjRep G β, R.IsIrreducible ∧ R.IsTwistedSelfDual
  := by
 classical
 rcases prWedd G hβ.1 with ⟨I, hf, S, hSi, hSn, hSc, hw⟩; let _ := hf
 by_contra hn; push Not at hn
 have h3 : ∀ i, 3 ≤ finrank ℂ (S i).V := fun i => by
  by_contra h; exact hn (S i) (hSi i) (bg5_I hβ (S i) (hSi i).1 (by omega))
 let dR : I → ProjRep G β := fun i =>
  { V := Dual ℂ (S i).V, addCommGroup := inferInstance, module := inferInstance,
    finiteDimensional := inferInstance, ρ := fun g => Dual.transpose ((S i).ρInv g),
    map_one := (prDual hβ.1 (S i)).map_one, map_mul := fun g h => by
     dsimp only; have m := (prDual hβ.1 (S i)).map_mul g h; dsimp only [prDual] at m
     rwa [inv_eq_of_mul_eq_one_right (hβ.2 g h)] at m }
 have hdi : ∀ i, (dR i).IsIrreducible := fun i => by
  refine ⟨by change 0 < finrank ℂ (Dual ℂ _); rw [Subspace.dual_finrank_eq]; exact (hSi i).1,
   fun W hW => ?_⟩
  let an : Submodule ℂ (S i).V :=
   { carrier := {v | ∀ α ∈ W, (α : Dual ℂ _) v = 0}
     add_mem' := @fun _ _ hu hv α h => by simp [hu α h, hv α h]
     zero_mem' := fun _ _ => map_zero _
     smul_mem' := @fun c _ hv α h => by simp [hv α h] }
  rcases (hSi i).2 an (fun g v hv α hα => by
   have h0 : α ((β g⁻¹ g)⁻¹ • (S i).ρ g v) = 0 := by
    simpa only [dR, Dual.transpose_apply, ProjRep.ρInv, comp_apply, LinearMap.smul_apply, inv_inv]
     using hv _ (hW g⁻¹ α hα)
   rw [map_smul, smul_eq_mul] at h0; exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (hβ.1.1 g⁻¹
    g)))
   with hb | ht
  · refine Or.inr (Submodule.eq_top_of_finrank_eq ?_); by_contra hne
    have := W.finrank_le; rw [Subspace.dual_finrank_eq] at this hne
    let bw := finBasis ℂ W
    let rs : (S i).V →ₗ[ℂ] Fin (finrank ℂ W) → ℂ :=
     ⟨⟨fun v r => (bw r).1 v, fun _ _ => funext fun r => map_add (bw r).1 _ _⟩,
      fun _ _ => funext fun r => map_smul (bw r).1 _ _⟩
    have hkn : ker rs ≠ ⊥ := fun hk => by
     have := LinearMap.finrank_le_finrank_of_injective (ker_eq_bot.1 hk)
     rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hkn with ⟨v, hv, hv0⟩
    refine hv0 ((Submodule.mem_bot ℂ).1 (hb ▸ (fun α hα => ?_ : v ∈ an)))
    have he : α v = (∑ r, bw.repr ⟨α, hα⟩ r • (bw r).1) v := by
     simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun q : W => q.1 v) (bw.sum_repr ⟨α, hα⟩).symm
    rw [he, LinearMap.sum_apply]; refine sum_eq_zero fun r _ => ?_
    rw [LinearMap.smul_apply, show (bw r).1 v = 0 from congr_fun hv r, smul_zero]
  · exact Or.inl (eq_bot_iff.2 fun α hα => ext fun v => (ht ▸ Submodule.mem_top : v ∈ an) α hα)
 have hpk : ∀ i, ∃ j, j ≠ i ∧ Nonempty {T : (S j).V ≃ₗ[ℂ] Dual ℂ (S i).V //
   ∀ g, T.toLinearMap ∘ₗ (S j).ρ g = (dR i).ρ g ∘ₗ T.toLinearMap} := fun i => by
  rcases hSc (dR i) (hdi i) with ⟨j, ⟨T, hT⟩⟩
  refine ⟨j, fun e => ?_, ⟨⟨T, hT⟩⟩⟩; subst e
  exact hn (S j) (hSi j) ⟨1, T, fun g v w => by
   have q := LinearMap.congr_fun (LinearMap.congr_fun (hT g) v) ((S j).ρ g w)
   change T ((S j).ρ g v) ((S j).ρ g w) = T v ((S j).ρInv g ((S j).ρ g w)) at q
   rw [(S j).ρInv_ρ_apply hβ.1] at q; simpa using q⟩
 let σ : I → I := fun i => (hpk i).choose
 have hσn : ∀ i, σ i ≠ i := fun i => (hpk i).choose_spec.1
 have hσ2 : ∀ i, σ (σ i) = i := fun i => by
  rcases (hpk i).choose_spec.2 with ⟨T₁, hT₁⟩; rcases (hpk (σ i)).choose_spec.2 with ⟨T₂, hT₂⟩
  let ev : (S i).V →ₗ[ℂ] Dual ℂ (S (σ i)).V := (LinearMap.flip T₁.toLinearMap)
  have hi : Function.Injective ev := fun u v h => (finBasis ℂ (S i).V).ext_elem fun r => by
   simpa [ev] using LinearMap.congr_fun h (T₁.symm ((finBasis ℂ (S i).V).coord r))
  let evE := LinearEquiv.ofBijective ev ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank
   (by rw [Subspace.dual_finrank_eq, T₁.finrank_eq, Subspace.dual_finrank_eq])).1 hi⟩
  by_contra hne; refine hSn _ _ hne ⟨T₂.trans evE.symm, fun g => ext fun w => hi ?_⟩
  change evE (evE.symm (T₂ ((S (σ (σ i))).ρ g w))) = ev ((S i).ρ g (evE.symm (T₂ w)))
  rw [evE.apply_symm_apply, show T₂ ((S (σ (σ i))).ρ g w) = (dR (σ i)).ρ g (T₂ w) from
   LinearMap.congr_fun (hT₂ g) w]
  refine ext fun u => Eq.symm ?_
  have ht := LinearMap.congr_fun (LinearMap.congr_fun (hT₁ g) ((S (σ i)).ρInv g u)) ((S i).ρ g
   (evE.symm (T₂ w)))
  change T₁ ((S (σ i)).ρ g ((S (σ i)).ρInv g u)) _ = T₁ _ ((S i).ρInv g ((S i).ρ g _)) at ht
  rw [(S (σ i)).ρ_ρInv_apply hβ.1, (S i).ρInv_ρ_apply hβ.1] at ht
  exact ht.trans (LinearMap.congr_fun (evE.apply_symm_apply (T₂ w)) _)
 have hle : Fintype.card I ≤ 3 := by
  have : ∑ _i : I, 9 ≤ ∑ i, finrank ℂ (S i).V ^ 2 :=
   sum_le_sum fun i _ => by have := h3 i; nlinarith
  simp only [sum_const, card_univ, smul_eq_mul] at this; omega
 have hpos : 0 < Fintype.card I := Nat.pos_of_ne_zero fun z => @Fintype.card_ne_zero G _ _ (by
  let _ := Fintype.card_eq_zero_iff.1 z; dsimp only at hw; rw [univ_eq_empty, sum_empty]
   at hw; exact hw.symm)
 rcases bg5_H (univ : Finset I) σ (fun i _ => ⟨mem_univ _, hσn i, hσ2 i⟩) with ⟨r, hr⟩
 rw [card_univ] at hr; have hc2 : Fintype.card I = 2 := by omega
 rcases Fintype.card_pos_iff.1 hpos with ⟨i₀⟩; dsimp only at hw
 rw [show (univ : Finset I) = {i₀, σ i₀} from (eq_of_subset_of_card_le (subset_univ _)
  (by rw [card_univ, hc2, card_pair (hσn i₀).symm])).symm, sum_pair (hσn i₀).symm,
  show finrank ℂ (S (σ i₀)).V = finrank ℂ (S i₀).V by
   rcases (hpk i₀).choose_spec.2 with ⟨T, _⟩; rw [T.finrank_eq, Subspace.dual_finrank_eq]] at hw
 have : finrank ℂ (S i₀).V = 3 := by have := h3 i₀; nlinarith
 rcases bg5_C (by rw [← hw, this]; omega) (bg5_f hβ) with ⟨f, hf0, hfc⟩
 rcases hSc (cobRep hβ.1 f hf0 hfc) ⟨by change 0 < finrank ℂ ℂ; simp [Module.finrank_self], fun W _
  => by
  have := W.finrank_le; change finrank ℂ W ≤ finrank ℂ ℂ at this; rw [Module.finrank_self] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with z | o
  · exact Or.inl (Submodule.finrank_eq_zero.1 z)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (o.trans (Module.finrank_self ℂ).symm))⟩ with ⟨j,
     ⟨T, _⟩⟩
 have := T.finrank_eq.trans (Module.finrank_self ℂ); have := h3 j; omega
private lemma bg5_G {A E : Type} [CommGroup A] [Finite A] [CommGroup E] (K : Subgroup A)
 (hnt : K ≠ ⊤) (f : K →* E) {P : A → E → Prop} (mk : ∀ (a : A) (d : ℕ) (h : a ^ d ∈ K), 0 < d →
  ∃ e : E, e ^ d = f ⟨a ^ d, h⟩ ∧ P a e) :
 ∃ (a : A) (e : E) (K' : Subgroup A) (f' : K' →* E), Nat.card K < Nat.card K' ∧
  (∀ k : K, ∃ h : k.1 ∈ K', f' ⟨k.1, h⟩ = f k) ∧ P a e ∧
  ∀ x : K', ∃ (k : K) (z : ℤ), x.1 = k.1 * a ^ z ∧ f' x = f k * e ^ z := by
 classical
 let _ := Fintype.ofFinite A
 have ⟨a, haK⟩ : ∃ a, a ∉ K := by by_contra h; push Not at h; exact hnt (eq_top_iff.2 fun x _ => h
  x)
 have hx : ∃ m, 0 < m ∧ a ^ m ∈ K := ⟨Fintype.card A, Fintype.card_pos, by simp [pow_card_eq_one]⟩
 let d := Nat.find hx; have hdp : 0 < d := (Nat.find_spec hx).1; have had : a ^ d ∈ K :=
  (Nat.find_spec hx).2
 rcases mk a d had hdp with ⟨e, hed, hpe⟩
 have hdvd : ∀ z : ℤ, a ^ z ∈ K → (d : ℤ) ∣ z := fun z hz => by
  have hr : a ^ (z % d) ∈ K := by
   have h1 : a ^ ((d : ℤ) * (z / d)) ∈ K := by rw [zpow_mul, zpow_natCast]; exact K.zpow_mem had _
   have h2 : a ^ ((d : ℤ) * (z / d) + z % d) ∈ K := by rwa [Int.mul_ediv_add_emod]
   rw [zpow_add] at h2; simpa using K.mul_mem (K.inv_mem h1) h2
  have hd0 : (0 : ℤ) < d := Int.natCast_pos.2 hdp
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z hd0.ne')
  have := Int.emod_lt_of_pos z hd0; rw [hq, zpow_natCast] at hr
  exact q.eq_zero_or_pos.elim (fun e => Int.dvd_of_emod_eq_zero (by simpa [e] using hq))
   fun p => (Nat.find_min hx (by omega) ⟨p, hr⟩).elim
 let K' : Subgroup A :=
  { carrier := {x | ∃ (k : K) (z : ℤ), x = k.1 * a ^ z}
    mul_mem' := @fun _ _ ⟨k₁, z₁, e₁⟩ ⟨k₂, z₂, e₂⟩ =>
     ⟨k₁ * k₂, z₁ + z₂, by rw [e₁, e₂, zpow_add]; exact mul_mul_mul_comm _ _ _ _⟩
    one_mem' := ⟨1, 0, by simp⟩
    inv_mem' := @fun _ ⟨k, z, e₁⟩ => ⟨k⁻¹, -z, by rw [e₁, mul_inv, zpow_neg]; rfl⟩ }
 have hwd : ∀ (k₁ k₂ : K) (z₁ z₂ : ℤ), k₁.1 * a ^ z₁ = k₂.1 * a ^ z₂ →
   f k₁ * e ^ z₁ = f k₂ * e ^ z₂ := fun k₁ k₂ z₁ z₂ he => by
  have h0 : k₁.1 * k₂.1⁻¹ * a ^ (z₁ - z₂) = 1 := by
   rw [zpow_sub, mul_mul_mul_comm, he, ← mul_inv, mul_inv_cancel]
  rcases hdvd _ (eq_inv_of_mul_eq_one_right h0 ▸ K.inv_mem (k₁ * k₂⁻¹).2) with ⟨q, hq⟩
  have hk : k₁ * k₂⁻¹ = (⟨a ^ d, had⟩ : K) ^ (-q) := Subtype.ext (by
   change k₁.1 * k₂.1⁻¹ = (a ^ d) ^ (-q)
   rw [← zpow_natCast, ← zpow_mul, mul_neg, zpow_neg, ← hq]; exact eq_inv_of_mul_eq_one_left h0)
  have h1 : f (k₁ * k₂⁻¹) * e ^ (z₁ - z₂) = 1 := by
   rw [hk, map_zpow, hq, zpow_mul, zpow_natCast, hed, zpow_neg, inv_mul_cancel]
  rw [map_mul, map_inv, zpow_sub] at h1
  exact eq_of_mul_inv_eq_one (by rwa [mul_inv, mul_mul_mul_comm])
 let f' : K' →* E := ⟨⟨fun x => f x.2.choose * e ^ x.2.choose_spec.choose, by
  simpa using hwd _ 1 _ 0 (by simpa using (⟨1, K'.one_mem⟩ : K').2.choose_spec.choose_spec.symm)⟩,
  fun x y => by
   dsimp only; rw [hwd _ (x.2.choose * y.2.choose) _ (x.2.choose_spec.choose +
    y.2.choose_spec.choose)
    ((x * y).2.choose_spec.choose_spec.symm.trans ((congrArg₂ (· * ·)
     x.2.choose_spec.choose_spec y.2.choose_spec.choose_spec).trans
     (by rw [zpow_add]; exact mul_mul_mul_comm _ _ _ _))), map_mul, zpow_add]
   exact mul_mul_mul_comm _ _ _ _⟩
 exact ⟨a, e, K', f', by
   rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
   exact Fintype.card_lt_of_injective_of_notMem (fun k : K => (⟨k.1, k, 0, by simp⟩ : K'))
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    (b := ⟨a, (1 : K), 1, by simp⟩)
    (fun ⟨⟨w, hk⟩, h⟩ => haK ((show w = a from congrArg Subtype.val h) ▸ hk)),
  fun k => let m : k.1 ∈ K' := ⟨k, 0, by simp⟩
   ⟨m, by change f m.choose * e ^ m.choose_spec.choose = f k; rw [hwd m.choose k
    m.choose_spec.choose 0 (by simpa using m.choose_spec.choose_spec.symm), zpow_zero, mul_one]⟩,
  hpe, fun x => ⟨x.2.choose, x.2.choose_spec.choose, x.2.choose_spec.choose_spec, rfl⟩⟩
private def bg5_n {A E : Type} [Group A] [Group E] {K : Subgroup A} (h : ∀ a, a ∈ K)
 (f : K →* E) : A →* E := ⟨⟨fun a => f ⟨a, h a⟩, map_one f⟩, fun a b => map_mul f ⟨a, h a⟩ ⟨b, h b⟩⟩
private lemma bg5_A {A : Type} [Group A] [Fintype A] {K : Subgroup A}
 (h0 : Fintype.card A - Nat.card K ≤ 0) (a : A) : a ∈ K := by
 classical
 by_contra ha; rw [Nat.card_eq_fintype_card] at h0
 have := Fintype.card_lt_of_injective_of_notMem (Subtype.val : K → A) Subtype.val_injective
  (b := a) (fun ⟨⟨_, hx⟩, e⟩ => ha (e ▸ hx)); omega
private lemma bg5_B {A : Type} [CommGroup A] [Finite A] (H : Subgroup A) (μ : H →* ℂˣ) :
 ∃ χ : A →* ℂˣ, ∀ h : H, χ h.1 = μ h := by
 classical
 let _ := Fintype.ofFinite A
 suffices ∀ n (K : Subgroup A), Fintype.card A - Nat.card K ≤ n →
  ∀ ν : K →* ℂˣ, ∃ χ : A →* ℂˣ, ∀ k : K, χ k.1 = ν k from this _ H le_rfl μ
 intro n; induction n with
 | zero => exact fun K h0 ν => ⟨bg5_n (bg5_A h0) ν, fun _ => rfl⟩
 | succ m ih =>
  intro K hle ν; by_cases ht : K = ⊤
  · exact ⟨bg5_n (fun a => ht ▸ Subgroup.mem_top a) ν, fun _ => rfl⟩
  · rcases bg5_G K ht ν (P := fun _ _ => True) (fun a d hd hdp => by
     rcases IsAlgClosed.exists_pow_nat_eq (ν ⟨a ^ d, hd⟩ : ℂ) hdp with ⟨w, hw⟩
     exact ⟨Units.mk0 w fun z => Units.ne_zero _ (by rw [← hw, z, zero_pow hdp.ne']),
      Units.ext hw, trivial⟩) with ⟨_, _, K', ν', _, hk, _, _⟩
    have : Nat.card K' ≤ Fintype.card A := Nat.card_eq_fintype_card (α := A) ▸
     Nat.card_le_card_of_injective (Subtype.val : K' → A) Subtype.val_injective
    rcases ih K' (by omega) ν' with ⟨χ, hχ⟩
    exact ⟨χ, fun k => let ⟨h, e⟩ := hk k; (hχ ⟨k.1, h⟩).trans e⟩
private lemma bg5_D {A : Type} [CommGroup A] [Finite A] {β : A → A → ℂ} (hβ : IsSignCocycle β)
 (R : ProjRep A β) (hR : R.IsIrreducible) : R.IsTwistedSelfDual := by
 classical
 let _ := Fintype.ofFinite A; let ω : A → A → ℂ := fun x y => β x y * (β y x)⁻¹
 have hωc : ∀ x y, R.ρ x ∘ₗ R.ρ y = ω x y • (R.ρ y ∘ₗ R.ρ x) := fun x y => by
  rw [R.map_mul, R.map_mul, mul_comm y x, smul_smul]; simp [ω, mul_assoc, inv_mul_cancel₀ (hβ.1.1 y
   x)]
 have hωm : ∀ x₁ x₂ y, ω (x₁ * x₂) y = ω x₁ y * ω x₂ y := fun x₁ x₂ y => by
  have e1 := hβ.1.2.2 x₁ x₂ y; have e2 := hβ.1.2.2 y x₁ x₂; have e3 := hβ.1.2.2 x₁ y x₂
  rw [mul_comm y x₁] at e2; rw [mul_comm y x₂] at e3; dsimp only [ω]
  have h1 := hβ.1.1 x₁ x₂; field_simp [hβ.1.1 y x₁, hβ.1.1 y x₂, hβ.1.1 y (x₁ * x₂)]
  exact mul_left_cancel₀ h1 (by
   linear_combination β y x₁ * β y x₂ * e1 - β x₂ y * β y x₁ * e3 + β x₁ y * β x₂ y * e2)
 have hω1 : ∀ y, ω 1 y = 1 := fun y => by simp [ω, (hβ.1.2.1 y).1, (hβ.1.2.1 y).2]
 let Z : Subgroup A := ⟨⟨⟨{z | ∀ y, ω z y = 1}, fun h₁ h₂ y => by simp [hωm, h₁ y, h₂ y]⟩, hω1⟩,
  fun {z} hz y => by have := hωm z⁻¹ z y; rwa [inv_mul_cancel, hω1, hz y, mul_one, eq_comm] at this⟩
 let b := finBasis ℂ R.V; let i0 : Fin (finrank ℂ R.V) := ⟨0, hR.1⟩
 have hZs : ∀ z : Z, ∃ c : ℂ, c ≠ 0 ∧ R.ρ z.1 = c • LinearMap.id := fun z => by
  rcases prSchur R hR (R.ρ z.1) (fun y => by rw [hωc, z.2 y, one_smul]) with ⟨c, hc⟩
  exact ⟨c, fun h0 => b.ne_zero i0 (by
   simpa [R.ρInv_ρ_apply hβ.1, h0] using congrArg (R.ρInv z.1) (LinearMap.congr_fun hc (b i0))), hc⟩
 let μ : Z → ℂ := fun z => (hZs z).choose
 have hμ0 : ∀ z, μ z ≠ 0 := fun z => (hZs z).choose_spec.1
 have hμρ : ∀ z, R.ρ z.1 = μ z • LinearMap.id := fun z => (hZs z).choose_spec.2
 have hμm : ∀ u v : Z, μ u * μ v = β u.1 v.1 * μ (u * v) := fun u v => by
  have := congrArg (b.coord i0) (LinearMap.congr_fun (R.map_mul u.1 v.1) (b i0))
  change b.coord i0 (R.ρ u.1 (R.ρ v.1 _)) = b.coord i0 (β u.1 v.1 • R.ρ (u * v).1 _) at this
  have h1 : b.coord i0 (b i0) = 1 := by simp
  simp only [hμρ, LinearMap.smul_apply, id_apply, map_smul, smul_eq_mul, h1, mul_one] at this
  rwa [mul_comm (μ v)] at this
 rcases bg5_B Z ⟨⟨fun z => Units.mk0 (μ z * μ z) (mul_ne_zero (hμ0 z) (hμ0 z)), Units.ext (by
  have : μ 1 = 1 := by simpa [show (1 : Z).1 = 1 from rfl, R.map_one] using
   (congrArg (b.coord i0) (LinearMap.congr_fun (hμρ 1) (b i0))).symm
  simp [this])⟩, fun u v => Units.ext (by
   simp only [Units.val_mul, Units.val_mk0]
   linear_combination -(μ (u * v)) ^ 2 * hβ.2 u.1 v.1 + (μ u * μ v + β u.1 v.1 * μ (u * v)) * (hμm u
    v).symm)⟩
  with ⟨χ, hχ⟩
 let tr : (R.V →ₗ[ℂ] R.V) → ℂ := fun f => ∑ i, b.coord i (f (b i))
 let av : (R.V →ₗ[ℂ] Dual ℂ R.V) → (R.V →ₗ[ℂ] Dual ℂ R.V) :=
  fun S => ∑ g : A, (χ g : ℂ)⁻¹ • (Dual.transpose (R.ρ g) ∘ₗ S ∘ₗ R.ρ g)
 have htm : ∀ g : A, (χ g : ℂ)⁻¹ * tr (R.ρ g) ^ 2 =
   if g ∈ Z then (finrank ℂ R.V : ℂ) ^ 2 else 0 := fun g => by
  split_ifs with hg
  · rw [hμρ ⟨g, hg⟩, hχ ⟨g, hg⟩, show tr (μ ⟨g, hg⟩ • LinearMap.id) = μ ⟨g, hg⟩ * finrank ℂ R.V by
     have : ∀ i, b.coord i ((μ ⟨g, hg⟩ • (LinearMap.id : R.V →ₗ[ℂ] R.V)) (b i)) = μ ⟨g, hg⟩ :=
      fun i => by simp
     calc tr (μ ⟨g, hg⟩ • LinearMap.id) = ∑ _i, μ ⟨g, hg⟩ := sum_congr rfl fun i _ => this i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]]
    have hm0 := hμ0 ⟨g, hg⟩; change (μ ⟨g, hg⟩ * μ ⟨g, hg⟩)⁻¹ * _ = _; field_simp [hm0]
  · have ⟨y, hy⟩ : ∃ y, ω g y ≠ 1 := by by_contra h; push Not at h; exact hg h
    have hM : ∀ r, tr r = Matrix.trace (toMatrix b b r) := fun _ => by simp [tr, Matrix.trace,
     Matrix.diag, toMatrix_apply]
    have ht : tr (R.ρ g) = ω g y * tr (R.ρ g) := by
     have hc : R.ρ g = ω g y • (R.ρ y ∘ₗ (R.ρ g ∘ₗ R.ρInv y)) := by
      simpa [smul_comp, comp_assoc, R.ρ_comp_ρInv hβ.1] using congrArg (· ∘ₗ R.ρInv y) (hωc g y)
     conv_lhs => rw [hc]
     rw [show ∀ (c : ℂ) r, tr (c • r) = c * tr r from fun _ _ => by simp [tr, mul_sum],
      hM, toMatrix_comp b b b, Matrix.trace_mul_comm, ← toMatrix_comp b b b, ← hM,
      comp_assoc, R.ρInv_comp_ρ hβ.1, comp_id]
    have h0 : (ω g y - 1) * tr (R.ρ g) = 0 := by linear_combination ht.symm
    rw [(mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hy)]; simp
 have ⟨S₀, hS⟩ : ∃ S₀, av S₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have h0 : ∑ i, ∑ j, (av (smulRight (b.coord i) (b.coord j))) (b i) (b j) = 0 := by simp [hall]
  have he : (∑ i, ∑ j, (av (smulRight (b.coord i) (b.coord j))) (b i) (b j)) =
    ∑ g : A, (χ g : ℂ)⁻¹ * tr (R.ρ g) ^ 2 := by
   simp only [av, LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, Dual.transpose_apply,
    smulRight_apply,
    smul_eq_mul, tr, sq, sum_mul, mul_sum]
   refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  rw [he, show (∑ g : A, (χ g : ℂ)⁻¹ * tr (R.ρ g) ^ 2) =
    ∑ g : A, if g ∈ Z then (finrank ℂ R.V : ℂ) ^ 2 else 0 from sum_congr rfl fun g _ => htm g,
    sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul] at h0
  exact mul_ne_zero (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨1, mem_filter.2 ⟨mem_univ _, Z.one_mem⟩⟩))
   (pow_ne_zero 2 (Nat.cast_ne_zero.2 hR.1.ne')) h0
 let T := av S₀
 have hT : ∀ g v w, T (R.ρ g v) (R.ρ g w) = (χ g : ℂ) * T v w := fun g v w => by
  simp only [T, av, LinearMap.sum_apply, LinearMap.smul_apply, comp_apply, Dual.transpose_apply,
   mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
  change (χ x : ℂ)⁻¹ * S₀ (R.ρ x (R.ρ g v)) (R.ρ x (R.ρ g w)) =
   (χ g : ℂ) * ((χ (x * g) : ℂ)⁻¹ * S₀ (R.ρ (x * g) v) (R.ρ (x * g) w))
  rw [show R.ρ x (R.ρ g v) = β x g • R.ρ (x * g) v from LinearMap.congr_fun (R.map_mul x g) v,
   show R.ρ x (R.ρ g w) = β x g • R.ρ (x * g) w from LinearMap.congr_fun (R.map_mul x g) w,
   map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc (β x g), hβ.2 x
    g,
   one_mul, map_mul, Units.val_mul, mul_inv_rev]
  field_simp [Units.ne_zero (χ g), Units.ne_zero (χ x)]
 have hi : Function.Injective T := ker_eq_bot.1 ((hR.2 (ker T) fun g v hv => ext fun w => by
  change T (R.ρ g v) w = 0
  rw [← R.ρ_ρInv_apply hβ.1 g w, hT, show T v = 0 from hv, LinearMap.zero_apply,
   mul_zero]).resolve_right
  fun ht => hS (ext fun v => show v ∈ ker T from ht.symm ▸ Submodule.mem_top))
 exact ⟨χ, LinearEquiv.ofBijective T (bg5_w T hi), hT⟩
private structure bg5_d (H : Type) where
 fst : H
 snd : ℂˣ
private lemma bg5_O {H : Type} [CommGroup H] [Finite H] (r : H → H → ℂˣ)
 (ha : ∀ x y z, r x y * r (x * y) z = r y z * r x (y * z)) (hs : ∀ x y, r x y = r y x) :
 ∃ u : H → ℂˣ, ∀ x y, r x y = u (x * y) * (u x)⁻¹ * (u y)⁻¹ := by
 classical
 let _ := Fintype.ofFinite H
 have hr1 : ∀ x, r 1 x = r 1 1 ∧ r x 1 = r 1 1 := fun x => by
  have e := ha 1 1 x; rw [one_mul, one_mul] at e
  exact ⟨(mul_right_cancel e).symm, (hs x 1).trans (mul_right_cancel e).symm⟩
 let q : H → H → ℂˣ := fun x y => r x y * (r 1 1)⁻¹
 have hq1 : ∀ x, q 1 x = 1 ∧ q x 1 = 1 := fun x =>
  ⟨by simp [q, (hr1 x).1], by simp [q, (hr1 x).2]⟩
 let _ : CommGroup (bg5_d H) :=
  { mul := fun p t => ⟨p.1 * t.1, p.2 * t.2 * q p.1 t.1⟩, one := ⟨1, 1⟩,
    inv := fun p => ⟨p.1⁻¹, p.2⁻¹ * (q p.1 p.1⁻¹)⁻¹⟩,
    mul_assoc := fun ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩ => by
     refine (show ∀ x₁ x₂ y₁ y₂, x₁ = x₂ → y₁ = y₂ → bg5_d.mk x₁ y₁ = bg5_d.mk x₂ y₂ from
      fun _ _ _ _ e1 e2 => e1 ▸ e2 ▸ rfl) _ _ _ _ (mul_assoc a b c) (Units.ext ?_)
     have ec2 : (r a b : ℂ) * r (a * b) c = r b c * r a (b * c) := by
      simpa only [Units.val_mul] using congrArg Units.val (ha a b c)
     change (u : ℂ) * v * q a b * w * q (a * b) c = u * (v * w * q b c) * q a (b * c)
     dsimp only [q]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
     linear_combination (u : ℂ) * v * w * ((r 1 1 : ℂ)⁻¹) ^ 2 * ec2,
    one_mul := fun ⟨a, u⟩ => by change bg5_d.mk (1 * a) (1 * u * q 1 a) = _; simp [(hq1 a).1],
    mul_one := fun ⟨a, u⟩ => by change bg5_d.mk (a * 1) (u * 1 * q a 1) = _; simp [(hq1 a).2],
    inv_mul_cancel := fun ⟨a, u⟩ => by
     change bg5_d.mk (a⁻¹ * a) (u⁻¹ * (q a a⁻¹)⁻¹ * u * q a⁻¹ a) = ⟨1, 1⟩
     rw [inv_mul_cancel, show q a⁻¹ a = q a a⁻¹ by dsimp only [q]; rw [hs]]
     congr 1; exact Units.ext (by push_cast; field_simp),
    mul_comm := fun ⟨a, u⟩ ⟨b, v⟩ => by
     change bg5_d.mk (a * b) (u * v * q a b) = ⟨b * a, v * u * q b a⟩
     simp [q, mul_comm a b, mul_comm u v, hs a b] }
 let pr : bg5_d H →* H := ⟨⟨bg5_d.fst, rfl⟩, fun _ _ => rfl⟩
 have hp1 : ∀ (z : ℂˣ) n, (⟨1, z⟩ : bg5_d H) ^ n = ⟨1, z ^ n⟩ := fun z n => by
  induction n with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, pow_succ]; change bg5_d.mk (1 * 1) (z ^ m * z * q 1 1) = _; simp
    [(hq1 1).1]
 have hsp : ∀ n (K : Subgroup H), Fintype.card H - Nat.card K ≤ n →
   ∀ s : K →* bg5_d H, (∀ k, (s k).1 = k.1) → ∃ S : H →* bg5_d H, ∀ h, (S h).1 = h := by
  intro n; induction n with
  | zero => exact fun K h0 s hs1 => ⟨bg5_n (bg5_A h0) s, fun a => hs1 _⟩
  | succ m ih =>
   intro K hle s hs1; by_cases ht : K = ⊤
   · exact ⟨bg5_n (fun a => ht ▸ Subgroup.mem_top a) s, fun a => hs1 _⟩
   · rcases bg5_G K ht s (P := fun a e => e.1 = a) (fun a d hd hdp => by
      let tg : ℂˣ := (s ⟨a ^ d, hd⟩).2 * ((⟨a, 1⟩ : bg5_d H) ^ d).2⁻¹
      rcases IsAlgClosed.exists_pow_nat_eq (tg : ℂ) hdp with ⟨w, hw⟩
      let wu : ℂˣ := Units.mk0 w fun z => Units.ne_zero tg (by rw [← hw, z, zero_pow hdp.ne'])
      refine ⟨⟨a, 1⟩ * ⟨1, wu⟩, ?_, mul_one a⟩
      rw [mul_pow, hp1, show wu ^ d = tg from Units.ext hw]
      have hf1 : ((⟨a, 1⟩ : bg5_d H) ^ d).1 = a ^ d := map_pow pr ⟨a, 1⟩ d
      have hs1' := hs1 ⟨a ^ d, hd⟩; dsimp only [tg]
      cases hp : (⟨a, 1⟩ : bg5_d H) ^ d with | mk x1 x2 =>
      cases hsd : s ⟨a ^ d, hd⟩ with | mk s1 s2 =>
      rw [hp] at hf1; rw [hsd] at hs1'; dsimp only at hf1 hs1'
      change bg5_d.mk (x1 * 1) (x2 * (s2 * x2⁻¹) * q x1 1) = ⟨s1, s2⟩
      rw [mul_one, (hq1 _).2, mul_one, hf1, hs1', mul_comm s2, mul_inv_cancel_left]) with ⟨a, ea,
       K', s', _, _, hea, hrp⟩
     have : Nat.card K' ≤ Fintype.card H := Nat.card_eq_fintype_card (α := H) ▸
      Nat.card_le_card_of_injective (Subtype.val : K' → H) Subtype.val_injective
     exact ih K' (by omega) s' fun x => by
      rcases hrp x with ⟨k, z, hx, hf⟩
      change pr (s' x) = x.1; rw [hf, map_mul, map_zpow, show pr (s k) = k.1 from hs1 k, show pr ea
       = a from hea, hx]
 rcases hsp _ ⊥ (Nat.sub_le _ _) ⟨⟨fun _ => 1, rfl⟩, fun _ _ => (mul_one 1).symm⟩
  (fun k => (Subgroup.mem_bot.1 k.2).symm) with ⟨S, hS⟩
 refine ⟨fun x => (S x).2 * (r 1 1)⁻¹, fun x y => Units.ext ?_⟩
 have m : (S (x * y)).2 = (S x).2 * (S y).2 * (r x y * (r 1 1)⁻¹) := by
  have e := congrArg bg5_d.snd (map_mul S x y)
  change (S (x * y)).2 = (S x).2 * (S y).2 * q (S x).1 (S y).1 at e; rwa [hS x, hS y] at e
 have ec := congrArg Units.val m; push_cast at ec ⊢; field_simp at ec ⊢; linear_combination -ec
private lemma bg5_j {G M : Type} [Group G] [Group M] {f : G → M} (h : ∀ a b, f (a * b) = f a * f b)
 :
 f 1 = 1 ∧ ∀ a, f a⁻¹ = (f a)⁻¹ := by
 have h1 : f 1 = 1 := mul_left_cancel ((h 1 1).symm.trans (by rw [one_mul, mul_one]))
 exact ⟨h1, fun a => eq_inv_of_mul_eq_one_left (by rw [← h, inv_mul_cancel, h1])⟩
private lemma bg5_N {A : Type} [CommGroup A] [Fintype A] (P : PointedConnectedAlg A)
 (hP : P.InducesOrderTwoReflection) : P.IsGaugeAntiautomorphic ∧ ∃ f : A → P.support,
 (∀ a k, P.skewPairing (f a) k = (P.braidChar a k.1 * P.braidChar k.1 a)⁻¹) ∧
 (∀ a, a * (f a).1 * (f (a * (f a).1)).1 = a) ∧
 ∀ a, P.braidChar (a * (f a).1) (a * (f a).1) = P.braidChar a a := by
 classical
 rcases hP with ⟨hbnd, hrnd, f, hf, hinv⟩
 let bq : A → A → ℂˣ := fun a b => P.braidChar a b * P.braidChar b a
 have ql (a₁ a₂ b) : bq (a₁ * a₂) b = bq a₁ b * bq a₂ b := by
  dsimp only [bq]; simp only [P.braid_mul_left, P.braid_mul_right, mul_mul_mul_comm]
 have qr (a b₁ b₂) : bq a (b₁ * b₂) = bq a b₁ * bq a b₂ := by
  dsimp only [bq]; simp only [P.braid_mul_left, P.braid_mul_right, mul_mul_mul_comm]
 have sp (u v : P.support) : P.skewPairing u v * P.skewPairing v u = bq u.1 v.1 :=
  Units.ext (by simp [PointedConnectedAlg.skewPairing, bq]; field_simp)
 have rl (x₁ x₂ y : P.support) : P.skewPairing (x₁ * x₂) y =
   P.skewPairing x₁ y * P.skewPairing x₂ y := by
  have e1 := P.cocycle_assoc x₁ x₂ y; have e2 := P.cocycle_assoc y x₁ x₂
  have e3 := P.cocycle_assoc x₁ y x₂; rw [mul_comm y x₁] at e2; rw [mul_comm y x₂] at e3
  have h : P.cocycle (x₁ * x₂) y * P.cocycle y x₁ * P.cocycle y x₂ =
    P.cocycle y (x₁ * x₂) * P.cocycle x₁ y * P.cocycle x₂ y :=
   mul_left_cancel (a := P.cocycle x₁ x₂ * P.cocycle (x₁ * y) x₂) (calc
    _ = P.cocycle x₁ x₂ * P.cocycle (x₁ * x₂) y * (P.cocycle y x₁ * P.cocycle (x₁ * y) x₂) *
       P.cocycle y x₂ := by simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = P.cocycle y x₂ * P.cocycle x₁ (x₂ * y) * P.cocycle x₂ y * P.cocycle x₁ x₂ *
       P.cocycle y (x₁ * x₂) := by rw [e1, e2]; simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [← e3]; simp only [mul_assoc, mul_left_comm, mul_comm])
  have h' : P.cocycle y (x₁ * x₂) * (P.cocycle (x₁ * x₂) y)⁻¹ =
    P.cocycle y x₁ * (P.cocycle x₁ y)⁻¹ * (P.cocycle y x₂ * (P.cocycle x₂ y)⁻¹) := Units.ext (by
   have eh := congrArg Units.val h
   simp only [Units.val_mul, Units.val_inv_eq_inv_val] at eh ⊢
   field_simp; linear_combination -eh)
  simp only [PointedConnectedAlg.skewPairing, Subgroup.coe_mul, P.braid_mul_left]
  calc P.braidChar x₁.1 y.1 * P.braidChar x₂.1 y.1 * P.cocycle y (x₁ * x₂) *
     (P.cocycle (x₁ * x₂) y)⁻¹
    = P.braidChar x₁.1 y.1 * P.braidChar x₂.1 y.1 *
      (P.cocycle y (x₁ * x₂) * (P.cocycle (x₁ * x₂) y)⁻¹) := by simp only [mul_assoc]
   _ = _ := by rw [h']; simp only [mul_assoc, mul_left_comm, mul_comm]
 have rr (x y₁ y₂ : P.support) : P.skewPairing x (y₁ * y₂) =
   P.skewPairing x y₁ * P.skewPairing x y₂ :=
  eq_of_mul_inv_eq_one (by
   have s1 := sp x (y₁ * y₂); have s2 := sp x y₁; have s3 := sp x y₂
   rw [rl y₁ y₂ x, Subgroup.coe_mul, qr x.1 y₁.1 y₂.1, ← s2, ← s3] at s1
   exact Units.ext (by
    have es := congrArg Units.val s1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_one] at es ⊢
    field_simp at es ⊢; linear_combination es))
 have fm (a b) : f (a * b) = f a * f b := eq_of_mul_inv_eq_one (hrnd _ fun k => by
  rw [rl, (bg5_j (f := fun u => P.skewPairing u k) (fun u v => rl u v k)).2, rl, hf, hf, hf]
  change (bq (a * b) k.1)⁻¹ * ((bq a k.1)⁻¹ * (bq b k.1)⁻¹)⁻¹ = 1
  rw [ql, mul_inv, mul_inv_cancel])
 have ort (χ₁ χ₂ : A →* ℂˣ) (hn : χ₁ ≠ χ₂) : ∑ b : A, (χ₁ b : ℂ) * (χ₂ b : ℂ)⁻¹ = 0 := by
  have ⟨b₀, hb⟩ : ∃ b, χ₁ b ≠ χ₂ b := by by_contra h; push Not at h; exact hn (DFunLike.ext _ _ h)
  refine (mul_eq_zero (a := (χ₁ b₀ : ℂ) * (χ₂ b₀ : ℂ)⁻¹ - 1).1 ?_).resolve_left
   (sub_ne_zero.2 fun h => hb (eq_of_mul_inv_eq_one (Units.ext (by simpa using h))))
  rw [sub_mul, one_mul, mul_sum,
   show (∑ b, (χ₁ b₀ : ℂ) * (χ₂ b₀ : ℂ)⁻¹ * ((χ₁ b : ℂ) * (χ₂ b : ℂ)⁻¹)) =
    ∑ b, (χ₁ (b₀ * b) : ℂ) * (χ₂ (b₀ * b) : ℂ)⁻¹ from
    sum_congr rfl fun b _ => by simp only [map_mul, Units.val_mul, mul_inv]; ring,
   show (∑ b, (χ₁ (b₀ * b) : ℂ) * (χ₂ (b₀ * b) : ℂ)⁻¹) = ∑ b, (χ₁ b : ℂ) * (χ₂ b : ℂ)⁻¹ from
    Fintype.sum_equiv (Equiv.mulLeft b₀) _ _ fun _ => rfl,
   sub_self]
 let tC : A → A →* ℂˣ := fun a => ⟨⟨bq a, (bg5_j (qr a)).1⟩, qr a⟩
 have fs : Function.Surjective f := fun x => by
  rcases bg5_B P.support ⟨⟨fun k => (P.skewPairing x k)⁻¹, by simp [(bg5_j (rr x)).1]⟩,
   fun u v => by simp [rr, mul_comm]⟩ with ⟨χ, hχ⟩
  have ⟨a, ha⟩ : ∃ a, tC a = χ := by
   by_contra hn
   have h0 : ∑ b : A, (χ b : ℂ) * ∑ a : A, (tC a b : ℂ)⁻¹ = 0 := by
    simpa only [mul_sum] using (sum_comm (f := fun a b => (χ b : ℂ) * (tC a b : ℂ)⁻¹)).symm.trans
     (sum_eq_zero fun a _ => ort χ (tC a) fun e => hn ⟨a, e.symm⟩)
   have hi (b : A) : ∑ a : A, (tC a b : ℂ)⁻¹ = if b = 1 then (Fintype.card A : ℂ) else 0 := by
    by_cases hb : b = 1
    · subst hb; simp [tC, (bg5_j (qr _)).1]
    · rw [if_neg hb]
      let ψ : A →* ℂˣ := ⟨⟨fun a => (bq a b)⁻¹, by simp [(bg5_j (f := fun u => bq u b) fun u v => ql
       u v b).1]⟩,
       fun u v => by simp [ql, mul_comm]⟩
      simpa only [ψ, tC, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, Units.val_one,
       inv_one, mul_one, Units.val_inv_eq_inv_val] using ort ψ 1 fun e => hb (hbnd b fun a => by
        rw [mul_comm]; exact inv_eq_one.1 (congrFun (congrArg DFunLike.coe e) a))
   have h1 : (χ 1 : ℂ) * Fintype.card A = 0 := by
    simpa only [hi, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using h0
   rw [map_one, Units.val_one, one_mul] at h1
   exact (Nat.cast_ne_zero (R := ℂ)).2 Fintype.card_ne_zero h1
  refine ⟨a, eq_of_mul_inv_eq_one (hrnd _ fun k => ?_)⟩
  rw [rl, (bg5_j (f := fun u => P.skewPairing u k) (fun u v => rl u v k)).2, hf a k,
   show P.braidChar a k.1 * P.braidChar k.1 a = (P.skewPairing x k)⁻¹ from
    (congrFun (congrArg DFunLike.coe ha) k.1).trans (hχ k), inv_inv, mul_inv_cancel]
 have rs (x y : P.support) : P.skewPairing x y = P.skewPairing y x := by
  have fH : f x.1 = x⁻¹ * x⁻¹ := by
   rcases fs x with ⟨a, rfl⟩
   have h1 : (f a).1 * (f (a * (f a).1)).1 = 1 :=
    mul_left_cancel (by rw [← mul_assoc, hinv a, mul_one])
   rw [fm, Subgroup.coe_mul, ← mul_assoc] at h1
   exact Subtype.ext (mul_left_cancel (a := (f a).1 * (f a).1)
    (by rw [Subgroup.coe_mul, Subgroup.coe_inv, h1, ← mul_inv, mul_inv_cancel]))
  have e := hf x.1 y
  change P.skewPairing (f x.1) y = (bq x.1 y.1)⁻¹ at e
  rw [fH, rl, (bg5_j (f := fun u => P.skewPairing u y) (fun u v => rl u v y)).2, ← sp x y,
   mul_inv] at e
  exact inv_injective (mul_left_cancel e)
 rcases bg5_O P.skewPairing (fun x y z => by
  simp only [rl, rr]; simp [mul_comm, mul_assoc]) rs with ⟨u, hu⟩
 refine ⟨⟨u, fun x y => ?_⟩, f, hf, hinv, fun a => ?_⟩
 · exact Units.ext (by
    have e := congrArg Units.val (hu x y)
    simp only [PointedConnectedAlg.skewPairing, Units.val_mul, Units.val_inv_eq_inv_val] at e ⊢
    field_simp at e ⊢; linear_combination -e)
 · have s1 : P.braidChar (f a).1 (f a).1 = (P.braidChar a (f a).1 * P.braidChar (f a).1 a)⁻¹ := by
    simpa [PointedConnectedAlg.skewPairing] using hf a (f a)
   simp only [P.braid_mul_left, P.braid_mul_right, s1]
   exact Units.ext (by simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp)
private def bg5_a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
private lemma bg5_o (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = bg5_a := z2Cases g.toAdd
private lemma bg5_q (Z : (buildYDCat (Multiplicative (ZMod 2)) true).Obj)
 (a : Multiplicative (ZMod 2)) : Z.1.proj a = if a = 1 then LinearMap.id else 0 := by
 classical
 split_ifs with h; · exact h ▸ Z.2 rfl
 · rw [← comp_id (Z.1.proj a), ← Z.2 rfl, Z.1.proj_orth a 1 h]
private lemma bg5_s (Z : (buildYDCat (Multiplicative (ZMod 2)) true).Obj) (z : Z.1.toProj.V) :
 Z.1.toProj.ρ bg5_a (Z.1.toProj.ρ bg5_a z) = z := by
 simpa [show bg5_a * bg5_a = 1 from rfl, Z.1.toProj.map_one] using
  LinearMap.congr_fun (Z.1.toProj.map_mul bg5_a bg5_a) z
private noncomputable def bg5_c (X Y : (buildYDCat (Multiplicative (ZMod 2)) true).Obj) :
 (buildYDCat (Multiplicative (ZMod 2)) true).Hom
  ((buildYDCat (Multiplicative (ZMod 2)) true).tensor X Y)
  ((buildYDCat (Multiplicative (ZMod 2)) true).tensor Y X) :=
 let PX := X.1.toProj.ρ bg5_a; let PY := Y.1.toProj.ρ bg5_a
 let sw := (TensorProduct.comm ℂ X.1.toProj.V Y.1.toProj.V).toLinearMap
 ⟨(2 : ℂ)⁻¹ • (sw + TensorProduct.map LinearMap.id PX ∘ₗ sw +
   TensorProduct.map PY LinearMap.id ∘ₗ sw - TensorProduct.map PY PX ∘ₗ sw),
  fun g => TensorProduct.ext' fun x y => by
   have cm : ∀ (Z : (buildYDCat (Multiplicative (ZMod 2)) true).Obj) u,
     Z.1.toProj.ρ g (Z.1.toProj.ρ bg5_a u) = Z.1.toProj.ρ bg5_a (Z.1.toProj.ρ g u) := fun Z u => by
    have e1 := LinearMap.congr_fun (Z.1.toProj.map_mul g bg5_a) u
    have e2 := LinearMap.congr_fun (Z.1.toProj.map_mul bg5_a g) u
    simp only [comp_apply, one_smul] at e1 e2; rw [e1, mul_comm, ← e2]
   change (2 : ℂ)⁻¹ • (Y.1.toProj.ρ g y ⊗ₜ X.1.toProj.ρ g x +
    Y.1.toProj.ρ g y ⊗ₜ PX (X.1.toProj.ρ g x) + PY (Y.1.toProj.ρ g y) ⊗ₜ X.1.toProj.ρ g x -
    PY (Y.1.toProj.ρ g y) ⊗ₜ PX (X.1.toProj.ρ g x)) = TensorProduct.map (Y.1.toProj.ρ g)
    (X.1.toProj.ρ g) ((2 : ℂ)⁻¹ • (y ⊗ₜ x + y ⊗ₜ PX x + PY y ⊗ₜ x - PY y ⊗ₜ PX x))
   simp only [map_smul, map_add, map_sub, map_tmul, PX, PY, cm],
  fun a => by
   classical
   let B0 := buildYDCat (Multiplicative (ZMod 2)) true
   change _ ∘ₗ (B0.tensor X Y).1.proj a = (B0.tensor Y X).1.proj a ∘ₗ _
   rw [bg5_q (B0.tensor X Y) a, bg5_q (B0.tensor Y X) a]
   by_cases h : a = 1
   · simp only [if_pos h]; exact (comp_id _).trans (id_comp _).symm
   · simp only [if_neg h]; exact (comp_zero _).trans (zero_comp _).symm⟩
private lemma bg5_e (X Y : (buildYDCat (Multiplicative (ZMod 2)) true).Obj)
 (x : X.1.toProj.V) (y : Y.1.toProj.V) : (bg5_c X Y).1 (x ⊗ₜ[ℂ] y) =
 (2 : ℂ)⁻¹ • (y ⊗ₜ x + y ⊗ₜ X.1.toProj.ρ bg5_a x + Y.1.toProj.ρ bg5_a y ⊗ₜ x -
  Y.1.toProj.ρ bg5_a y ⊗ₜ X.1.toProj.ρ bg5_a x) := rfl
private lemma bg5_t {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
 (u : U) (c : ℂ) (a b d e : W) :
 u ⊗ₜ[ℂ] (c • (a + b + d - e)) = c • (u ⊗ₜ a + u ⊗ₜ b + u ⊗ₜ d - u ⊗ₜ e) := by
 simp only [tmul_smul, tmul_sub, tmul_add]
private lemma bg5_i {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
 (c : ℂ) (a b d e : U) (w : W) :
 (c • (a + b + d - e)) ⊗ₜ[ℂ] w = c • (a ⊗ₜ w + b ⊗ₜ w + d ⊗ₜ w - e ⊗ₜ w) := by
 rw [← smul_tmul', sub_tmul, add_tmul, add_tmul]
private lemma bg5_Q {U : Type} [AddCommGroup U] [Module ℂ U] (a b c d : U) :
 (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (a + b + c - d) + (2 : ℂ)⁻¹ • (c + d + a - b) +
  (2 : ℂ)⁻¹ • (b + a + d - c) - (2 : ℂ)⁻¹ • (d + c + b - a)) = a := by module
private lemma bg5_x {U : Type} [AddCommGroup U] [Module ℂ U] (a b c d e f g h : U) :
 (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (a + b + c - d) + (2 : ℂ)⁻¹ • (b + a + d - c) +
  (2 : ℂ)⁻¹ • (e + f + g - h) - (2 : ℂ)⁻¹ • (f + e + h - g)) =
 (2 : ℂ)⁻¹ • (a + b + g - h) := by module
private lemma bg5_P {U : Type} [AddCommGroup U] [Module ℂ U] (a b c d e f g h : U) :
 (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (a + b + c - d) + (2 : ℂ)⁻¹ • (e + f + g - h) +
  (2 : ℂ)⁻¹ • (c + d + a - b) - (2 : ℂ)⁻¹ • (g + h + e - f)) =
 (2 : ℂ)⁻¹ • (a + f + c - h) := by module
private lemma bg5_p {U : Type} [AddCommGroup U] [Module ℂ U] (c : ℂ) {a a' b b' d d' e e' : U}
 (h1 : a = a') (h2 : b = b') (h3 : d = d') (h4 : e = e') :
 c • (a + b + d - e) = c • (a' + b' + d' - e') := by rw [h1, h2, h3, h4]
private lemma bg5_l {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
 (L : U →ₗ[ℂ] W) (c : ℂ) (a b d e : U) :
 L (c • (a + b + d - e)) = c • (L a + L b + L d - L e) := by simp only [map_smul, map_sub, map_add]
private noncomputable def bg5_b : BraidedFusionCat :=
 let B0 := buildYDCat (Multiplicative (ZMod 2)) true
 have hi : ∀ X Y : B0.Obj, B0.comp (bg5_c X Y) (bg5_c Y X) = B0.id (B0.tensor X Y) :=
  fun X Y => Subtype.ext (TensorProduct.ext' fun x y => by
   let f : Y.1.toProj.V ⊗[ℂ] X.1.toProj.V →ₗ[ℂ] X.1.toProj.V ⊗[ℂ] Y.1.toProj.V := (bg5_c Y X).1
   change f ((bg5_c X Y).1 (x ⊗ₜ y)) = x ⊗ₜ y
   refine ((congrArg f (bg5_e X Y x y)).trans (bg5_l f _ _ _ _ _)).trans
    ((bg5_p _ (bg5_e Y X y x) (bg5_e Y X y _) (bg5_e Y X _ x) (bg5_e Y X _ _)).trans ?_)
   have px := bg5_s X x; have py := bg5_s Y y
   rw [px, py]; exact bg5_Q _ _ _ _)
 { B0 with
   braid := bg5_c, braidInv := fun X Y => bg5_c Y X, braid_inv := hi,
   inv_braid := fun X Y => hi Y X,
   braid_natural := fun {X₁ X₂ Y₁ Y₂} f g => Subtype.ext (TensorProduct.ext' fun x y => by
    have fx : X₂.1.toProj.ρ bg5_a (f.1 x) = f.1 (X₁.1.toProj.ρ bg5_a x) :=
     (LinearMap.congr_fun (f.2.1 bg5_a) x).symm
    have gy : Y₂.1.toProj.ρ bg5_a (g.1 y) = g.1 (Y₁.1.toProj.ρ bg5_a y) :=
     (LinearMap.congr_fun (g.2.1 bg5_a) y).symm
    change (bg5_c X₂ Y₂).1 (f.1 x ⊗ₜ g.1 y) =
     TensorProduct.map g.1 f.1 ((bg5_c X₁ Y₁).1 (x ⊗ₜ y))
    let tm := TensorProduct.map g.1 f.1
    exact (bg5_e X₂ Y₂ (f.1 x) (g.1 y)).trans (Eq.trans
     (by change (2 : ℂ)⁻¹ • _ = (2 : ℂ)⁻¹ • (g.1 y ⊗ₜ f.1 x + g.1 y ⊗ₜ f.1 _ + g.1 _ ⊗ₜ f.1 x - g.1
      _ ⊗ₜ f.1 _); rw [fx, gy])
     ((congrArg tm (bg5_e X₁ Y₁ x y)).trans (bg5_l tm _ _ _ _ _)).symm)),
   hexagon_forward := fun (X Y Z : B0.Obj) => Subtype.ext (ext_threefold
    fun (x : X.1.toProj.V) (y : Y.1.toProj.V) (z : Z.1.toProj.V) => by
     let _ := Z.1.toProj.addCommGroup; let _ := Z.1.toProj.module
     let f : X.1.toProj.V ⊗[ℂ] Z.1.toProj.V →ₗ[ℂ] Z.1.toProj.V ⊗[ℂ] X.1.toProj.V := (bg5_c X Z).1
     let gR := TensorProduct.map (LinearMap.id : Y.1.toProj.V →ₗ[ℂ] _) f ∘ₗ
      (TensorProduct.assoc ℂ Y.1.toProj.V X.1.toProj.V Z.1.toProj.V).toLinearMap ∘ₗ
      (TensorProduct.mk ℂ _ _).flip z
     have hl : (TensorProduct.assoc ℂ Y.1.toProj.V Z.1.toProj.V X.1.toProj.V)
       ((bg5_c X (B0.tensor Y Z)).1 (x ⊗ₜ (y ⊗ₜ z))) =
      (2 : ℂ)⁻¹ • (y ⊗ₜ (z ⊗ₜ x) + y ⊗ₜ (z ⊗ₜ X.1.toProj.ρ bg5_a x) +
       Y.1.toProj.ρ bg5_a y ⊗ₜ (Z.1.toProj.ρ bg5_a z ⊗ₜ x) -
       Y.1.toProj.ρ bg5_a y ⊗ₜ (Z.1.toProj.ρ bg5_a z ⊗ₜ X.1.toProj.ρ bg5_a x)) := by
      change (TensorProduct.assoc ℂ _ _ _) ((2 : ℂ)⁻¹ • ((y ⊗ₜ z) ⊗ₜ x + (y ⊗ₜ z) ⊗ₜ _ +
       (_ ⊗ₜ _) ⊗ₜ x - (_ ⊗ₜ _) ⊗ₜ _)) = _; simp only [map_smul, map_add, map_sub, assoc_tmul]
     have hr := (congrArg gR (bg5_e X Y x y)).trans (bg5_l gR _ _ _ _ _)
     change (TensorProduct.assoc ℂ _ _ _) ((bg5_c X (B0.tensor Y Z)).1 (x ⊗ₜ (y ⊗ₜ z))) = gR ((bg5_c
      X Y).1 (x ⊗ₜ y))
     refine Eq.trans hl (Eq.trans ?_ hr.symm)
     change _ = (2 : ℂ)⁻¹ • (y ⊗ₜ f (x ⊗ₜ z) + y ⊗ₜ f (X.1.toProj.ρ bg5_a x ⊗ₜ z) +
      Y.1.toProj.ρ bg5_a y ⊗ₜ f (x ⊗ₜ z) - Y.1.toProj.ρ bg5_a y ⊗ₜ f (X.1.toProj.ρ bg5_a x ⊗ₜ z))
     have s1 := (congrArg (y ⊗ₜ[ℂ] ·) (bg5_e X Z x z)).trans (bg5_t _ _ _ _ _ _)
     have s2 := (congrArg (y ⊗ₜ[ℂ] ·) (bg5_e X Z (X.1.toProj.ρ bg5_a x) z)).trans (bg5_t _ _ _ _ _
      _)
     have s3 := (congrArg (Y.1.toProj.ρ bg5_a y ⊗ₜ[ℂ] ·) (bg5_e X Z x z)).trans (bg5_t _ _ _ _ _ _)
     have s4 := (congrArg (Y.1.toProj.ρ bg5_a y ⊗ₜ[ℂ] ·) (bg5_e X Z (X.1.toProj.ρ bg5_a x) z)).trans
      (bg5_t _ _ _ _ _ _)
     rw [bg5_s X x] at s2 s4
     exact ((bg5_p _ s1 s2 s3 s4).trans (bg5_x _ _ _ _ _ _ _ _)).symm),
   hexagon_reverse := fun (X Y Z : B0.Obj) => Subtype.ext (TensorProduct.ext (ext
    fun (x : X.1.toProj.V) => TensorProduct.ext' fun (y : Y.1.toProj.V) (z : Z.1.toProj.V) => by
     let _ := X.1.toProj.addCommGroup; let _ := X.1.toProj.module; let _ :=
      Y.1.toProj.addCommGroup; let _ := Y.1.toProj.module; let _ := Z.1.toProj.addCommGroup; let _
      := Z.1.toProj.module
     let f : X.1.toProj.V ⊗[ℂ] Z.1.toProj.V →ₗ[ℂ] Z.1.toProj.V ⊗[ℂ] X.1.toProj.V := (bg5_c X Z).1
     let gR : Z.1.toProj.V ⊗[ℂ] Y.1.toProj.V →ₗ[ℂ] (Z.1.toProj.V ⊗[ℂ] X.1.toProj.V) ⊗[ℂ]
      Y.1.toProj.V :=
      TensorProduct.map f (LinearMap.id : Y.1.toProj.V →ₗ[ℂ] _) ∘ₗ
      (TensorProduct.assoc ℂ X.1.toProj.V Z.1.toProj.V Y.1.toProj.V).symm.toLinearMap ∘ₗ
      TensorProduct.mk ℂ _ _ x
     have hl : (TensorProduct.assoc ℂ Z.1.toProj.V X.1.toProj.V Y.1.toProj.V).symm
       ((bg5_c (B0.tensor X Y) Z).1 ((x ⊗ₜ y) ⊗ₜ z)) =
      (2 : ℂ)⁻¹ • ((z ⊗ₜ x) ⊗ₜ y + (z ⊗ₜ X.1.toProj.ρ bg5_a x) ⊗ₜ Y.1.toProj.ρ bg5_a y +
       (Z.1.toProj.ρ bg5_a z ⊗ₜ x) ⊗ₜ y -
       (Z.1.toProj.ρ bg5_a z ⊗ₜ X.1.toProj.ρ bg5_a x) ⊗ₜ Y.1.toProj.ρ bg5_a y) := by
      change (TensorProduct.assoc ℂ _ _ _).symm ((2 : ℂ)⁻¹ • (z ⊗ₜ (x ⊗ₜ y) + z ⊗ₜ (_ ⊗ₜ _) +
       _ ⊗ₜ (x ⊗ₜ y) - _ ⊗ₜ (_ ⊗ₜ _))) = _; simp only [map_smul, map_add, map_sub, assoc_symm_tmul]
     let t0 : Z.1.toProj.V ⊗[ℂ] Y.1.toProj.V := (bg5_c Y Z).1 (y ⊗ₜ z)
     have s0 : t0 = (2 : ℂ)⁻¹ • (z ⊗ₜ y + z ⊗ₜ Y.1.toProj.ρ bg5_a y + Z.1.toProj.ρ bg5_a z ⊗ₜ y -
      Z.1.toProj.ρ bg5_a z ⊗ₜ Y.1.toProj.ρ bg5_a y) := rfl
     have hr := (congrArg gR s0).trans (bg5_l gR _ _ _ _ _)
     change (TensorProduct.assoc ℂ _ _ _).symm ((bg5_c (B0.tensor X Y) Z).1 ((x ⊗ₜ y) ⊗ₜ z)) = gR t0
     refine Eq.trans hl (Eq.trans ?_ hr.symm)
     change _ = (2 : ℂ)⁻¹ • (f (x ⊗ₜ z) ⊗ₜ y + f (x ⊗ₜ z) ⊗ₜ Y.1.toProj.ρ bg5_a y +
      f (x ⊗ₜ Z.1.toProj.ρ bg5_a z) ⊗ₜ y - f (x ⊗ₜ Z.1.toProj.ρ bg5_a z) ⊗ₜ Y.1.toProj.ρ bg5_a y)
     have s1 := (congrArg (· ⊗ₜ[ℂ] y) (bg5_e X Z x z)).trans (bg5_i _ _ _ _ _ _)
     have s2 := (congrArg (· ⊗ₜ[ℂ] Y.1.toProj.ρ bg5_a y) (bg5_e X Z x z)).trans (bg5_i _ _ _ _ _ _)
     have s3 := (congrArg (· ⊗ₜ[ℂ] y) (bg5_e X Z x (Z.1.toProj.ρ bg5_a z))).trans (bg5_i _ _ _ _ _
      _)
     have s4 := (congrArg (· ⊗ₜ[ℂ] Y.1.toProj.ρ bg5_a y) (bg5_e X Z x (Z.1.toProj.ρ bg5_a z))).trans
      (bg5_i _ _ _ _ _ _)
     rw [bg5_s Z z] at s3 s4
     exact ((bg5_p _ s1 s2 s3 s4).trans (bg5_P _ _ _ _ _ _ _ _)).symm)) }
private lemma bg5_K (B : BraidedFusionCat) (br : ∀ X Y, B.Hom (B.tensor X Y) (B.tensor Y X))
 (brI : ∀ X Y, B.Hom (B.tensor Y X) (B.tensor X Y))
 (h1 : ∀ X Y, B.comp (br X Y) (brI X Y) = B.id _) (h2 : ∀ X Y, B.comp (brI X Y) (br X Y) = B.id _)
 (h3 : ∀ {X₁ X₂ Y₁ Y₂} (f : B.Hom X₁ X₂) (g : B.Hom Y₁ Y₂),
  B.comp (B.tensorHom f g) (br X₂ Y₂) = B.comp (br X₁ Y₁) (B.tensorHom g f))
 (h4 : ∀ X Y Z, B.comp (B.assoc X Y Z) (B.comp (br X (B.tensor Y Z)) (B.assoc Y Z X)) =
  B.comp (B.tensorHom (br X Y) (B.id Z)) (B.comp (B.assoc Y X Z) (B.tensorHom (B.id Y) (br X Z))))
 (h5 : ∀ X Y Z, B.comp (B.assocInv X Y Z) (B.comp (br (B.tensor X Y) Z) (B.assocInv Z X Y)) =
  B.comp (B.tensorHom (B.id X) (br Y Z)) (B.comp (B.assocInv X Z Y) (B.tensorHom (br X Z) (B.id
   Y))))
 (E : AlgObj B) (hM : MoritaEquiv E (unitAlg B)) :
 let Bs : BraidedFusionCat :=
  { B with braid := br, braidInv := brI, braid_inv := h1, inv_braid := h2,
           braid_natural := h3, hexagon_forward := h4, hexagon_reverse := h5 }
 MoritaEquiv (⟨E.1, E.2, E.3, E.4, E.5, E.6⟩ : AlgObj Bs) (unitAlg Bs) := by
 intro Bs; rcases hM with ⟨F⟩
 let Es : AlgObj Bs := ⟨E.1, E.2, E.3, E.4, E.5, E.6⟩
 let to0 : RightMod Es → RightMod E := fun M => ⟨M.1, M.2, M.3, M.4⟩
 let fr0 : RightMod E → RightMod Es := fun M => ⟨M.1, M.2, M.3, M.4⟩
 let toU : RightMod (unitAlg B) → RightMod (unitAlg Bs) := fun P => ⟨P.1, P.2, P.3, P.4⟩
 let frU : RightMod (unitAlg Bs) → RightMod (unitAlg B) := fun P => ⟨P.1, P.2, P.3, P.4⟩
 let h0 : ∀ {M N : RightMod Es}, RightModHom M N → RightModHom (to0 M) (to0 N) :=
   fun f => ⟨f.1, f.2⟩
 let hU : ∀ {P Q : RightMod (unitAlg Bs)}, RightModHom P Q → RightModHom (frU P) (frU Q) :=
   fun f => ⟨f.1, f.2⟩
 let d0 : ∀ {V : Bs.Obj} {M : RightMod Es},
     @LeftTensorData Bs Es V M → @LeftTensorData B E V (to0 M) :=
   fun {V} {M} d =>
     @LeftTensorData.mk B E V (to0 M) (to0 d.1) ⟨d.2.1, d.2.2, d.2.3, d.2.4⟩ d.3
 let dU : ∀ {V : Bs.Obj} {P : RightMod (unitAlg Bs)},
     @LeftTensorData Bs (unitAlg Bs) V P → @LeftTensorData B (unitAlg B) V (frU P) :=
   fun {V} {P} d =>
     @LeftTensorData.mk B (unitAlg B) V (frU P) (frU d.1) ⟨d.2.1, d.2.2, d.2.3, d.2.4⟩ d.3
 exact ⟨{
   toFun := fun M => toU (F.toFun (to0 M))
   invFun := fun P => fr0 (F.invFun (frU P))
   mapHom := fun f => ⟨(F.mapHom (h0 f)).1, (F.mapHom (h0 f)).2⟩
   invMapHom := fun f => ⟨(F.invMapHom (hU f)).1, (F.invMapHom (hU f)).2⟩
   mapHom_id := fun M => rmext (F.mapHom_id (to0 M))
   mapHom_comp := fun f g => rmext (F.mapHom_comp (h0 f) (h0 g))
   mapHom_add := fun f g => rmext (F.mapHom_add (h0 f) (h0 g))
   mapHom_smul := fun c f => rmext (F.mapHom_smul c (h0 f))
   invMapHom_id := fun P => rmext (F.invMapHom_id (frU P))
   invMapHom_comp := fun f g => rmext (F.invMapHom_comp (hU f) (hU g))
   invMapHom_add := fun f g => rmext (F.invMapHom_add (hU f) (hU g))
   invMapHom_smul := fun c f => rmext (F.invMapHom_smul c (hU f))
   unitIso := fun M =>
     let u := F.unitIso (to0 M); ⟨⟨u.1.1, u.1.2⟩, ⟨u.2.1, u.2.2⟩, u.3, u.4⟩
   unitIso_natural := fun f => rmext (F.unitIso_natural (h0 f))
   counitIso := fun P =>
     let u := F.counitIso (frU P); ⟨⟨u.1.1, u.1.2⟩, ⟨u.2.1, u.2.2⟩, u.3, u.4⟩
   counitIso_natural := fun f => rmext (F.counitIso_natural (hU f))
   actIso := fun dA dC =>
     let u := F.actIso (d0 dA) (dU dC); ⟨⟨u.1.1, u.1.2⟩, ⟨u.2.1, u.2.2⟩, u.3, u.4⟩
   actIso_natural := fun dA₁ dA₂ dC₁ dC₂ f g fgA fgC hA hC =>
     rmext (F.actIso_natural (d0 dA₁) (d0 dA₂) (dU dC₁) (dU dC₂) f (h0 g) (h0 fgA) (hU fgC) hA hC)
   actIso_assoc := fun d1 d2 d3 d4 d5 d6 d7 aA aC sC p1 p2 p3 =>
     rmext (F.actIso_assoc (d0 d1) (d0 d2) (d0 d3) (dU d4) (dU d5) (dU d6) (dU d7)
       (h0 aA) (hU aC) (hU sC) p1 p2 p3)
   actIso_unit := fun dA dC uA uC pA pC =>
     rmext (F.actIso_unit (d0 dA) (dU dC) (h0 uA) (hU uC) pA pC) }⟩
private def bg5_h (a b v : ℂ × ℂ) : ℂ × ℂ :=
 (a.1 * b.1 * v.1 + a.2 * b.1 * v.2 + a.1 * b.2 * (I * v.2) - a.2 * b.2 * (I * v.1),
  a.1 * b.1 * v.2 + a.2 * b.1 * v.1 - a.1 * b.2 * (I * v.1) + a.2 * b.2 * (I * v.2))
private lemma bg5_L (p₁ q₁ p₂ q₂ u : ℂ × ℂ) :
 let ml (a b : ℂ × ℂ) : ℂ × ℂ := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
 let pq (a b : ℂ × ℂ) : ℂ × ℂ := bg5_h (ml p₁ a) (ml b q₂) u
 (2 : ℂ)⁻¹ • (pq p₂ q₁ + pq p₂ (q₁.1, -q₁.2) + pq (p₂.1, -p₂.2) q₁ -
  pq (p₂.1, -p₂.2) (q₁.1, -q₁.2)) = bg5_h p₁ q₁ (bg5_h p₂ q₂ u) := by
 intro ml pq; refine Prod.ext ?_ ?_
 · simp only [pq, bg5_h, ml, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]
   linear_combination q₁.2 * q₂.2 *
    ((p₁.1 * p₂.1 - p₁.2 * p₂.2) * u.1 + (p₁.2 * p₂.1 - p₁.1 * p₂.2) * u.2) * I_sq
 · simp only [pq, bg5_h, ml, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]
   linear_combination q₁.2 * q₂.2 *
    ((p₁.1 * p₂.1 - p₁.2 * p₂.2) * u.2 + (p₁.2 * p₂.1 - p₁.1 * p₂.2) * u.1) * I_sq
private noncomputable def bg5_U (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
 (P : W →ₗ[ℂ] W) (hP : P ∘ₗ P = LinearMap.id) : ProjRep (Multiplicative (ZMod 2)) (fun _ _ => 1) :=
 ⟨W, inferInstance, inferInstance, inferInstance, fun g => if g = 1 then LinearMap.id else P,
  if_pos rfl, fun g h => by
   dsimp only; have h1 : bg5_a ≠ 1 := fun e => by cases e
   have h2 : bg5_a * bg5_a = 1 := rfl
   rcases bg5_o g with rfl | rfl
   · rcases bg5_o h with rfl | rfl <;> simp [h1]
   · rcases bg5_o h with rfl | rfl <;> simp [h1, h2, hP]⟩
private noncomputable def bg5_V (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
 (P : W →ₗ[ℂ] W) (hP : P ∘ₗ P = LinearMap.id) : bg5_b.Obj :=
 ⟨prToGr (bg5_U W P hP), fun _ => by dsimp only [prToGr]; exact if_pos rfl⟩
private noncomputable def bg5_W {X Y : bg5_b.Obj} (f : X.1.toProj.V →ₗ[ℂ] Y.1.toProj.V)
 (hf : ∀ x, f (X.1.toProj.ρ bg5_a x) = Y.1.toProj.ρ bg5_a (f x)) : bg5_b.Hom X Y :=
 ⟨f, fun g => (bg5_o g).elim (fun e => by subst e; simp [X.1.toProj.map_one, Y.1.toProj.map_one])
  fun e => e ▸ ext hf, fun a => by rw [bg5_q X a, bg5_q Y a]; split_ifs <;> simp⟩
private def bg5_X : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
 ⟨⟨fun p => (p.1, -p.2), fun p q => Prod.ext rfl (neg_add p.2 q.2)⟩,
  fun c p => Prod.ext rfl (mul_neg c p.2).symm⟩
private lemma bg5_Y : bg5_X ∘ₗ bg5_X = LinearMap.id := ext fun p => Prod.ext rfl (neg_neg p.2)
private noncomputable def bg5_Z : bg5_b.Obj := bg5_V (ℂ × ℂ) bg5_X bg5_Y
private noncomputable def bg5_0 : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ := lift (mk₂ ℂ
 (fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1))
 (fun _ _ _ => by ext <;> dsimp <;> ring) (fun _ _ _ => by ext <;> dsimp <;> ring)
 (fun _ _ _ => by ext <;> dsimp <;> ring) (fun _ _ _ => by ext <;> dsimp <;> ring))
private noncomputable def bg5_1 : AlgObj bg5_b :=
 ⟨bg5_Z, bg5_W (X := bg5_b.tensor bg5_Z bg5_Z) (Y := bg5_Z) bg5_0 (fun t : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) =>
  by
   change bg5_0 (TensorProduct.map bg5_X bg5_X t) = bg5_X (bg5_0 t)
   refine TensorProduct.induction_on t (by simp) (fun p q => Prod.ext
    (show p.1 * q.1 + -p.2 * -q.2 = p.1 * q.1 + p.2 * q.2 by ring)
    (show p.1 * -q.2 + -p.2 * q.1 = -(p.1 * q.2 + p.2 * q.1) by ring))
    fun _ _ a b => by simp only [map_add, a, b]),
  bg5_W (X := bg5_b.unit) (Y := bg5_Z) ⟨⟨fun c : ℂ => ((c, 0) : ℂ × ℂ),
   fun _ _ => Prod.ext rfl (add_zero 0).symm⟩, fun _ _ => Prod.ext rfl (mul_zero _).symm⟩
   (fun _ => Prod.ext rfl neg_zero.symm),
  Subtype.ext (TensorProduct.ext (TensorProduct.ext' fun (p q : ℂ × ℂ) => ext fun (r : ℂ × ℂ) =>
   Prod.ext (show (p.1 * q.1 + p.2 * q.2) * r.1 + (p.1 * q.2 + p.2 * q.1) * r.2 =
     p.1 * (q.1 * r.1 + q.2 * r.2) + p.2 * (q.1 * r.2 + q.2 * r.1) by ring)
    (show (p.1 * q.1 + p.2 * q.2) * r.2 + (p.1 * q.2 + p.2 * q.1) * r.1 =
     p.1 * (q.1 * r.2 + q.2 * r.1) + p.2 * (q.1 * r.1 + q.2 * r.2) by ring))),
  Subtype.ext (TensorProduct.ext' fun (c : ℂ) (p : ℂ × ℂ) => Prod.ext
   (show c * p.1 + 0 * p.2 = c * p.1 by ring) (show c * p.2 + 0 * p.1 = c * p.2 by ring)),
  Subtype.ext (TensorProduct.ext' fun (p : ℂ × ℂ) (c : ℂ) => Prod.ext
   (show p.1 * c + p.2 * 0 = c * p.1 by ring) (show p.1 * 0 + p.2 * c = c * p.2 by ring))⟩
private lemma bg5_3 (φ : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
 (phE : ∀ a b v : ℂ × ℂ, φ (a ⊗ₜ[ℂ] b) v = bg5_h a b v) (p₁ q₁ p₂ q₂ u : ℂ × ℂ) :
 φ ((tensorAlg bg5_1 bg5_1).mul.1 ((p₁ ⊗ₜ[ℂ] q₁) ⊗ₜ[ℂ] (p₂ ⊗ₜ[ℂ] q₂))) u =
  φ (p₁ ⊗ₜ[ℂ] q₁) (φ (p₂ ⊗ₜ[ℂ] q₂) u) := by
 let W := ℂ × ℂ
 let bL : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W := TensorProduct.map bg5_0 bg5_0 ∘ₗ
  (TensorProduct.assoc ℂ W W (W ⊗[ℂ] W)).symm.toLinearMap ∘ₗ
  TensorProduct.mk ℂ W (W ⊗[ℂ] (W ⊗[ℂ] W)) p₁ ∘ₗ
  (TensorProduct.assoc ℂ W W W).toLinearMap ∘ₗ (TensorProduct.mk ℂ (W ⊗[ℂ] W) W).flip q₂
 have hP (a : W) : bg5_Z.1.toProj.ρ bg5_a a = (a.1, -a.2) := congrArg (fun L : W →ₗ[ℂ] W => L a)
  (@if_neg (bg5_a = 1) _ (fun e => by cases e) _ LinearMap.id bg5_X)
 have sb : (bg5_c bg5_Z bg5_Z).1 (q₁ ⊗ₜ[ℂ] p₂) = (2 : ℂ)⁻¹ •
  (p₂ ⊗ₜ[ℂ] q₁ + p₂ ⊗ₜ[ℂ] (q₁.1, -q₁.2) + (p₂.1, -p₂.2) ⊗ₜ[ℂ] q₁ -
   (p₂.1, -p₂.2) ⊗ₜ[ℂ] (q₁.1, -q₁.2)) := by have q := bg5_e bg5_Z bg5_Z q₁ p₂; rwa [hP p₂, hP
    q₁] at q
 let fb : W ⊗[ℂ] W →ₗ[ℂ] W := (LinearMap.applyₗ u) ∘ₗ φ ∘ₗ bL
 have cmE (a b : W) : bg5_0 (a ⊗ₜ[ℂ] b) = (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1) := rfl
 have fE (a b : W) : fb (a ⊗ₜ[ℂ] b) = bg5_h (p₁.1 * a.1 + p₁.2 * a.2, p₁.1 * a.2 + p₁.2 * a.1)
  (b.1 * q₂.1 + b.2 * q₂.2, b.1 * q₂.2 + b.2 * q₂.1) u := by
  have h1 : bL (a ⊗ₜ[ℂ] b) = bg5_0 (p₁ ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] bg5_0 (b ⊗ₜ[ℂ] q₂) := rfl
  change φ (bL (a ⊗ₜ[ℂ] b)) u = _; rw [h1, cmE, cmE]; exact phE _ _ u
 have lhs := ((congrArg fb sb).trans (bg5_l fb _ _ _ _ _)).trans (bg5_p _ (fE p₂ q₁)
  (fE p₂ (q₁.1, -q₁.2)) (fE (p₂.1, -p₂.2) q₁) (fE (p₂.1, -p₂.2) (q₁.1, -q₁.2)))
 exact lhs.trans ((bg5_L p₁ q₁ p₂ q₂ u).trans
  ((congrArg (φ (p₁ ⊗ₜ[ℂ] q₁)) (phE p₂ q₂ u)).trans (phE p₁ q₁ _)).symm)
private noncomputable def bg5_4 : AlgObj bg5_b :=
 let E0 := g1Alg (ntcOne _) true (bg5_U (ℂ × ℂ) bg5_X bg5_Y)
 ⟨E0.1, E0.2, E0.3, E0.4, E0.5, E0.6⟩
private lemma bg5_5 (φ : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
 (hφ : Function.Bijective φ)
 (hφP : ∀ t, φ (TensorProduct.map bg5_X bg5_X t) = bg5_4.carrier.1.toProj.ρ bg5_a (φ t))
 (phE : ∀ a b v : ℂ × ℂ, φ (a ⊗ₜ[ℂ] b) v = bg5_h a b v)
 (hu1 : ∀ (c : ℂ) (u : ℂ × ℂ), φ ((1, 0) ⊗ₜ[ℂ] (c, 0)) u = (c * u.1, c * u.2)) :
 Nonempty (AlgIso (tensorAlg bg5_1 bg5_1) bg5_4) := by
 let φe := LinearEquiv.ofBijective φ hφ
 let PE := bg5_4.carrier.1.toProj.ρ bg5_a
 exact ⟨⟨⟨bg5_W (X := bg5_b.tensor bg5_Z bg5_Z) (Y := bg5_4.carrier) φ hφP,
  bg5_W (X := bg5_4.carrier) (Y := bg5_b.tensor bg5_Z bg5_Z) φe.symm.toLinearMap fun f =>
   φe.injective (show φe (φe.symm (PE f)) = φ (TensorProduct.map bg5_X bg5_X (φe.symm f)) by
    rw [hφP]; exact (φe.apply_symm_apply _).trans (congrArg PE (φe.apply_symm_apply _).symm)),
  Subtype.ext (ext φe.symm_apply_apply), Subtype.ext (ext φe.apply_symm_apply)⟩,
  Subtype.ext (TensorProduct.ext (TensorProduct.ext' fun (p₁ q₁ : ℂ × ℂ) => TensorProduct.ext'
   fun (p₂ q₂ : ℂ × ℂ) => ext (bg5_3 φ phE p₁ q₁ p₂ q₂))),
  Subtype.ext (ext fun (c : ℂ) => ext (hu1 c))⟩⟩
private lemma bg5_2 : MoritaEquiv (tensorAlg bg5_1 bg5_1) (unitAlg bg5_b) := by
 classical
 let e0 : ℂ × ℂ := (1, 0); let e1 : ℂ × ℂ := (0, 1)
 let mX : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := ⟨⟨fun u => (u.2, u.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
 let mZ : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (-I) • bg5_X; let mY : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := (-1 : ℂ) • (mZ ∘ₗ mX)
 let φ : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := lift (mk₂ ℂ
  (fun p q => (p.1 * q.1) • LinearMap.id + (p.2 * q.1) • mX + (p.1 * q.2) • mY + (p.2 * q.2) • mZ)
  (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, add_mul, add_smul]; abel)
  (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, mul_smul,
   smul_add])
  (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_smul]; abel)
  (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm, mul_smul,
   smul_add]))
 have hsj : Function.Surjective φ := fun f => ⟨(2 : ℂ)⁻¹ • (((f e0).1 + (f e1).2) • (e0 ⊗ₜ e0) +
   ((f e0).2 + (f e1).1) • (e1 ⊗ₜ e0) + (I * ((f e0).2 - (f e1).1)) • (e0 ⊗ₜ e1) +
   (I * ((f e0).1 - (f e1).2)) • (e1 ⊗ₜ e1)), ext fun u => by
  have hu : f u = u.1 • f e0 + u.2 • f e1 := by
   conv_lhs => rw [show u = u.1 • e0 + u.2 • e1 by ext <;> simp [e0, e1]]
   rw [map_add, map_smul, map_smul]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hu, φ, lift.tmul,
   mk₂_apply, mX, mY, mZ,
   bg5_X, comp_apply, id_apply, coe_mk, AddHom.coe_mk, e0, e1]
  exact Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination (2 :
   ℂ)⁻¹ *
    (-u.1 * (f (1, 0)).1 + u.1 * (f (0, 1)).2 + u.2 * (f (1, 0)).2 - u.2 * (f (0, 1)).1) * I_sq)
   (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination (2 : ℂ)⁻¹ *
    (-u.1 * (f (1, 0)).2 + u.1 * (f (0, 1)).1 + u.2 * (f (1, 0)).1 - u.2 * (f (0, 1)).2) * I_sq)⟩
 rcases bg5_5 φ ⟨(injective_iff_surjective_of_finrank_eq_finrank
   (by rw [finrank_tensorProduct, finrank_linearMap])).2 hsj, hsj⟩
  (let PE : (ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := bg5_4.carrier.1.toProj.ρ bg5_a
   fun t => TensorProduct.induction_on t
    ((congrArg φ (TensorProduct.map bg5_X bg5_X).map_zero).trans (φ.map_zero.trans
     PE.map_zero.symm))
    (fun p q => ext fun u =>
     show φ (bg5_X p ⊗ₜ[ℂ] bg5_X q) u = bg5_X (φ (p ⊗ₜ[ℂ] q) ((1 : ℂ)⁻¹ • bg5_X u)) from Prod.ext
      (by simp only [φ, lift.tmul, mk₂_apply, bg5_X, mX, mY, mZ, map_smul, map_add,
       LinearMap.add_apply, LinearMap.smul_apply, comp_apply, id_apply, coe_mk, AddHom.coe_mk,
       Prod.fst_add, Prod.smul_fst, smul_eq_mul, one_smul, inv_one]; ring)
      (by simp only [φ, lift.tmul, mk₂_apply, bg5_X, mX, mY, mZ, map_smul, map_add,
       LinearMap.add_apply, LinearMap.smul_apply, comp_apply, id_apply, coe_mk, AddHom.coe_mk,
       Prod.snd_add, Prod.smul_snd, smul_eq_mul, one_smul, inv_one]; ring))
    fun x y a b => ((congrArg φ ((TensorProduct.map bg5_X bg5_X).map_add x y)).trans
     (φ.map_add _ _)).trans ((congrArg₂ (· + ·) a b).trans
      ((PE.map_add (φ x) (φ y)).symm.trans (congrArg PE (φ.map_add x y).symm))))
  (fun a b v => Prod.ext (by simp [φ, mX, mY, mZ, bg5_X, bg5_h]; ring)
   (by simp [φ, mX, mY, mZ, bg5_X, bg5_h]; ring))
  (fun c u => by ext <;> simp [φ, mX, mY, mZ, bg5_X]) with ⟨ei⟩
 let B0 := buildYDCat (Multiplicative (ZMod 2)) true
 exact meqTrans (meqIso ei) (bg5_K B0 bg5_b.braid bg5_b.braidInv bg5_b.braid_inv bg5_b.inv_braid
  bg5_b.braid_natural bg5_b.hexagon_forward bg5_b.hexagon_reverse
  (g1Alg (ntcOne _) true (bg5_U (ℂ × ℂ) bg5_X bg5_Y))
  ((g1TrivIff (ntcOne _) true (bg5_U (ℂ × ℂ) bg5_X bg5_Y) (show 0 < finrank ℂ (ℂ × ℂ) by simp)
   (unitAlg B0) (isUA_uA B0)).2 ⟨1, fun _ => one_ne_zero, fun _ _ => by simp⟩))
private lemma bg5_S : ∃ (S : BraidedFusionCat) (C : AlgObj S), S.IsSymmetric ∧ S.rank = 2 ∧
 (∃ π, Nonempty (S.Iso (S.tensor π π) S.unit) ∧ S.braid π π = -S.id (S.tensor π π)) ∧
 C.IsSeparable ∧ C.IsAzumaya ∧ C.HasMoritaOrderTwo ∧ C.IsConnected ∧
 C.IsAntiautomorphic ∧ C.IsRevAntiautomorphic := by
 classical
 let B0 := buildYDCat (Multiplicative (ZMod 2)) true
 let e0 : ℂ × ℂ := (1, 0); let e1 : ℂ × ℂ := (0, 1)
 have hrk : bg5_b.rank = 2 := (ydTrueRk (Multiplicative (ZMod 2))).trans (by
  let eqv : ConjClasses (Multiplicative (ZMod 2)) ≃ Multiplicative (ZMod 2) :=
   ⟨Quotient.out, ConjClasses.mk, Quotient.out_eq, fun g => by
    rcases isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (Quotient.out_eq (ConjClasses.mk g)))
     with ⟨u, hu⟩; rwa [mul_comm u, mul_inv_cancel_right] at hu⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv, Nat.card_congr Multiplicative.toAdd,
   Nat.card_zmod])
 let π : bg5_b.Obj := bg5_V ℂ (-LinearMap.id) (ext neg_neg)
 have hπ : Nonempty (bg5_b.Iso (bg5_b.tensor π π) bg5_b.unit) ∧
   bg5_b.braid π π = -bg5_b.id (bg5_b.tensor π π) :=
  ⟨⟨⟨bg5_W (X := bg5_b.tensor π π) (Y := bg5_b.unit) (TensorProduct.lid ℂ ℂ).toLinearMap
     (fun t : ℂ ⊗[ℂ] ℂ => by
      let p2 : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ ⊗[ℂ] ℂ := (bg5_b.tensor π π).1.toProj.ρ bg5_a
      change TensorProduct.lid ℂ ℂ (p2 t) = TensorProduct.lid ℂ ℂ t
      refine TensorProduct.induction_on t rfl (fun a b => show (-a) * (-b) = a * b by ring)
       fun _ _ h1 h2 => by simp only [map_add, h1, h2]),
    bg5_W (X := bg5_b.unit) (Y := bg5_b.tensor π π) (TensorProduct.lid ℂ ℂ).symm.toLinearMap
     (fun a : ℂ => show (1 : ℂ) ⊗ₜ a = (-1 : ℂ) ⊗ₜ (-a) by rw [tmul_neg, neg_tmul, neg_neg]),
    Subtype.ext (ext (TensorProduct.lid ℂ ℂ).symm_apply_apply),
    Subtype.ext (ext (TensorProduct.lid ℂ ℂ).apply_symm_apply)⟩⟩,
   Subtype.ext (TensorProduct.ext' fun (a b : ℂ) => by
    have ht : ∀ u v : ℂ, u ⊗ₜ[ℂ] v = (u * v) • ((1 : ℂ) ⊗ₜ[ℂ] 1) := fun u v => by
     rw [mul_smul, ← tmul_smul, smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    have sw : b ⊗ₜ[ℂ] a = a ⊗ₜ[ℂ] b := by rw [ht b a, ht a b, mul_comm]
    change (2 : ℂ)⁻¹ • (b ⊗ₜ[ℂ] a + b ⊗ₜ[ℂ] (-a) + (-b) ⊗ₜ[ℂ] a - (-b) ⊗ₜ[ℂ] (-a)) = -(a ⊗ₜ[ℂ] b)
    simp only [tmul_neg, neg_tmul, neg_neg, sw]; module)⟩
 let mX : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := ⟨⟨fun u => (u.2, u.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
 have dec : ∀ r : ℂ × ℂ, r = r.1 • e0 + r.2 • e1 := fun r => by ext <;> simp [e0, e1]
 have hsep : bg5_1.IsSeparable := by
  let cs : ℂ × ℂ →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
   (2 : ℂ)⁻¹ • ((TensorProduct.mk ℂ (ℂ × ℂ) (ℂ × ℂ)).flip e0 + (TensorProduct.mk ℂ (ℂ × ℂ) (ℂ ×
    ℂ)).flip e1 ∘ₗ mX)
  refine ⟨bg5_W (X := bg5_Z) (Y := bg5_b.tensor bg5_Z bg5_Z) cs (fun p : ℂ × ℂ => by
    change cs (bg5_X p) = TensorProduct.map bg5_X bg5_X (cs p)
    simp only [cs, bg5_X, mX, LinearMap.smul_apply, LinearMap.add_apply, comp_apply, flip_apply,
     mk_apply, coe_mk,
     AddHom.coe_mk, map_smul, map_add, map_tmul, e0, e1, neg_zero,
     show ((0, -1) : ℂ × ℂ) = -e1 by ext <;> simp [e1],
     show ((-p.2, p.1) : ℂ × ℂ) = -(p.2, -p.1) by ext <;> simp, tmul_neg, neg_tmul]),
   Subtype.ext (ext fun p : ℂ × ℂ => by
    change bg5_0 (cs p) = p; simp only [cs, LinearMap.smul_apply, LinearMap.add_apply, comp_apply,
     flip_apply, mk_apply,
     map_smul, map_add, bg5_0, lift.tmul, mk₂_apply, mX, coe_mk, AddHom.coe_mk, e0, e1]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)),
   Subtype.ext (TensorProduct.ext' fun (p q : ℂ × ℂ) => by
    change cs (bg5_0 (p ⊗ₜ q)) = TensorProduct.map bg5_0 (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ)
     ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).symm (p ⊗ₜ cs q))
    simp only [cs, LinearMap.smul_apply, LinearMap.add_apply, comp_apply, flip_apply, mk_apply,
     tmul_smul, tmul_add,
     map_smul, map_add, assoc_symm_tmul, map_tmul, id_apply]
    exact congrArg (fun u : ℂ × ℂ => (2 : ℂ)⁻¹ • (bg5_0 (p ⊗ₜ q) ⊗ₜ e0 + u ⊗ₜ e1)) (Prod.ext rfl
     rfl)),
   Subtype.ext (TensorProduct.ext' fun (p q : ℂ × ℂ) => by
    let gR : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
     TensorProduct.map (LinearMap.id : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ) bg5_0 ∘ₗ
      (TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).toLinearMap ∘ₗ
      (TensorProduct.mk ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) (ℂ × ℂ)).flip q
    change cs (bg5_0 (p ⊗ₜ q)) = gR (cs p)
    simp only [cs, LinearMap.smul_apply, LinearMap.add_apply, comp_apply, flip_apply, mk_apply,
     map_smul, map_add]; refine congrArg ((2 : ℂ)⁻¹ • ·) (Eq.trans ?_ (show p ⊗ₜ bg5_0 (e0 ⊗ₜ q) +
     mX p ⊗ₜ bg5_0 (e1 ⊗ₜ q) = gR (p ⊗ₜ e0) + gR (mX p ⊗ₜ e1) from rfl))
    rw [dec (mX (bg5_0 (p ⊗ₜ q))), dec (bg5_0 (p ⊗ₜ q))]
    conv_rhs => rw [dec (bg5_0 (e0 ⊗ₜ q)), dec (bg5_0 (e1 ⊗ₜ q)), dec (mX p), dec p]
    simp only [bg5_0, mX, lift.tmul, mk₂_apply, coe_mk, AddHom.coe_mk, e0, e1, Prod.fst_add,
     Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
     add_smul, add_tmul, tmul_add, ← smul_tmul', tmul_smul, smul_add, smul_smul]; module)⟩
 have hcn : bg5_1.IsConnected := (LinearEquiv.finrank_eq
  { toFun := fun f : bg5_b.Hom bg5_b.unit bg5_Z => (f.1 (1 : ℂ)).1, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl, invFun := fun c => c • bg5_1.one, right_inv := mul_one,
    left_inv := fun f => Subtype.ext (ext fun z : ℂ => by
     let fL : ℂ →ₗ[ℂ] ℂ × ℂ := f.1
     have h2 : (fL 1).2 = 0 := by
      have q : (fL 1).2 = -(fL 1).2 := congrArg Prod.snd (LinearMap.congr_fun (f.2.1 bg5_a) (1 : ℂ))
      linear_combination (2 : ℂ)⁻¹ * q
     have hz : fL z = z • fL 1 := by simpa using fL.map_smul z 1
     change ((fL 1).1 * z, (fL 1).1 * 0) = fL z; rw [hz]
     exact Prod.ext (mul_comm _ _) (show (fL 1).1 * 0 = z * (fL 1).2 by simp [h2])) }).trans
  (Module.finrank_self ℂ)
 let sc : ℂ → ℂ × ℂ →ₗ[ℂ] ℂ × ℂ := fun a =>
  ⟨⟨fun p => (p.1, a * p.2), fun _ _ => Prod.ext rfl (mul_add _ _ _)⟩,
   fun c p => Prod.ext rfl (mul_left_comm a c p.2)⟩
 have hai : AlgIso bg5_1 (opAlg bg5_1) :=
  ⟨⟨bg5_W (sc I) fun p : ℂ × ℂ => Prod.ext rfl (mul_neg I p.2),
    bg5_W (sc (-I)) fun p : ℂ × ℂ => Prod.ext rfl (mul_neg (-I) p.2),
    Subtype.ext (ext fun p : ℂ × ℂ => Prod.ext rfl (show -I * (I * p.2) = p.2 by
     linear_combination -p.2 * I_sq)),
    Subtype.ext (ext fun p : ℂ × ℂ => Prod.ext rfl (show I * (-I * p.2) = p.2 by
     linear_combination -p.2 * I_sq))⟩,
   Subtype.ext (TensorProduct.ext' fun (p q : ℂ × ℂ) => by
    change sc I (bg5_0 (p ⊗ₜ q)) = bg5_0 ((bg5_c bg5_Z bg5_Z).1 (sc I p ⊗ₜ sc I q))
    have h1 : bg5_0 ((bg5_c bg5_Z bg5_Z).1 (sc I p ⊗ₜ sc I q)) = (2 : ℂ)⁻¹ •
      (bg5_0 ((q.1, I * q.2) ⊗ₜ (p.1, I * p.2)) + bg5_0 ((q.1, I * q.2) ⊗ₜ (p.1, -(I * p.2))) +
       bg5_0 ((q.1, -(I * q.2)) ⊗ₜ (p.1, I * p.2)) - bg5_0 ((q.1, -(I * q.2)) ⊗ₜ (p.1, -(I * p.2))))
        :=
     (congrArg bg5_0 (bg5_e bg5_Z bg5_Z (sc I p) (sc I q))).trans (bg5_l bg5_0 _ _ _ _ _)
    have cmE : ∀ u v : ℂ × ℂ, bg5_0 (u ⊗ₜ v) = (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1) := fun
     _ _ => rfl
    have scE : ∀ u : ℂ × ℂ, sc I u = (u.1, I * u.2) := fun _ => rfl
    rw [h1]; simp only [scE, cmE, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_eq_mul]
    exact Prod.ext (by linear_combination p.2 * q.2 * I_sq) (by ring)),
   Subtype.ext (ext fun _ : ℂ => Prod.ext rfl (mul_zero I))⟩
 have hrop : IsRevOppositeAlg bg5_1 (opAlg bg5_1) :=
  ⟨⟨bg5_b.id _, bg5_b.id _, bg5_b.id_comp _, bg5_b.id_comp _⟩, bg5_b.comp_id _,
   (bg5_b.comp_id bg5_1.opMul).trans ((bg5_b.id_comp bg5_1.revOpMul).symm.trans
    (congrArg (bg5_b.comp · bg5_1.revOpMul) (bg5_b.tensor_id _ _).symm))⟩
 refine ⟨bg5_b, bg5_1, bg5_b.braid_inv, hrk, ⟨π, hπ⟩, hsep,
  ⟨opAlg bg5_1, opAlg bg5_1, tensorAlg (opAlg bg5_1) bg5_1, tensorAlg bg5_1 (opAlg bg5_1), unitAlg
   bg5_b, isOp_op bg5_1, hrop,
   isTA_tA _ _, isTA_tA _ _, isUA_uA _, meqTrans (meqIso (tAlgCgr hai.symm (AlgIso.refl bg5_1)))
    bg5_2,
   meqTrans (meqIso (tAlgCgr (AlgIso.refl bg5_1) hai.symm)) bg5_2⟩,
  ⟨⟨_, _, isTA_tA bg5_1 bg5_1, isUA_uA _, bg5_2⟩, fun U hU hM => ?_⟩, hcn,
  ⟨_, isOp_op bg5_1, ⟨hai⟩⟩, ⟨_, hrop, ⟨hai⟩⟩⟩
 rcases meqTrans hM (meqIso ((isUA_iff U).1 hU).some) with ⟨F⟩
 let U1 : RightMod (unitAlg bg5_b) := ⟨_, (unitAlg bg5_b).mul, (unitAlg bg5_b).mul_assoc, (unitAlg
  bg5_b).mul_one⟩
 let K := F.invFun U1
 let _ := K.carrier.1.toProj.addCommGroup; let _ := K.carrier.1.toProj.module
 have hm : ∀ (k : K.carrier.1.toProj.V) (p q : ℂ × ℂ), K.act.1 (K.act.1 (k ⊗ₜ p) ⊗ₜ q) =
  K.act.1 (k ⊗ₜ bg5_0 (p ⊗ₜ q)) := fun k p q => LinearMap.congr_fun (congrArg Subtype.val
   K.act_assoc) ((k ⊗ₜ p) ⊗ₜ q)
 let rε : K.carrier.1.toProj.V →ₗ[ℂ] K.carrier.1.toProj.V := K.act.1 ∘ₗ (TensorProduct.mk ℂ _
  _).flip e1
 have hε2 : ∀ k, rε (rε k) = k := fun k => (hm k e1 e1).trans
  ((congrArg (fun q => K.act.1 (k ⊗ₜ q)) (show bg5_0 (e1 ⊗ₜ e1) = e0 by ext <;> simp [bg5_0, e0,
   e1])).trans
   ((show K.act.1 (k ⊗ₜ e0) = (1 : ℂ) • k from LinearMap.congr_fun (congrArg Subtype.val K.act_one)
    (k ⊗ₜ (1 : ℂ))).trans (one_smul ℂ k)))
 have hεP : ∀ k, K.carrier.1.toProj.ρ bg5_a (rε k) = -rε (K.carrier.1.toProj.ρ bg5_a k) := fun k =>
  ((LinearMap.congr_fun (K.act.2.1 bg5_a) (k ⊗ₜ e1)).symm.trans (congrArg K.act.1
   ((congrArg (fun q : ℂ × ℂ => K.carrier.1.toProj.ρ bg5_a k ⊗ₜ[ℂ] q) (show ((0, -(1 : ℂ)) : ℂ × ℂ)
    = -e1 from Prod.ext neg_zero.symm rfl)).trans
    (tmul_neg _ _)))).trans (map_neg K.act.1 _)
 have hcm (p : ℂ × ℂ) : bg5_0 (e1 ⊗ₜ p) = bg5_0 (p ⊗ₜ e1) := by ext <;> simp [bg5_0, e1]
 let τf : ℂ ⊗[ℂ] K.carrier.1.toProj.V →ₗ[ℂ] _ := lift ⟨⟨(· • rε), fun a b => add_smul a b rε⟩, fun a
  b => mul_smul a b rε⟩
 let τg := (TensorProduct.lid ℂ K.carrier.1.toProj.V).symm.toLinearMap ∘ₗ rε
 let eK : RightModIso (cLData π K).mod K :=
  ⟨⟨bg5_W (X := bg5_b.tensor π K.carrier) (Y := K.carrier) τf fun t : ℂ ⊗[ℂ] _ => by
     let Pπ : ℂ →ₗ[ℂ] ℂ := -LinearMap.id
     change τf (TensorProduct.map Pπ (K.carrier.1.toProj.ρ bg5_a) t) = K.carrier.1.toProj.ρ bg5_a
      (τf t)
     refine TensorProduct.induction_on t (by simp) (fun z k => ?_) fun _ _ a b => by simp [a, b]
     change (-z) • rε _ = K.carrier.1.toProj.ρ bg5_a (z • rε k); rw [map_smul, hεP, smul_neg,
      neg_smul],
    Subtype.ext (TensorProduct.ext (TensorProduct.ext' fun (z : ℂ) (k : K.carrier.1.toProj.V) =>
     ext fun p : ℂ × ℂ => (congrArg K.act.1 (smul_tmul' z (rε k) p).symm).trans
      ((K.act.1.map_smul z _).trans (congrArg (fun w : K.carrier.1.toProj.V => z • w) ((hm k e1
       p).trans
       ((congrArg (fun q => K.act.1 (k ⊗ₜ q)) (hcm p)).trans (hm k p e1).symm))))))⟩,
   ⟨bg5_W (X := K.carrier) (Y := bg5_b.tensor π K.carrier) τg fun k : K.carrier.1.toProj.V =>
     show (1 : ℂ) ⊗ₜ rε _ = (-(1 : ℂ)) ⊗ₜ K.carrier.1.toProj.ρ bg5_a (rε k) by
      rw [hεP k, tmul_neg, neg_tmul, neg_neg],
    Subtype.ext (TensorProduct.ext' fun (k : K.carrier.1.toProj.V) (p : ℂ × ℂ) =>
     congrArg (fun w : K.carrier.1.toProj.V => (1 : ℂ) ⊗ₜ[ℂ] w) ((hm k e1 p).trans ((congrArg (fun q
      => K.act.1 (k ⊗ₜ q)) (hcm p)).trans
      (hm k p e1).symm)))⟩,
   Subtype.ext (show τg ∘ₗ τf = LinearMap.id from TensorProduct.ext' fun (z : ℂ) k =>
    show (1 : ℂ) ⊗ₜ rε (z • rε k) = z ⊗ₜ k by
     rw [map_smul, hε2, tmul_smul, smul_tmul', smul_eq_mul, mul_one]),
   Subtype.ext (show τf ∘ₗ τg = LinearMap.id from ext fun k => (one_smul ℂ _).trans (hε2 k))⟩
 let cU := F.counitIso U1
 let eT := (cLIso π cU.symm).trans (((F.actIso (cLData π K) (cLData π (F.toFun K))).symm.trans
  (F.mapIso eK)).trans cU)
 let v1 : ℂ ⊗[ℂ] ℂ := (1 : ℂ) ⊗ₜ 1
 have hp : eT.hom.hom.1 ((-(1 : ℂ)) ⊗ₜ (1 : ℂ)) = eT.hom.hom.1 v1 := LinearMap.congr_fun
  (eT.hom.hom.2.1 bg5_a) v1
 have h0 : eT.hom.hom.1 v1 = 0 := (smul_eq_zero.1 ((two_smul ℂ (eT.hom.hom.1 v1)).trans
  (add_eq_zero_iff_eq_neg.2 ((hp.symm.trans (congrArg eT.hom.hom.1 (neg_tmul (1 : ℂ) (1 :
   ℂ)))).trans
   (map_neg eT.hom.hom.1 v1))))).resolve_left two_ne_zero
 have hi : eT.inv.hom.1 (eT.hom.hom.1 v1) = v1 := LinearMap.congr_fun (congrArg Subtype.val
  eT.hom_inv) v1
 rw [h0, map_zero] at hi
 exact one_ne_zero (((one_smul ℂ (1 : ℂ)).symm.trans
  (congrArg (fun t : ℂ ⊗[ℂ] ℂ => TensorProduct.lid ℂ ℂ t) hi.symm)).trans (TensorProduct.lid ℂ
   ℂ).map_zero)
private lemma bg5_k {B : BraidedFusionCat} {A C : AlgObj B} (e : AlgIso A C) :
 A.unitMultiplicity = C.unitMultiplicity := by
 let _ := B.homAddCommGroup B.unit A.carrier; let _ := B.homModule B.unit A.carrier
 let _ := B.homAddCommGroup B.unit C.carrier; let _ := B.homModule B.unit C.carrier
 exact (LinearEquiv.ofLinearMap
  ⟨⟨(B.comp · e.toIso.hom), fun _ _ => B.comp_add_left _ _ _⟩, fun _ _ => B.comp_smul_left _ _ _⟩
  ⟨⟨(B.comp · e.toIso.inv), fun _ _ => B.comp_add_left _ _ _⟩, fun _ _ => B.comp_smul_left _ _ _⟩
  (ext fun f => (B.comp_assoc _ _ _).trans ((congrArg (B.comp f) e.toIso.inv_hom).trans (B.comp_id
   f)))
  (ext fun f => (B.comp_assoc _ _ _).trans ((congrArg (B.comp f) e.toIso.hom_inv).trans (B.comp_id
   f)))).finrank_eq
private lemma bg5_y {B : BraidedFusionCat} {A C : AlgObj B} (e : AlgIso A C)
 (h : A.IsAntiautomorphic) : C.IsAntiautomorphic :=
 let ⟨_, hp, ⟨β⟩⟩ := h
 ⟨opAlg C, isOp_op C, ⟨e.symm.trans (β.trans ((isoOp hp (isOp_op A)).trans (opCgr e)))⟩⟩
private lemma bg5_m {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsSignCocycle β)
 (M : RepModel G) (R : ProjRep G β) (hR : R.IsNonzero)
 (hn : ∀ S : ProjRep G β, S.IsIrreducible → ¬ S.IsTwistedSelfDual) (Y : AlgObj M.cat)
 (hM : MoritaEquiv (M.endAlg hβ.1 R hR) Y) : ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic) :=
 fun ⟨hc, ha⟩ => by
  rcases M.endAlg_classify hβ.1 R hR Y hM with ⟨S, hS, ⟨α⟩⟩
  have hi := (M.endAlg_dict hβ S hS).1.1 ((bg5_k α).symm.trans hc)
  exact hn S hi (((M.endAlg_dict hβ S hS).2 hi).1 (bg5_y α ha))
private lemma bg5_r {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsSignCocycle β)
 {R : ProjRep G β} (hR : R.IsNonzero)
 (hM : ∀ Y, MoritaEquiv (g1Alg hβ.1 true R) Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) (Y : AlgObj
  (buildYDCat G true))
 (hY : MoritaEquiv (g1Alg hβ.1 true R) Y) (ha : Y.IsAntiautomorphic) : 2 ≤ Y.unitMultiplicity := by
 rcases g1Cls hβ.1 true R hR Y hY with ⟨S, hk, hS, ⟨α⟩⟩
 have hu := gEndUmc hβ.1 true S hk hS; have hm := bg5_k α
 exact hm ▸ hu.2 fun hi => hM Y hY ⟨hm.trans (hu.1.2 hi), ha⟩
private lemma bg5_T {G : Type} [Group G] [Fintype G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
 {R : ProjRep G β} (hR : R.IsNonzero) (Y : AlgObj (buildYDCat G false))
 (hY : MoritaEquiv (g1Alg hβ false R) Y)
 (hn : ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic)))
 (ha : Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) : 2 ≤ Y.unitMultiplicity := by
 rcases g1Cls hβ false R hR Y hY with ⟨S, hk, hS, ⟨α⟩⟩
 have hu := gEndUmc hβ false S hk hS; have hm := bg5_k α
 exact hm ▸ hu.2 fun hi => hn ⟨hm.trans (hu.1.2 hi), ha⟩
private lemma bg5_E {G : Type} [Group G] [Finite G] {β : G → G → ℂ} (hβ : IsNormTwoCocycle β) :
 ∃ S : ProjRep G β, S.IsIrreducible := by
 let _ := Fintype.ofFinite G; rcases prWedd G hβ with ⟨I, hf, S, hSi, _, _, hw⟩; let _ := hf
 have hp : 0 < Fintype.card I := Nat.pos_of_ne_zero fun z => by
  have he : IsEmpty I := Fintype.card_eq_zero_iff.1 z
  exact Fintype.card_ne_zero (hw.symm.trans (sum_eq_zero fun i _ => he.elim i))
 rcases Fintype.card_pos_iff.1 hp with ⟨i⟩; exact ⟨S i, hSi i⟩
end
/-- General categorical foundations in any braided fusion category `B`:
`MoritaEquiv` is an equivalence relation compatible with algebra isomorphism and braided tensor
product `(A, C) |-> A (x)_B C`, making `Mor(B)` an associative unital monoid with unit `1`; every
Azumaya algebra is two-sided Morita-invertible with `[A^{op}] = [A^{revOp}] = [A]^{-1}`; and an
Azumaya algebra satisfies `A (x)_B A ~_M 1` if and only if `A ~_M A^{op}` (equivalently
`A ~_M A^{revOp}`). -/
theorem morita_monoid_and_azumaya_foundations (B : BraidedFusionCat) :
    (∀ A : AlgObj B, MoritaEquiv A A) ∧
    (∀ A C : AlgObj B, MoritaEquiv A C → MoritaEquiv C A) ∧
    (∀ A C D : AlgObj B, MoritaEquiv A C → MoritaEquiv C D → MoritaEquiv A D) ∧
    (∀ A C : AlgObj B, Nonempty (AlgIso A C) → MoritaEquiv A C) ∧
    (∀ A₁ A₂ C₁ C₂ T₁ T₂ : AlgObj B,
      MoritaEquiv A₁ A₂ → MoritaEquiv C₁ C₂ →
      IsTensorAlg A₁ C₁ T₁ → IsTensorAlg A₂ C₂ T₂ → MoritaEquiv T₁ T₂) ∧
    (∀ A U T₁ T₂ : AlgObj B,
      IsUnitAlg U → IsTensorAlg U A T₁ → IsTensorAlg A U T₂ →
      Nonempty (AlgIso T₁ A) ∧ Nonempty (AlgIso T₂ A)) ∧
    (∀ A C D AC CD L R : AlgObj B,
      IsTensorAlg A C AC → IsTensorAlg C D CD →
      IsTensorAlg AC D L → IsTensorAlg A CD R → Nonempty (AlgIso L R)) ∧
    (∀ A : AlgObj B, A.IsAzumaya →
      A.IsMoritaInvertible ∧
      (∀ Aop Arop : AlgObj B, IsOppositeAlg A Aop → IsRevOppositeAlg A Arop →
        MoritaEquiv Aop Arop) ∧
      (∀ T U Aop Arop : AlgObj B,
        IsTensorAlg A A T → IsUnitAlg U → IsOppositeAlg A Aop → IsRevOppositeAlg A Arop →
        (MoritaEquiv T U ↔ MoritaEquiv A Aop) ∧ (MoritaEquiv T U ↔ MoritaEquiv A Arop))) := by
 let tI : ∀ {A C T : AlgObj B}, IsTensorAlg A C T → AlgIso T (tensorAlg A C) :=
  fun h => ((isTA_iff _ _ _).1 h).some
 let uI : ∀ {U : AlgObj B}, IsUnitAlg U → AlgIso U (unitAlg B) :=
  fun {U} h => ((isUA_iff U).1 h).some
 refine ⟨meqRefl, fun _ _ => meqSymm, fun _ _ _ => meqTrans,
  fun _ _ ⟨e⟩ => meqIso e, fun _ _ _ _ _ _ m1 m2 h1 h2 =>
   meqTrans (meqIso (tI h1)) (meqTrans (tAlgMEq m1 m2) (meqIso (tI h2).symm)),
  fun A U T₁ T₂ hU h1 h2 =>
   ⟨⟨(tI h1).trans ((tAlgCgr (uI hU) (AlgIso.refl A)).trans (tAlgUL A))⟩,
    ⟨(tI h2).trans ((tAlgCgr (AlgIso.refl A) (uI hU)).trans (tAlgUR A))⟩⟩,
  fun A C D _ _ L R a b c d => ⟨(tI c).trans ((tAlgCgr (tI a) (AlgIso.refl D)).trans
   ((tAlgAsc A C D).trans ((tAlgCgr (AlgIso.refl A) (tI b).symm).trans (tI d).symm)))⟩,
  fun A hAz => ?_⟩
 have hopE : ∀ P Q, IsOppositeAlg A P → IsRevOppositeAlg A Q → MoritaEquiv P Q := fun P Q hp hq =>
  meqTrans (meqIso (isoOp hp (isOp_op A))) (meqTrans (azOpRev hAz).1 (meqIso (isoROp (isROp_rOp A)
   hq)))
 refine ⟨⟨opAlg A, _, _, _, isTA_tA _ _, isTA_tA _ _, isUA_uA B, ?_, ?_⟩, hopE,
  fun T U P Q hT hU hp hq => ?_⟩
 · have ⟨_, Q, _, T₂, U, _, hq, _, hT₂, hU, _, hM₂⟩ := hAz
   exact meqTrans (tAlgMEq (meqRefl A) (hopE _ Q (isOp_op A) hq))
    (meqTrans (meqIso (tI hT₂).symm) (meqTrans hM₂ (meqIso (uI hU))))
 · rcases hAz with ⟨P, _, T₁, _, U, hp, _, hT₁, _, hU, hM₁, _⟩
   exact meqTrans (tAlgMEq (meqIso (isoOp (isOp_op A) hp)) (meqRefl A))
    (meqTrans (meqIso (tI hT₁).symm) (meqTrans hM₁ (meqIso (uI hU))))
 · have h1 : MoritaEquiv T U ↔ ∃ T' U', IsTensorAlg A A T' ∧ IsUnitAlg U' ∧ MoritaEquiv T' U' :=
    ⟨fun h => ⟨T, U, hT, hU, h⟩, fun ⟨_, _, a, b, h⟩ => meqTrans (meqIso ((tI hT).trans (tI
     a).symm))
     (meqTrans h (meqIso ((uI b).trans (uI hU).symm)))⟩
   have h2 : MoritaEquiv (opAlg A) P := meqIso (isoOp (isOp_op A) hp)
   have h3 := hopE _ Q (isOp_op A) hq
   exact ⟨h1.trans ((azSqIff hAz).trans ⟨fun h => meqTrans h h2, fun h => meqTrans h (meqSymm h2)⟩),
    h1.trans ((azSqIff hAz).trans ⟨fun h => meqTrans h h3, fun h => meqTrans h (meqSymm h3)⟩)⟩
/-- Affirmative resolution of Theo Johnson-Freyd's MathOverflow question 382559, realized in the
symmetric braided fusion category `B = Rep_C(K32)` of rank `20` (for the order-`32` Heisenberg
central quotient `K32`): there exists a connected, separable, Azumaya algebra object `X in Alg(B)`
whose Morita equivalence class has exact order `2` (`X (x)_B X ~_M 1` and `X !~_M 1`), such that NO
algebra object `Y ~_M X` (separable or not) is simultaneously connected and isomorphic to its
braided opposite `Y^{op}`, whereas a separable algebra `Z ~_M X` of sharp minimum unit multiplicity
`2` IS isomorphic to `Z^{op}`. -/
theorem mathoverflow_382559 :
    ∃ (B : BraidedFusionCat) (X : AlgObj B),
      B.IsSymmetric ∧ B.rank = 20 ∧
      X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
      (∃ Z : AlgObj B, MoritaEquiv X Z ∧ Z.IsSeparable ∧ Z.IsAntiautomorphic ∧
        Z.unitMultiplicity = 2) ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y → Y.IsAntiautomorphic → 2 ≤ Y.unitMultiplicity) := by
 have hβ := heisSign 2; let R := schrRep 2 false; have hR := schrIrr 2 false
 rcases heisCGen 2 with ⟨hc, hβc, hcm, _, hck, hpr, _⟩
 rcases ccPrObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hck (hpr (by norm_num)) with ⟨hn, hnc⟩
 let M := mkRep (HeisenbergQuot 2); have hno := bg5_m hβ M R hR.1 hn
 rcases schrPair 2 (by norm_num) true with ⟨hp, _, hs, ha, _, h2⟩
 exact ⟨M.cat, M.endAlg hβ.1 R hR.1, M.isSymmetric, k32Props.2.1,
  (M.endAlg_dict hβ R hR.1).1.2 hR, (M.endAlg_sep_azumaya hβ.1 R hR.1).1,
  (M.endAlg_sep_azumaya hβ.1 R hR.1).2, g1Ord2 (bg5_f hβ) hnc true R hR.1, hno,
  ⟨M.endAlg hβ.1 _ hp, M.endAlg_morita hβ.1 R _ hR.1 hp, hs, ha, h2⟩, bg5_r hβ hR.1 hno⟩
/-- Nondegenerate (modular, non-symmetric) strengthening of MathOverflow 382559 in the Drinfeld
center `Z(Vec_{K32})` of rank `352`: the grade-`1` Azumaya algebra `X` has exact Morita order `2`,
NO algebra `Y ~_M X` (across all `G`-graded Yetter-Drinfeld algebras, separable or not) is
simultaneously connected and isomorphic to either `Y^{op}` or `Y^{revOp}`, and minimal unit
multiplicity `2` is achieved by a separable algebra `Z ~_M X` isomorphic to both `Z^{op}` and
`Z^{revOp}`. -/
theorem modular_mathoverflow_382559 :
    ∃ (B : BraidedFusionCat) (X : AlgObj B),
      B.IsNondegenerate ∧ ¬ B.IsSymmetric ∧ B.rank = 352 ∧
      X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y →
        ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
      (∃ Z : AlgObj B, MoritaEquiv X Z ∧ Z.IsSeparable ∧
        Z.IsAntiautomorphic ∧ Z.IsRevAntiautomorphic ∧ Z.unitMultiplicity = 2) ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y →
        (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity) := by
 classical
 have hβ := heisSign 2; let R := schrRep 2 false; have hR := schrIrr 2 false
 rcases heisCGen 2 with ⟨hc, hβc, hcm, _, hck, hpr, hd⟩
 rcases ccPrObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hck (hpr (by norm_num)) with ⟨_, hnc⟩
 have hd0 := fun Y hM => ccDrinObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hck (hpr (by norm_num)) hd R hR.1 Y hM
 have ho : ∀ Y, MoritaEquiv (g1Alg hβ.1 false R) Y →
   ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic)) :=
  fun Y hM ⟨hc', ha⟩ => ha.elim ((hd0 Y hM).1 hc').1 ((hd0 Y hM).1 hc').2
 rcases schrPair 2 (by norm_num) false with ⟨hp, _, hs, ha, hr, h2⟩
 exact ⟨buildYDCat (HeisenbergQuot 2) false, g1Alg hβ.1 false R, ydNondeg _, ydNotSym
  ⟨HeisenbergQuot.centralGen _, fun z => (by norm_num : (1 : ℂ) ≠ -1) (by
     have q := hpr (by omega); rw [z] at q
     simp only [one_pow, (hβ.1.2.1 1).1, Finset.prod_const_one] at q; exact q)⟩,
  k32Props.2.2.1, (gEndUmc hβ.1 false (prToGr R) Bool.noConfusion hR.1).1.2 ⟨hR.1, fun W h _ => hR.2
   W h⟩,
  g1Sep hβ.1 false R hR.1, g1Az hβ.1 false R hR.1, g1Ord2 (bg5_f hβ) hnc false R hR.1, ho,
  ⟨g1Alg hβ.1 false _, ⟨g1MEq hβ.1 false R _ hR.1 hp⟩, hs, ha, hr, h2⟩,
  fun Y hM => (hd0 Y hM).2⟩
/-- Uniform all-centralizer strengthening on the order-`512` group `K512`, contrasted with the
non-central abelian centralizer phenomenon on `K32`: in `K512`, the central involution lies in
`[C_{K512}(g), C_{K512}(g)]` for EVERY `g in K512`, blocking twisted self-duality of irreducible
`k512SignCocycle|_{C_{K512}(g)}`-representations uniformly across all `512` centralizers and
yielding a nondegenerate `Z(Vec_{K512})` witness, whereas `K32` possesses a non-central element
whose centralizer is abelian of order `16` (so the restricted cocycle admits a twisted self-dual
irreducible representation even though every graded algebra in `Z(Vec_{K32})` is still blocked). -/
theorem k512_uniform_centralizer_strengthening :
    ∃ (_ : Group K512) (_ : Fintype K512) (_ : Group K32) (_ : Fintype K32),
      (∀ p q : K512, p * q = K512.mulOp p q) ∧
      (∀ p q : K32, p * q = HeisenbergQuot.mulOp p q) ∧
      Fintype.card K512 = 512 ∧
      IsSignCocycle k512SignCocycle ∧
      (∀ g : K512, ∃ x y : K512,
        x * g = g * x ∧ y * g = g * y ∧ x * y * x⁻¹ * y⁻¹ = K512.centralInv) ∧
      (∀ (g : K512) (H : Subgroup K512), (∀ h : K512, h ∈ H ↔ h * g = g * h) →
        (∀ R : ProjRep H (fun x y => k512SignCocycle x.1 y.1),
          R.IsIrreducible → ¬ R.IsTwistedSelfDual) ∧
        ¬ IsCoboundary (fun x y : H => k512SignCocycle x.1 y.1)) ∧
      (∃ (hkβ : IsNormTwoCocycle k512SignCocycle) (D : DrinfeldCenterModel K512)
        (R : ProjRep K512 k512SignCocycle) (hR : R.IsNonzero),
        let X := D.gradeOneEndAlg hkβ R hR
        ¬ D.cat.IsSymmetric ∧ X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
        ∀ Y : AlgObj D.cat, MoritaEquiv X Y →
          ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
      (∃ (g₀ : K32) (H₀ : Subgroup K32) (_ : Fintype H₀),
        (∀ h : K32, h ∈ H₀ ↔ h * g₀ = g₀ * h) ∧
        Fintype.card H₀ = 16 ∧ (∀ x y : H₀, x * y = y * x) ∧
        ∃ R₀ : ProjRep H₀ (fun x y => heisenbergSignCocycle 2 x.1 y.1),
          R₀.IsIrreducible ∧ R₀.IsTwistedSelfDual) := by
 rcases k512_props with ⟨hcd, hβ, hc, hβc, hc2, hβcc, hd, hC⟩
 refine ⟨instGroupK512, instFintypeK512, instGroupK32, instFintypeK32, fun _ _ => rfl,
  fun _ _ => rfl, hcd, hβ, hC, fun g H hH => ?_, ?_, ?_⟩
 · have hcH : K512.centralInv ∈ H := (hH _).2 (hc g)
   have ⟨x, y, hx, hy, hxy⟩ := hC g
   exact (ccPrObs (G := H) (β := fun a b => k512SignCocycle a.1 b.1)
    ⟨⟨fun a b => hβ.1.1 a.1 b.1, fun a => hβ.1.2.1 a.1, fun a b z => hβ.1.2.2 a.1 b.1 z.1⟩,
     fun a b => hβ.2 a.1 b.1⟩ ⟨_, hcH⟩ 2 ⟨1, rfl⟩
    (fun a => Subtype.ext (hc a.1)) (fun a => hβc a.1)
    ⟨⟨x, (hH x).2 hx⟩, ⟨y, (hH y).2 hy⟩, Subtype.ext hxy⟩ (Subtype.ext hc2)
    (by simp [Finset.prod_range_succ, (hβ.1.2.1 _).2, hβcc]))
 · classical
   let R := k512Rep false; have hR := k512Irr false; let D := mkDrin K512
   have hp : (∏ j ∈ Finset.range 2, k512SignCocycle K512.centralInv (K512.centralInv ^ j)) = -1 :=
    by simp [Finset.prod_range_succ, (hβ.1.2.1 _).2, hβcc]
   have hcm : ∃ x y : K512, x * y * x⁻¹ * y⁻¹ = K512.centralInv :=
    let ⟨x, y, _, _, e⟩ := hC 1; ⟨x, y, e⟩
   rcases ccPrObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hc2 hp with ⟨_, hnc⟩
   exact ⟨hβ.1, D, R, hR.1, ydNotSym ⟨K512.centralInv, fun z => (by norm_num : (1 : ℂ) ≠ -1) (by
    have q := hβcc; rwa [z, (hβ.1.2.1 1).1] at q)⟩,
    (gEndUmc hβ.1 false (prToGr R) Bool.noConfusion hR.1).1.2 ⟨hR.1, fun W h _ => hR.2 W h⟩,
    (D.endAlg_sep_azumaya hβ.1 R hR.1).1, (D.endAlg_sep_azumaya hβ.1 R hR.1).2,
    g1Ord2 (bg5_f hβ) hnc false R hR.1, fun Y hM ⟨hc', ha⟩ =>
     let q := (ccDrinObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hc2 hp hd R hR.1 Y hM).1 hc'
     ha.elim q.1 q.2⟩
 · classical
   rcases k32Props.2.2.2 with ⟨g₀, h16, hab⟩
   let H₀ : Subgroup K32 := ⟨⟨⟨{h | h * g₀ = g₀ * h}, fun {a b} ha hb => by
    change a * b * g₀ = g₀ * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]⟩,
    show (1 : K32) * g₀ = g₀ * 1 by simp⟩, fun {a} (ha : a * g₀ = g₀ * a) => show a⁻¹ * g₀ = g₀ *
     a⁻¹ by
     calc a⁻¹ * g₀ = a⁻¹ * (g₀ * (a * a⁻¹)) := by rw [mul_inv_cancel, mul_one]
      _ = a⁻¹ * (a * g₀) * a⁻¹ := by rw [← mul_assoc g₀, ← ha, ← mul_assoc a⁻¹]
      _ = g₀ * a⁻¹ := by rw [inv_mul_cancel_left]⟩
   have h2 := heisSign 2
   have hβH : IsSignCocycle (fun x y : H₀ => heisenbergSignCocycle 2 x.1 y.1) :=
    ⟨⟨fun x y => h2.1.1 x.1 y.1, fun x => h2.1.2.1 x.1, fun x y z => h2.1.2.2 x.1 y.1 z.1⟩,
     fun x y => h2.2 x.1 y.1⟩
   let _ : CommGroup H₀ := { (inferInstance : Group H₀) with mul_comm := fun x y => Subtype.ext (hab
    _ _ x.2 y.2) }
   rcases bg5_E hβH.1 with ⟨S, hS⟩
   exact ⟨g₀, H₀, inferInstance, fun _ => Iff.rfl,
    (Fintype.card_congr ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ =>
     rfl⟩).trans h16,
    mul_comm, S, hS, bg5_D hβH S hS⟩
/-- Exact projective-representation criterion in `Rep_C(G)` for any finite group `G` and normalized
sign cocycle `beta in Z^2(G, {+-1})`, together with the twisted Frobenius-Schur sign equivalence
`R.IsTwistedSelfDual <-> R.HasSignedTwistedForm` (`eps in {+1, -1}`): a Morita class `[End_C(R)]`
admits a connected antiautomorphic representative if and only if some irreducible `beta`-projective
representation admits a `chi`-twisted self-duality (equivalently a nondegenerate `eps`-symmetric
`chi`-equivariant bilinear form). -/
theorem rep_connected_antiautomorphic_iff (G : Type) [Group G] [Fintype G] :
    ∃ M : RepModel G,
      M.cat.rank = Nat.card (ConjClasses G) ∧
      ∀ (β : G → G → ℂ) (hβ : IsSignCocycle β) (R : ProjRep G β) (hR : R.IsNonzero),
        (R.IsIrreducible → (R.IsTwistedSelfDual ↔ R.HasSignedTwistedForm)) ∧
        ((∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
            Y.IsConnected ∧ Y.IsAntiautomorphic) ↔
          ∃ S : ProjRep G β, S.IsIrreducible ∧ S.IsTwistedSelfDual) ∧
        (¬ IsCoboundary β → (M.endAlg hβ.1 R hR).HasMoritaOrderTwo) := by
 let M := mkRep G
 refine ⟨M, (ydTrueRk G).trans Nat.card_eq_fintype_card.symm, fun β hβ R hR =>
  ⟨prTsdIff hβ.1 R, ⟨fun ⟨Y, hM, hc, ha⟩ => ?_, fun ⟨S, hS, ht⟩ =>
    ⟨M.endAlg hβ.1 S hS.1, M.endAlg_morita hβ.1 R S hR hS.1, (M.endAlg_dict hβ S hS.1).1.2 hS,
     ((M.endAlg_dict hβ S hS.1).2 hS).2 ht⟩⟩,
   fun hnc => g1Ord2 (bg5_f hβ) hnc true R hR⟩⟩
 by_contra hn; push Not at hn; exact bg5_m hβ M R hR hn Y hM ⟨hc, ha⟩
/-- General central-commutator obstruction in both `Rep_C(G)` and `Z(Vec_G)`: if `beta` is a
normalized sign cocycle on a finite group `G` and `c in Z(G) cap [G, G]` satisfies `beta(c, *) =
beta(*, c)`, `c^k = 1` for even `k`, and `prod_{j < k} beta(c, c^j) = -1`, then `[beta]` has
exact order `2` in `H^2(G, C^*)` and no Morita representative of `[End_C(R)]` in `Rep_C(G)` is
simultaneously connected and antiautomorphic; if moreover `[G, G] <= <c>`, the same obstruction
(for both `Y^{op}` and `Y^{revOp}`, with sharp lower bound `2 <= Y.unitMultiplicity`) holds in
`Z(Vec_G)`. -/
theorem central_commutator_obstruction (G : Type) [Group G] [Fintype G]
    (β : G → G → ℂ) (hβ : IsSignCocycle β) (c : G) (k : ℕ) (hk : Even k)
    (hcent : ∀ g : G, c * g = g * c) (hβc : ∀ g : G, β c g = β g c)
    (hcomm : ∃ x y : G, x * y * x⁻¹ * y⁻¹ = c) (hpow : c ^ k = 1)
    (hprod : (∏ j ∈ Finset.range k, β c (c ^ j)) = -1) :
    ¬ IsCoboundary β ∧
    (∀ R : ProjRep G β, R.IsIrreducible → ¬ R.IsTwistedSelfDual) ∧
    (∃ M : RepModel G, ∀ (R : ProjRep G β) (hR : R.IsNonzero),
      (M.endAlg hβ.1 R hR).HasMoritaOrderTwo ∧
      ∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y →
        ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
    ((∀ x y : G, ∃ m : ℕ, x * y * x⁻¹ * y⁻¹ = c ^ m) →
      ∃ D : DrinfeldCenterModel G, ∀ (R : ProjRep G β) (hR : R.IsNonzero),
        (D.gradeOneEndAlg hβ.1 R hR).HasMoritaOrderTwo ∧
        (∀ Y : AlgObj D.cat, MoritaEquiv (D.gradeOneEndAlg hβ.1 R hR) Y →
          ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
        (∀ Y : AlgObj D.cat, MoritaEquiv (D.gradeOneEndAlg hβ.1 R hR) Y →
          (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity)) := by
 rcases ccPrObs hβ c k hk hcent hβc hcomm hpow hprod with ⟨hn, hnc⟩
 refine ⟨hnc, hn, ⟨mkRep G, fun R hR =>
  ⟨g1Ord2 (bg5_f hβ) hnc true R hR, bg5_m hβ (mkRep G) R hR hn⟩⟩,
  fun hder => ⟨mkDrin G, fun R hR =>
   let q := ccDrinObs hβ c k hk hcent hβc hcomm hpow hprod hder R hR
   ⟨g1Ord2 (bg5_f hβ) hnc false R hR,
    fun Y hM ⟨hc', ha⟩ => ha.elim ((q Y hM).1 hc').1 ((q Y hM).1 hc').2,
    fun Y hM => (q Y hM).2⟩⟩⟩
/-- Complete infinite Heisenberg parity dichotomy for `K(k) = HeisenbergQuot k` of order `4 k^3`
across all `k >= 1`: `[beta_k]` always has exact order `2` in `H^2(K(k), C^*)`; for EVERY even `k
>= 2`, the order-`2` Morita class in BOTH `Rep_C(K(k))` and nondegenerate `Z(Vec_{K(k)})` admits
NO connected antiautomorphic (or reverse-antiautomorphic) representative while admitting a
separable antiautomorphic representative of sharp minimum unit multiplicity `2`; whereas for
EVERY odd `k >= 1`, the order-`2` Morita class in BOTH `Rep_C(K(k))` and `Z(Vec_{K(k)})` IS
represented by a `4`-dimensional connected separable Azumaya algebra isomorphic to both `X^{op}`
and `X^{revOp}` coming from a `2`-dimensional real-orthogonal (`chi = 1, eps = +1`) Pauli
representation. -/
theorem heisenberg_family_parity_dichotomy (k : ℕ) (hk : 1 ≤ k) :
    have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
    ∃ (_ : Group (HeisenbergQuot k)) (_ : Fintype (HeisenbergQuot k)),
      (∀ p q : HeisenbergQuot k, p * q = HeisenbergQuot.mulOp p q) ∧
      Fintype.card (HeisenbergQuot k) = 4 * k ^ 3 ∧
      IsSignCocycle (heisenbergSignCocycle k) ∧
      ¬ IsCoboundary (heisenbergSignCocycle k) ∧
      (Even k →
        ∃ (hβk : IsNormTwoCocycle (heisenbergSignCocycle k))
          (M : RepModel (HeisenbergQuot k)) (D : DrinfeldCenterModel (HeisenbergQuot k))
          (R : ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k)) (hR : R.IsNonzero),
          Module.finrank ℂ R.V = 2 * k ∧ R.IsIrreducible ∧
          let Xr := M.endAlg hβk R hR
          let Xd := D.gradeOneEndAlg hβk R hR
          Xr.IsConnected ∧ Xr.HasMoritaOrderTwo ∧
          (∀ Y : AlgObj M.cat, MoritaEquiv Xr Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
          (∃ Zr : AlgObj M.cat, MoritaEquiv Xr Zr ∧ Zr.IsSeparable ∧ Zr.IsAntiautomorphic ∧
            Zr.unitMultiplicity = 2) ∧
          ¬ D.cat.IsSymmetric ∧ Xd.IsConnected ∧ Xd.HasMoritaOrderTwo ∧
          (∀ Y : AlgObj D.cat, MoritaEquiv Xd Y →
            ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
          (∃ Zd : AlgObj D.cat, MoritaEquiv Xd Zd ∧ Zd.IsSeparable ∧
            Zd.IsAntiautomorphic ∧ Zd.IsRevAntiautomorphic ∧ Zd.unitMultiplicity = 2) ∧
          (∀ Y : AlgObj D.cat, MoritaEquiv Xd Y →
            (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity)) ∧
      (Odd k →
        ∃ (hβk : IsNormTwoCocycle (heisenbergSignCocycle k))
          (M : RepModel (HeisenbergQuot k)) (D : DrinfeldCenterModel (HeisenbergQuot k))
          (R : ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k)) (hR : R.IsNonzero),
          Module.finrank ℂ R.V = 2 ∧ R.IsIrreducible ∧ R.HasSignedTwistedForm ∧
          let Xr := M.endAlg hβk R hR
          let Xd := D.gradeOneEndAlg hβk R hR
          Xr.IsConnected ∧ Xr.IsSeparable ∧ Xr.IsAzumaya ∧ Xr.HasMoritaOrderTwo ∧
          Xr.IsAntiautomorphic ∧
          Xd.IsConnected ∧ Xd.IsSeparable ∧ Xd.IsAzumaya ∧ Xd.HasMoritaOrderTwo ∧
          Xd.IsAntiautomorphic ∧ Xd.IsRevAntiautomorphic) := by
 classical
 let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩; have hβ := heisSign k
 rcases heisCGen k with ⟨hc, hβc, hcm, _, hck, hpr, hd⟩
 have hnc : ¬ IsCoboundary (heisenbergSignCocycle k) := by
  rcases Nat.even_or_odd k with hev | hod
  · exact (ccPrObs hβ _ k hev hc hβc hcm hck (hpr (by rcases hev with ⟨m, rfl⟩; omega))).2
  · exact (oddProps k hod).2.2.1
 refine ⟨inferInstance, inferInstance, fun _ _ => rfl, heisCard k, hβ, hnc,
  fun hev => ?_, fun hod => ?_⟩
 · have hk2 : 2 ≤ k := by rcases hev with ⟨m, rfl⟩; omega
   have hn := (ccPrObs hβ _ k hev hc hβc hcm hck (hpr hk2)).1
   let R := schrRep k false; have hR := schrIrr k false; let M := mkRep (HeisenbergQuot k)
   let D := mkDrin (HeisenbergQuot k)
   have q := ccDrinObs hβ _ k hev hc hβc hcm hck (hpr hk2) hd R hR.1
   rcases schrPair k hk2 true with ⟨p1, _, s1, a1, _, m1⟩
   rcases schrPair k hk2 false with ⟨p2, _, s2, a2, r2, m2⟩
   exact ⟨hβ.1, M, D, R, hR.1, schrDim k false, hR,
    (M.endAlg_dict hβ R hR.1).1.2 hR, g1Ord2 (bg5_f hβ) hnc true R hR.1,
    bg5_m hβ M R hR.1 hn, ⟨M.endAlg hβ.1 _ p1, M.endAlg_morita hβ.1 R _ hR.1 p1, s1, a1, m1⟩,
    ydNotSym ⟨HeisenbergQuot.centralGen _, fun z => (by norm_num : (1 : ℂ) ≠ -1) (by
     have q := hpr (by omega); rw [z] at q
     simp only [one_pow, (hβ.1.2.1 1).1, Finset.prod_const_one] at q; exact q)⟩, (gEndUmc hβ.1 false
      (prToGr R) Bool.noConfusion hR.1).1.2
     ⟨hR.1, fun W h _ => hR.2 W h⟩, g1Ord2 (bg5_f hβ) hnc false R hR.1,
    fun Y hM ⟨hc', ha⟩ => ha.elim ((q Y hM).1 hc').1 ((q Y hM).1 hc').2,
    ⟨D.gradeOneEndAlg hβ.1 _ p2, ⟨g1MEq hβ.1 false R _ hR.1 p2⟩, s2, a2, r2, m2⟩,
    fun Y hM => (q Y hM).2⟩
 · rcases oddProps k hod with ⟨hd2, hR, _, ht, Φ, hnd, hsy, hinv⟩; let R := oddPauli k hod
   let M := mkRep (HeisenbergQuot k); let D := mkDrin (HeisenbergQuot k)
   have hsf : R.HasSignedTwistedForm :=
    ⟨1, 1, Φ, Or.inl rfl, hnd, fun v w => by simpa using hsy v w,
     fun g v w => by simpa using hinv g v w⟩
   exact ⟨hβ.1, M, D, R, hR.1, hd2, hR, hsf,
    (M.endAlg_dict hβ R hR.1).1.2 hR, (M.endAlg_sep_azumaya hβ.1 R hR.1).1,
    (M.endAlg_sep_azumaya hβ.1 R hR.1).2, g1Ord2 (bg5_f hβ) hnc true R hR.1,
    ((M.endAlg_dict hβ R hR.1).2 hR).2 ht,
    (gEndUmc hβ.1 false (prToGr R) Bool.noConfusion hR.1).1.2 ⟨hR.1, fun W h _ => hR.2 W h⟩,
    (D.endAlg_sep_azumaya hβ.1 R hR.1).1, (D.endAlg_sep_azumaya hβ.1 R hR.1).2,
    g1Ord2 (bg5_f hβ) hnc false R hR.1, (g1AaTsd hβ false R hR.1 ht).1, (g1AaTsd hβ false R hR.1
     ht).2⟩
/-- Sharp minimum group order `|G| = 32` for `Rep_C(G)` matrix Azumaya obstructions: (1) for
every finite group `G` and sign cocycle `beta`, every `beta`-projective representation of
dimension `1` or `2` is automatically twisted self-dual; (2) for every finite group `G` with `4
not | |G|`, `H^2(G, C^*)[2] = 1`; (3) for every finite group `G` of order `|G| < 32` and every
two-torsion cocycle `beta in Z^2(G, C^*)` (`[beta]^2 = 1`), the Morita class `[End_C(R)]` in
`Rep_C(G)` ALWAYS admits a connected, separable, Azumaya representative isomorphic to its braided
opposite, whereas at `|K32| = 32` it fails. -/
theorem sharp_order_32_minimality :
    (∀ (G : Type) [Group G] (β : G → G → ℂ), IsSignCocycle β →
      ∀ R : ProjRep G β, R.IsNonzero → Module.finrank ℂ R.V ≤ 2 → R.IsTwistedSelfDual) ∧
    (∀ (G : Type) [Group G] [Fintype G], ¬ (4 ∣ Fintype.card G) →
      ∀ β : G → G → ℂ, IsTwoTorsionCocycle β → IsCoboundary β) ∧
    (∀ (G : Type) [Group G] [Fintype G], Fintype.card G < 32 →
      ∃ M : RepModel G, ∀ (β : G → G → ℂ) (hβ : IsTwoTorsionCocycle β)
        (R : ProjRep G β) (hR : R.IsNonzero),
        ∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
          Y.IsConnected ∧ Y.IsSeparable ∧ Y.IsAzumaya ∧ Y.IsAntiautomorphic) ∧
    (∃ (iG : Group K32) (iF : Fintype K32)
      (hβ2 : @IsTwoTorsionCocycle K32 iG (heisenbergSignCocycle 2))
      (M : @RepModel K32 iG iF) (R : @ProjRep K32 iG (heisenbergSignCocycle 2))
      (hR : R.IsNonzero),
      @Fintype.card K32 iF = 32 ∧ (M.endAlg hβ2.1 R hR).HasMoritaOrderTwo ∧
      ∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ2.1 R hR) Y →
        ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) := by
 refine ⟨fun _ _ _ => bg5_I, fun _ _ _ => bg5_C, fun G _ _ hlt => ⟨mkRep G, fun β hβ R hR => ?_⟩,
  ?_⟩
 · rcases bg5_z hβ with ⟨β', s, hβ', hs0, hs1, hr⟩
   rcases bg5_R hlt hβ' with ⟨S', hSi, hSt⟩; let S := bg5_g hs0 hs1 hr S'
   let M := mkRep G; let e := bg5_v hβ.1 hβ'.1 hs0 hs1 hr true S'
   exact ⟨M.endAlg hβ.1 S hSi.1, M.endAlg_morita hβ.1 R S hR hSi.1,
    (bg5_k e).trans ((M.endAlg_dict hβ' S' hSi.1).1.2 hSi), (M.endAlg_sep_azumaya hβ.1 S hSi.1).1,
    (M.endAlg_sep_azumaya hβ.1 S hSi.1).2, bg5_y e.symm (((M.endAlg_dict hβ' S' hSi.1).2 hSi).2
     hSt)⟩
 · have hβ := heisSign 2; let R := schrRep 2 false; have hR := schrIrr 2 false
   rcases heisCGen 2 with ⟨hc, hβc, hcm, _, hck, hpr, _⟩
   rcases ccPrObs hβ _ 2 ⟨1, rfl⟩ hc hβc hcm hck (hpr (by norm_num)) with ⟨hn, hnc⟩
   exact ⟨inferInstance, inferInstance, bg5_f hβ, mkRep K32, R, hR.1, k32Props.1,
    g1Ord2 (bg5_f hβ) hnc true R hR.1, bg5_m hβ (mkRep K32) R hR.1 hn⟩
/-- Three complementary automatic-antiautomorphicity regimes showing why a nonabelian non-pointed
ambient category is forced: (1) for EVERY finite abelian group `A` and EVERY two-torsion cocycle
`beta in Z^2(A, C^*)`, EVERY connected representative of `[End_C(R)]` in `Rep_C(A)` is
automatically isomorphic to its opposite; (2) in any nondegenerate pointed braided fusion
category `Vec_A^{(1, c)}`, every pointed connected algebra `P` inducing an involutive
Davydov-Nikshych reflection is automatically gauge-antiautomorphic and preserves `q(a) = c(a,
a)`; (3) in the symmetric super-Tannakian category `sVec_C` (of rank `2`, with odd invertible
`pi` satisfying `c_{pi,pi} = -id`), the nontrivial order-`2` Morita class `[Cliff_1]` is
represented by a connected, separable, Azumaya algebra isomorphic to both `Cliff_1^{op}` and
`Cliff_1^{revOp}`. -/
theorem automatic_antiautomorphicity_regimes :
    (∀ (A : Type) [CommGroup A] [Fintype A],
      ∃ M : RepModel A, ∀ (β : A → A → ℂ) (hβ : IsTwoTorsionCocycle β)
        (R : ProjRep A β) (hR : R.IsNonzero),
        (∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
          Y.IsConnected ∧ Y.IsSeparable ∧ Y.IsAzumaya ∧ Y.IsAntiautomorphic) ∧
        (∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y →
          Y.IsConnected → Y.IsAntiautomorphic)) ∧
    (∀ (A : Type) [CommGroup A] [Fintype A] (P : PointedConnectedAlg A),
      P.InducesOrderTwoReflection →
      P.IsGaugeAntiautomorphic ∧
      ∃ f : A → P.support,
        (∀ (a : A) (k : P.support),
          P.skewPairing (f a) k = (P.braidChar a k.1 * P.braidChar k.1 a)⁻¹) ∧
        (∀ a : A, a * (f a).1 * (f (a * (f a).1)).1 = a) ∧
        (∀ a : A, P.braidChar (a * (f a).1) (a * (f a).1) = P.braidChar a a)) ∧
    (∃ (S : BraidedFusionCat) (C : AlgObj S),
      S.IsSymmetric ∧ S.rank = 2 ∧
      (∃ π : S.Obj, Nonempty (S.Iso (S.tensor π π) S.unit) ∧
        S.braid π π = -S.id (S.tensor π π)) ∧
      C.IsSeparable ∧ C.IsAzumaya ∧ C.HasMoritaOrderTwo ∧ C.IsConnected ∧
      C.IsAntiautomorphic ∧ C.IsRevAntiautomorphic) := by
 refine ⟨fun A _ _ => ⟨mkRep A, fun β hβ R hR => ?_⟩, fun _ _ _ => bg5_N, bg5_S⟩
 rcases bg5_z hβ with ⟨β', s, hβ', hs0, hs1, hr⟩; let M := mkRep A
 have hall : ∀ Y, MoritaEquiv (M.endAlg hβ.1 R hR) Y → Y.IsConnected → Y.IsAntiautomorphic :=
  fun Y hM hc => by
   rcases M.endAlg_classify hβ.1 R hR Y hM with ⟨S, hS, ⟨α⟩⟩
   let S' := bg5_M hs0 hs1 hr S
   let γ := α.trans (bg5_v hβ'.1 hβ.1 (fun g => inv_ne_zero (hs0 g))
    (by rw [hs1, inv_one]) (bg5_u hs0 hr) true S).symm
   have hi := (M.endAlg_dict hβ' S' hS).1.1 ((bg5_k γ).symm.trans hc)
   exact bg5_y γ.symm (((M.endAlg_dict hβ' S' hS).2 hi).2 (bg5_D hβ' S' hi))
 rcases bg5_E hβ'.1 with ⟨S', hSi⟩; let S := bg5_g hs0 hs1 hr S'
 have hc : (M.endAlg hβ.1 S hSi.1).IsConnected :=
  (bg5_k (bg5_v hβ.1 hβ'.1 hs0 hs1 hr true S')).trans ((M.endAlg_dict hβ' S' hSi.1).1.2 hSi)
 exact ⟨⟨M.endAlg hβ.1 S hSi.1, M.endAlg_morita hβ.1 R S hR hSi.1, hc,
  (M.endAlg_sep_azumaya hβ.1 S hSi.1).1, (M.endAlg_sep_azumaya hβ.1 S hSi.1).2,
  hall _ (M.endAlg_morita hβ.1 R S hR hSi.1) hc⟩, hall⟩

end Mathoverflow382559

section
open OMA.S_mo_382559

theorem OMA.solution : type_of% @OMA.S_mo_382559.main := by
  rcases Mathoverflow382559.mathoverflow_382559 with ⟨B₀, X₀, _, _, _, hs, _, ho, hn, _, _⟩
  let B : BraidedFusionCat :=
  ⟨B₀.1, B₀.2, B₀.3, B₀.4, B₀.5, B₀.6, B₀.7, B₀.8, B₀.9, B₀.10, B₀.11, B₀.12, B₀.13, B₀.14, B₀.15,
  B₀.16, B₀.17, B₀.18, B₀.19, B₀.20, B₀.21, B₀.22, B₀.23, B₀.24, B₀.25, B₀.26, B₀.27, B₀.28,
  B₀.29, B₀.30, B₀.31, B₀.32, B₀.33, B₀.34, B₀.35, B₀.36, B₀.37, B₀.38, B₀.39, B₀.40, B₀.41,
  B₀.42, B₀.43, B₀.44, B₀.45, B₀.46, B₀.47, B₀.48, B₀.49, B₀.50, B₀.51, B₀.52, B₀.53, B₀.54,
  B₀.55, B₀.56, B₀.57, B₀.58, B₀.59, B₀.60, B₀.61, B₀.62, B₀.63, B₀.64, B₀.65, B₀.66, B₀.67,
  B₀.68, B₀.69, B₀.70, B₀.71, B₀.72, B₀.73, B₀.74, B₀.75, B₀.76, B₀.77⟩
  let tA : Mathoverflow382559.AlgObj B₀ → AlgObj B := fun A => ⟨A.1, A.2, A.3, A.4, A.5, A.6⟩
  let fA : AlgObj B → Mathoverflow382559.AlgObj B₀ := fun A => ⟨A.1, A.2, A.3, A.4, A.5, A.6⟩
  let m1 : ∀ {Z : Mathoverflow382559.AlgObj B₀}, Mathoverflow382559.RightMod Z → RightMod (tA Z) :=
    fun M => ⟨M.1, M.2, M.3, M.4⟩
  let m0 : ∀ {Z : Mathoverflow382559.AlgObj B₀}, RightMod (tA Z) → Mathoverflow382559.RightMod Z :=
    fun M => ⟨M.1, M.2, M.3, M.4⟩
  let h1 : ∀ {Z} {M N : Mathoverflow382559.RightMod Z},
    Mathoverflow382559.RightModHom M N → RightModHom (m1 M) (m1 N) := fun f => ⟨f.1, f.2⟩
  let h0 : ∀ {Z} {M N : RightMod (tA Z)},
    RightModHom M N → Mathoverflow382559.RightModHom (m0 M) (m0 N) := fun f => ⟨f.1, f.2⟩
  let d1 : ∀ {Z V} {M : Mathoverflow382559.RightMod Z},
    Mathoverflow382559.LeftTensorData V M → LeftTensorData V (m1 M) :=
    fun d => ⟨m1 d.1, ⟨d.2.1, d.2.2, d.2.3, d.2.4⟩, d.3⟩
  let d0 : ∀ {Z V} {M : RightMod (tA Z)},
    LeftTensorData V M → Mathoverflow382559.LeftTensorData V (m0 M) :=
    fun d => ⟨m0 d.1, ⟨d.2.1, d.2.2, d.2.3, d.2.4⟩, d.3⟩
  let i1 : ∀ {Z} {M N : Mathoverflow382559.RightMod Z},
    Mathoverflow382559.RightModIso M N → RightModIso (m1 M) (m1 N) :=
    fun u => ⟨h1 u.1, h1 u.2, u.3, u.4⟩
  let i0 : ∀ {Z} {M N : RightMod (tA Z)},
    RightModIso M N → Mathoverflow382559.RightModIso (m0 M) (m0 N) :=
    fun u => ⟨h0 u.1, h0 u.2, u.3, u.4⟩
  have k1 : ∀ {Z : Mathoverflow382559.AlgObj B₀} {P Q : RightMod (tA Z)} {a b : RightModHom P Q}
    {x y : Mathoverflow382559.RightModHom (m0 P) (m0 Q)}, x = y → a.1 = x.1 → b.1 = y.1 → a = b :=
    fun {_ _ _ a b _ _} e p q => by
      subst e; have h : a.1 = b.1 := p.trans q.symm; cases a; cases b; cases h; rfl
  have k0 : ∀ {Z : Mathoverflow382559.AlgObj B₀} {P Q : Mathoverflow382559.RightMod Z}
    {a b : Mathoverflow382559.RightModHom P Q} {x y : RightModHom (m1 P) (m1 Q)},
    x = y → a.1 = x.1 → b.1 = y.1 → a = b :=
    fun {_ _ _ a b _ _} e p q => by
      subst e; have h : a.1 = b.1 := p.trans q.symm; cases a; cases b; cases h; rfl
  have hM (A C : Mathoverflow382559.AlgObj B₀) :
      Mathoverflow382559.MoritaEquiv A C ↔ MoritaEquiv (tA A) (tA C) :=
    ⟨fun ⟨F⟩ => ⟨⟨fun M => m1 (F.1 (m0 M)), fun N => m1 (F.2 (m0 N)),
      fun f => h1 (F.3 (h0 f)), fun g => h1 (F.4 (h0 g)),
      fun M => k1 (F.5 (m0 M)) rfl rfl, fun f g => k1 (F.6 (h0 f) (h0 g)) rfl rfl,
      fun f g => k1 (F.7 (h0 f) (h0 g)) rfl rfl, fun c f => k1 (F.8 c (h0 f)) rfl rfl,
      fun N => k1 (F.9 (m0 N)) rfl rfl, fun f g => k1 (F.10 (h0 f) (h0 g)) rfl rfl,
      fun f g => k1 (F.11 (h0 f) (h0 g)) rfl rfl, fun c f => k1 (F.12 c (h0 f)) rfl rfl,
      fun M => i1 (F.13 (m0 M)), fun f => k1 (F.14 (h0 f)) rfl rfl,
      fun N => i1 (F.15 (m0 N)), fun g => k1 (F.16 (h0 g)) rfl rfl,
      fun a c => i1 (F.17 (d0 a) (d0 c)),
      fun a b c d f g p q u v =>
        k1 (F.18 (d0 a) (d0 b) (d0 c) (d0 d) f (h0 g) (h0 p) (h0 q) u v) rfl rfl,
      fun q1 q2 q3 q4 q5 q6 q7 a c s u v w => k1 (F.19 (d0 q1) (d0 q2) (d0 q3) (d0 q4) (d0 q5)
        (d0 q6) (d0 q7) (h0 a) (h0 c) (h0 s) u v w) rfl rfl,
      fun a c p q u v => k1 (F.20 (d0 a) (d0 c) (h0 p) (h0 q) u v) rfl rfl⟩⟩,
    fun ⟨F⟩ => ⟨⟨fun M => m0 (F.1 (m1 M)), fun N => m0 (F.2 (m1 N)),
      fun f => h0 (F.3 (h1 f)), fun g => h0 (F.4 (h1 g)),
      fun M => k0 (F.5 (m1 M)) rfl rfl, fun f g => k0 (F.6 (h1 f) (h1 g)) rfl rfl,
      fun f g => k0 (F.7 (h1 f) (h1 g)) rfl rfl, fun c f => k0 (F.8 c (h1 f)) rfl rfl,
      fun N => k0 (F.9 (m1 N)) rfl rfl, fun f g => k0 (F.10 (h1 f) (h1 g)) rfl rfl,
      fun f g => k0 (F.11 (h1 f) (h1 g)) rfl rfl, fun c f => k0 (F.12 c (h1 f)) rfl rfl,
      fun M => i0 (F.13 (m1 M)), fun f => k0 (F.14 (h1 f)) rfl rfl,
      fun N => i0 (F.15 (m1 N)), fun g => k0 (F.16 (h1 g)) rfl rfl,
      fun a c => i0 (F.17 (d1 a) (d1 c)),
      fun a b c d f g p q u v =>
        k0 (F.18 (d1 a) (d1 b) (d1 c) (d1 d) f (h1 g) (h1 p) (h1 q) u v) rfl rfl,
      fun q1 q2 q3 q4 q5 q6 q7 a c s u v w => k0 (F.19 (d1 q1) (d1 q2) (d1 q3) (d1 q4) (d1 q5)
        (d1 q6) (d1 q7) (h1 a) (h1 c) (h1 s) u v w) rfl rfl,
      fun a c p q u v => k0 (F.20 (d1 a) (d1 c) (h1 p) (h1 q) u v) rfl rfl⟩⟩⟩
  exact ⟨B, tA X₀, hs,
    ⟨let ⟨T, U, ⟨eT, a, b⟩, ⟨eU, c, d⟩, h⟩ := ho.1;
      ⟨tA T, tA U, ⟨⟨eT.1, eT.2, eT.3, eT.4⟩, a, b⟩, ⟨⟨eU.1, eU.2, eU.3, eU.4⟩, c, d⟩,
        (hM T U).1 h⟩,
      fun U ⟨eU, c, d⟩ h => ho.2 (fA U) ⟨⟨eU.1, eU.2, eU.3, eU.4⟩, c, d⟩ ((hM X₀ (fA U)).2 h)⟩,
    fun Y h ⟨hc, Z, ⟨e, a, b⟩, ⟨α⟩⟩ => hn (fA Y) ((hM X₀ (fA Y)).2 h)
      ⟨hc, fA Z, ⟨⟨e.1, e.2, e.3, e.4⟩, a, b⟩, ⟨⟨⟨α.1.1, α.1.2, α.1.3, α.1.4⟩, α.2, α.3⟩⟩⟩⟩

end
