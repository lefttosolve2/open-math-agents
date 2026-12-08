import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Lifting of equivalence of certain derived categories

Source: https://mathoverflow.net/questions/510324

Given a principal ideal domain `R` with fraction field `K` and two finitely generated `R`-free
`R`-algebras `B` and `C`, write `A-mod` (`FGModuleCat A`) for the category of finitely generated
left `A`-modules and `L_A` (`LatticeCat R A`) for its full additive subcategory of `A`-lattices
(finitely generated left `A`-modules that are free as `R`-modules), equipped with its canonical
Quillen exact structure of short exact sequences of `A`-modules. Because `R` is a PID and `A` is
finitely generated and `R`-free, every kernel of a morphism in `L_A` is again an `A`-lattice, so a
bounded cochain complex in `L_A` is acyclic in the Quillen exact category `L_A` if and only if its
image in `ModuleCat A` is acyclic.

The question asks whether an `R`-linear triangulated equivalence between the bounded derived
categories `D^b(L_B)` and `D^b(L_C)` implies that the two `K`-algebras `K ⊗_R B` and `K ⊗_R C` are
derived equivalent, that is, that `D^b((K ⊗_R B)-mod)` and `D^b((K ⊗_R C)-mod)` are equivalent as
`K`-linear triangulated categories.
-/

namespace OMA.S_mo_510324

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
open scoped TensorProduct ModuleCat.Algebra

universe u

/-- A left `A`-module is an `A`-lattice over `R` if it is finitely generated over `A` and free as
an `R`-module. -/
def isLattice (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    ObjectProperty (ModuleCat.{u} A) :=
  fun M => Module.Finite A M ∧
    Module.Free R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)

instance instIsLatticeClosedIso (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    (isLattice R A).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨hfin, hfree⟩ =>
    ⟨let _ := hfin; Module.Finite.equiv e.toLinearEquiv,
     let _ := hfree
     Module.Free.of_equiv ((ModuleCat.restrictScalars (algebraMap R A)).mapIso e).toLinearEquiv⟩⟩

instance instIsLatticeContainsZero (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    (isLattice R A).ContainsZero :=
  let Z : ModuleCat.{u} A := ModuleCat.of A PUnit.{u + 1}
  let _ : Subsingleton ((ModuleCat.restrictScalars (algebraMap R A)).obj Z) :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  ⟨Z, ModuleCat.isZero_of_subsingleton Z,
    ⟨inferInstance,
     Module.Free.of_subsingleton R ((ModuleCat.restrictScalars (algebraMap R A)).obj Z)⟩⟩

/-- The full additive `R`-linear subcategory `L_A` of `A`-lattices inside `ModuleCat A`. -/
abbrev LatticeCat (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Type (u + 1) :=
  (isLattice R A).FullSubcategory

noncomputable instance instLatticeCatHasBinaryBiproducts (R A : Type u) [CommRing R] [Ring A]
    [Algebra R A] : HasBinaryBiproducts (LatticeCat R A) :=
  ⟨fun X Y => ⟨⟨
    let ⟨hXf, hXfr⟩ := X.property
    let ⟨hYf, hYfr⟩ := Y.property
    let _ := hXf; let _ := hYf; let _ := hXfr; let _ := hYfr
    let P : LatticeCat R A :=
      ⟨ModuleCat.of A (X.obj × Y.obj),
       ⟨inferInstance,
        Module.Free.prod (R := R)
          (M := (ModuleCat.restrictScalars (algebraMap R A)).obj X.obj)
          (N := (ModuleCat.restrictScalars (algebraMap R A)).obj Y.obj)⟩⟩
    let bc : BinaryBicone X Y :=
      { pt := P
        fst := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst A X.obj Y.obj))
        snd := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd A X.obj Y.obj))
        inl := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl A X.obj Y.obj))
        inr := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inr A X.obj Y.obj))
        inl_fst := rfl
        inl_snd := rfl
        inr_fst := rfl
        inr_snd := rfl }
    { bicone := bc
      isBilimit :=
        isBinaryBilimitOfTotal bc
          (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
            (fun z => Prod.ext (add_zero z.1) (zero_add z.2))))) }⟩⟩⟩

/-- The bounded-above objects of `HomotopyCategory V (ComplexShape.up ℤ)`. -/
def homotopyMinus (V : Type*) [Category* V] [Preadditive V] :
    ObjectProperty (HomotopyCategory V (ComplexShape.up ℤ)) :=
  fun X => ∃ (Y : CochainComplex V ℤ) (b : ℤ),
    Y.IsStrictlyLE b ∧
    Nonempty (X ≅ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Y)

instance instHomotopyMinusClosedIso (V : Type*) [Category* V] [Preadditive V] :
    (homotopyMinus V).IsClosedUnderIsomorphisms :=
  ⟨fun e ⟨Y, b, hb, ⟨eY⟩⟩ => ⟨Y, b, hb, ⟨e.symm ≪≫ eY⟩⟩⟩

instance instHomotopyMinusContainsZero (V : Type*) [Category* V] [Preadditive V]
    [HasZeroObject V] : (homotopyMinus V).ContainsZero :=
  let Z : CochainComplex V ℤ := (CochainComplex.singleFunctor V 0).obj 0
  let hZ : IsZero Z := Functor.map_isZero _ (isZero_zero V)
  ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj Z,
    Functor.map_isZero _ hZ,
    Z, 0, (CochainComplex.isStrictlyLE_iff Z 0).2 (fun i _ =>
      (HomologicalComplex.eval V (ComplexShape.up ℤ) i).map_isZero hZ),
    ⟨Iso.refl _⟩⟩

instance instHomotopyMinusShift (V : Type*) [Category* V] [Preadditive V] [HasZeroObject V] :
    (homotopyMinus V).IsStableUnderShift ℤ :=
  ⟨fun a => ⟨fun _ ⟨Y, b, hb, ⟨eY⟩⟩ =>
    let q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
    let _ := hb
    ⟨Y⟦a⟧, b - a,
      (CochainComplex.isStrictlyLE_iff (Y⟦a⟧) (b - a)).2 (fun i hi =>
        Y.isZero_of_isStrictlyLE b (i + a) (sub_lt_iff_lt_add.1 hi)),
      ⟨(shiftFunctor _ a).mapIso eY ≪≫ (q.commShiftIso a).symm.app Y⟩⟩⟩⟩

instance instHomotopyMinusClosed₃ (V : Type*) [Category* V] [Preadditive V] [HasZeroObject V]
    [HasBinaryBiproducts V] : (homotopyMinus V).IsTriangulatedClosed₃ :=
  ObjectProperty.IsTriangulatedClosed₃.mk' (fun T hT ⟨Y₁, b₁, hb₁, ⟨e₁⟩⟩ ⟨Y₂, b₂, hb₂, ⟨e₂⟩⟩ =>
    let q := HomotopyCategory.quotient V (ComplexShape.up ℤ)
    let _ := hb₁; let _ := hb₂
    let f : Y₁ ⟶ Y₂ := Classical.choose (q.map_surjective (e₁.inv ≫ T.mor₁ ≫ e₂.hom))
    have hf : q.map f = e₁.inv ≫ T.mor₁ ≫ e₂.hom :=
      Classical.choose_spec (q.map_surjective (e₁.inv ≫ T.mor₁ ≫ e₂.hom))
    have hcomm : T.mor₁ ≫ e₂.hom = e₁.hom ≫ q.map f :=
      ((Iso.eq_inv_comp e₁).1 hf).symm
    ⟨CochainComplex.mappingCone f, max (b₁ - 1) b₂,
      (CochainComplex.isStrictlyLE_iff _ _).2 (fun i hi =>
        (CochainComplex.mappingCone.isZero_X_iff f i).2
          ⟨Y₁.isZero_of_isStrictlyLE b₁ (i + 1)
            (sub_lt_iff_lt_add.1 (lt_of_le_of_lt (le_max_left _ _) hi)),
           Y₂.isZero_of_isStrictlyLE b₂ i
            (lt_of_le_of_lt (le_max_right _ _) hi)⟩),
      ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f) e₁ e₂ hcomm)⟩⟩)

instance instHomotopyMinusTriangulated (V : Type*) [Category* V] [Preadditive V]
    [HasZeroObject V] [HasBinaryBiproducts V] : (homotopyMinus V).IsTriangulated :=
  { toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃ }

/-- The bounded objects of `HomotopyCategory V (ComplexShape.up ℤ)`. -/
def homotopyBounded (V : Type*) [Category* V] [Preadditive V] :
    ObjectProperty (HomotopyCategory V (ComplexShape.up ℤ)) :=
  HomotopyCategory.plus V ⊓ homotopyMinus V

instance instHomotopyBoundedTriangulated (V : Type*) [Category* V] [Preadditive V]
    [HasZeroObject V] [HasBinaryBiproducts V] : (homotopyBounded V).IsTriangulated :=
  inferInstanceAs (ObjectProperty.IsTriangulated (HomotopyCategory.plus V ⊓ homotopyMinus V))

/-- The bounded homotopy category `K^b(L_A)` of `A`-lattices. -/
abbrev BoundedLatticeHomotopy (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    Type (u + 1) :=
  (homotopyBounded (LatticeCat R A)).FullSubcategory

/-- The exact-acyclic objects of `K^b(L_A)`: bounded complexes in `L_A` whose underlying complexes
in `ModuleCat A` are acyclic (for a PID `R` and finitely generated `R`-free `A`, every kernel is in
`L_A`, so these are precisely the acyclic complexes of the Quillen exact category `L_A`). -/
noncomputable def isAcyclicLattice (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    ObjectProperty (BoundedLatticeHomotopy R A) :=
  (HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)).inverseImage
    ((homotopyBounded (LatticeCat R A)).ι ⋙
      (isLattice R A).ι.mapHomotopyCategory (ComplexShape.up ℤ))

instance instIsAcyclicLatticeTriangulated (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    (isAcyclicLattice R A).IsTriangulated :=
  let _ : (isLattice R A).ι.Additive := {}
  inferInstanceAs (ObjectProperty.IsTriangulated
    ((HomotopyCategory.subcategoryAcyclic (ModuleCat.{u} A)).inverseImage _))

/-- The bounded derived category `D^b(L_A)` of the Quillen exact category `L_A` of `A`-lattices,
constructed as the Verdier quotient of `K^b(L_A)` by `isAcyclicLattice R A`. -/
abbrev BoundedLatticeDerived (R A : Type u) [CommRing R] [Ring A] [Algebra R A] :
    Type (u + 1) :=
  (isAcyclicLattice R A).trW.Localization

/-- Two `R`-linear triangulated categories `D₁` and `D₂` are equivalent as `R`-linear triangulated
categories if there is an equivalence of categories `E : D₁ ≌ D₂` whose functor commutes with
shifts, preserves distinguished triangles, and is `R`-linear. -/
def NonemptyLinearTriangulatedEquiv (R : Type*) [CommRing R]
    (D₁ : Type*) [Category* D₁] [HasZeroObject D₁] [HasShift D₁ ℤ] [Preadditive D₁] [Linear R D₁]
    [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
    (D₂ : Type*) [Category* D₂] [HasZeroObject D₂] [HasShift D₂ ℤ] [Preadditive D₂] [Linear R D₂]
    [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂] : Prop :=
  ∃ (E : D₁ ≌ D₂) (_ : E.functor.CommShift ℤ),
    E.functor.IsTriangulated ∧ E.functor.Linear R

theorem main :
    ∀ (R K B C : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      [Field K] [Algebra R K] [IsFractionRing R K]
      [Ring B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
      [Ring C] [Algebra R C] [Module.Finite R C] [Module.Free R C],
      NonemptyLinearTriangulatedEquiv R
        (BoundedLatticeDerived R B) (BoundedLatticeDerived R C) →
      (let _ : IsNoetherianRing (K ⊗[R] B) := IsNoetherianRing.of_finite K (K ⊗[R] B)
       let _ : IsNoetherianRing (K ⊗[R] C) := IsNoetherianRing.of_finite K (K ⊗[R] C)
       let _ : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] B)) :=
         HasDerivedCategory.standard _
       let _ : HasDerivedCategory.{u + 1} (FGModuleCat.{u} (K ⊗[R] C)) :=
         HasDerivedCategory.standard _
       NonemptyLinearTriangulatedEquiv K
         (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] B)))
         (DerivedCategory.Bounded (FGModuleCat.{u} (K ⊗[R] C)))) := by
  sorry

end OMA.S_mo_510324
