import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 426104: The generators of twisted homogeneous coordinate rings

Source: https://mathoverflow.net/questions/426104
Author: YkMz

Let `X` be a projective scheme over an algebraically closed field `k` of characteristic `0`,
let `σ` be an automorphism of `X` over `k`, and let `L` be an invertible sheaf on `X` that is
`σ`-ample in the sense of Artin and Van den Bergh. Let
`B = B(X, σ, L) = ⨁_{n ≥ 0} H^0(X, L ⊗ σ^* L ⊗ ⋯ ⊗ (σ^{n-1})^* L)` be the twisted homogeneous
coordinate ring with twisted multiplication `a · b = a ⊗ (σ^m)^*(b)` for `a ∈ B_m` and `b ∈ B_n`.
Is `B` necessarily generated in degree `1`?
-/

namespace OMA.S_mo_426104

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

/-- Projective `n`-space `ℙ^n_k = Proj k[T_0, ..., T_n]` over a field `k`. -/
noncomputable def projectiveSpace (k : Type) [Field k] (n : ℕ) : Scheme.{0} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

/-- The canonical structure morphism `ℙ^n_k ⟶ Spec k`. -/
noncomputable def projectiveSpaceToSpec (k : Type) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

/-- A `k`-scheme `(X, f)` is projective over `k` if it admits a closed immersion into `ℙ^n_k`
over `Spec k` for some `n : ℕ`. -/
def IsProjectiveOver (k : Type) [Field k] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ projectiveSpace k n),
    IsClosedImmersion ι ∧ ι ≫ projectiveSpaceToSpec k n = f

/-- An `𝒪_X`-module `L` is an invertible sheaf if it is locally isomorphic to `𝒪_X`. -/
def IsInvertibleSheaf {X : Scheme.{0}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- A sheaf of `𝒪_X`-modules on a Noetherian scheme `X` is coherent if it is quasi-coherent and
of finite type. -/
def IsCoherentModule {X : Scheme.{0}} (F : X.Modules) : Prop :=
  SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F

/-- Tensor product `M ⊗_{𝒪_X} N` of sheaves of `𝒪_X`-modules, formed by sheafifying the presheaf
tensor product. -/
noncomputable def moduleTensor {X : Scheme.{0}} (M N : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (@tensorObj (PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) _ _ M.val N.val)

/-- Functoriality of `moduleTensor` on morphisms of `𝒪_X`-modules. -/
noncomputable def moduleTensorHom {X : Scheme.{0}} {M₁ M₂ N₁ N₂ : X.Modules}
    (α : M₁ ⟶ M₂) (β : N₁ ⟶ N₂) : moduleTensor M₁ N₁ ⟶ moduleTensor M₂ N₂ :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (@tensorHom (PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) _ _
      M₁.val M₂.val N₁.val N₂.val α.val β.val)

/-- The `n`-th iterate `σ^n : X ⟶ X` of a scheme automorphism `σ : X ≅ X`. -/
def sigmaPow {X : Scheme.{0}} (σ : X ≅ X) : ℕ → (X ≅ X)
  | 0 => Iso.refl X
  | n + 1 => sigmaPow σ n ≪≫ σ

/-- The twisted tensor powers `L_0 = 𝒪_X` and `L_{n+1} = L_n ⊗_{𝒪_X} (σ^n)^* L` defining the
graded pieces `B_n = H^0(X, L_n)` of `B(X, σ, L)`. -/
noncomputable def twistedPow {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules) : ℕ → X.Modules
  | 0 => SheafOfModules.unit X.ringCatSheaf
  | n + 1 =>
    moduleTensor (twistedPow σ L n) ((Scheme.Modules.pullback (sigmaPow σ n).hom).obj L)

/-- Artin-Van den Bergh `σ`-ampleness (equivalent to left `σ`-ampleness on any projective scheme
over an algebraically closed field by Keeler): for every coherent `𝒪_X`-module `F`,
`H^q(X, F ⊗_{𝒪_X} L_m) = 0` for all `q > 0` and all sufficiently large `m`. -/
def IsSigmaAmple {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules) : Prop :=
  ∀ F : X.Modules, IsCoherentModule F →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Sheaf.H.{0}
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          (moduleTensor F (twistedPow σ L m))) q)

/-- The canonical morphism `𝒪_X ⟶ 𝒪_X ⊗_{𝒪_X} 𝒪_X` inducing `1 ↦ 1 ⊗ 1`. -/
noncomputable def unitToUnitTensor (X : Scheme.{0}) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      moduleTensor (SheafOfModules.unit X.ringCatSheaf)
        (SheafOfModules.unit X.ringCatSheaf) :=
  (asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
      (SheafOfModules.unit X.ringCatSheaf))).inv ≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (@leftUnitor (PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) _ _
        (SheafOfModules.unit X.ringCatSheaf).val).inv

/-- Pullback `g^*(s) : 𝒪_X ⟶ g^* M` of a global section `s : 𝒪_X ⟶ M` along an automorphism
`g : X ≅ X`. -/
noncomputable def pullbackSection {X : Scheme.{0}} (g : X ≅ X) {M : X.Modules}
    (s : SheafOfModules.unit X.ringCatSheaf ⟶ M) :
    SheafOfModules.unit X.ringCatSheaf ⟶ (Scheme.Modules.pullback g.hom).obj M :=
  (Scheme.Modules.pullbackId X).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫
    (Scheme.Modules.pullbackCongr g.hom_inv_id.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp g.hom g.inv).inv.app _ ≫
    (Scheme.Modules.pullback g.hom).map
      (((Scheme.Modules.pullbackPushforwardAdjunction g.inv).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit g.inv.toRingCatSheafHom) ≫ s)

/-- Right multiplication `a · b = a ⊗ (σ^m)^*(b) ∈ B_{m+1}` of `a ∈ B_m` by `b ∈ B_1`. -/
noncomputable def twistedMulDegOne {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules) {m : ℕ}
    (a : SheafOfModules.unit X.ringCatSheaf ⟶ twistedPow σ L m)
    (b : SheafOfModules.unit X.ringCatSheaf ⟶ L) :
    SheafOfModules.unit X.ringCatSheaf ⟶ twistedPow σ L (m + 1) :=
  unitToUnitTensor X ≫ moduleTensorHom a (pullbackSection (sigmaPow σ m) b)

/-- The twisted product `s_0 · s_1 · ⋯ · s_{n-1} : 𝒪_X ⟶ L_n` of `n` degree-`1` global sections
`s_0, ..., s_{n-1} : 𝒪_X ⟶ L` in `B(X, σ, L)`. -/
noncomputable def twistedDegOneProd {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules) :
    (n : ℕ) → (Fin n → (SheafOfModules.unit X.ringCatSheaf ⟶ L)) →
      (SheafOfModules.unit X.ringCatSheaf ⟶ twistedPow σ L n)
  | 0, _ => 𝟙 (SheafOfModules.unit X.ringCatSheaf)
  | n + 1, s =>
    twistedMulDegOne σ L (twistedDegOneProd σ L n (Fin.init s)) (s (Fin.last n))

/-- Evaluation of `twistedDegOneProd σ L n s` as a global section in `B_n = Γ(L_n, ⊤)`. -/
noncomputable def twistedDegOneProdSection {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules)
    (n : ℕ) (s : Fin n → (SheafOfModules.unit X.ringCatSheaf ⟶ L)) :
    Γ(twistedPow σ L n, ⊤) :=
  (twistedDegOneProd σ L n s).val.app (op ⊤) (1 : Γ(X, ⊤))

/-- The twisted homogeneous coordinate ring `B(X, σ, L) = ⨁_{n ≥ 0} B_n` is generated in degree
`1` if every positive-degree piece `B_n = H^0(X, L_n)` (`n ≥ 1`) is additively spanned by `n`-fold
twisted products of elements of `B_1 = H^0(X, L)` (since `B_0` scales `s_0 ∈ B_1`, this equals
`B_0`-algebra generation by `B_1`, and agrees with `k`-algebra generation whenever `B_0 = k`). -/
def IsGeneratedInDegreeOne {X : Scheme.{0}} (σ : X ≅ X) (L : X.Modules) : Prop :=
  ∀ n : ℕ, 1 ≤ n → AddSubgroup.closure (Set.range (twistedDegOneProdSection σ L n)) = ⊤

/-- For every projective scheme `X` over an algebraically closed field `k` of characteristic `0`,
every `k`-scheme automorphism `σ` of `X`, and every `σ`-ample invertible sheaf `L` on `X`, is the
twisted homogeneous coordinate ring `B(X, σ, L)` generated in degree `1`? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)),
      IsProjectiveOver k X f →
      ∀ (σ : X ≅ X), σ.hom ≫ f = f →
      ∀ (L : X.Modules), IsInvertibleSheaf L → IsSigmaAmple σ L →
        IsGeneratedInDegreeOne σ L := by
  sorry

end OMA.S_mo_426104
