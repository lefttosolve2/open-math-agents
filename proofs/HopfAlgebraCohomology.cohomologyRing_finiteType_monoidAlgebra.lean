import FormalConjectures.Arxiv.«math.0301027».FiniteGenerationOfCohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Ring.Centralizer

-- Copyright 2026 Eonwoo Yoo.
-- Adapted from yooeonwoo/evens-venkov-lean at 66e90da94a6b07c72b3741b8aa45448816694ddb.
-- Licensed under Apache-2.0. https://www.apache.org/licenses/LICENSE-2.0
-- Consolidated and ported to the Lean and Mathlib versions pinned by Formal Conjectures.
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an AS IS BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and limitations.

/-!
# Group algebra cohomology and the Evens–Venkov theorem

The unconditional results cover invertible group orders and all finite cyclic groups. For a
normal subgroup of prime index, the two connecting maps of the inflated cyclic resolution
reduce finite generation to Noetherianity for the quotient permutation module. The Shapiro
isomorphism respects the coefficient action. For Sylow subgroups, restriction is injective.

The theorem `OMA.EV.solution_of_evenCentral_and_norm` deduces the general statement from
centrality of even classes and a monic fixed-coset factorization. Both inputs are proved in the
second half of the file, on signed tensor powers of the standard resolution: the comparison
theorem with an explicit contracting homotopy, the Koszul sign rule for permutations of tensor
factors, and the Evens norm of a cocycle of a subgroup, indexed by the cosets.
-/

/- Invertible group order -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped ModuleCat.Algebra DirectSum

universe u

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Bialgebra k A]

/-- Every endomorphism of the trivial module is scalar multiplication by its value at one. -/
theorem trivialModule_end_eq_smul (f : trivialModuleCat k A ⟶ trivialModuleCat k A) :
    f = ((trivialModuleCatLinearEquiv k A) (f.hom (1 : k))) • 𝟙 (trivialModuleCat k A) := by
  ext x
  change f.hom x = ((trivialModuleCatLinearEquiv k A) (f.hom (1 : k))) • (x : trivialModuleCat k A)
  let e := trivialModuleCatLinearEquiv k A
  let one : trivialModuleCat k A := (1 : k)
  have h₁ : e x • one = x := by
    rw [trivialModuleCat_smul_base]
    exact mul_one (e x)
  have h₂ := (f.hom.restrictScalars k).map_smul (e x) one
  change f.hom (e x • one) = e x • f.hom one at h₂
  rw [h₁] at h₂
  rw [h₂, trivialModuleCat_smul_base, trivialModuleCat_smul_base]
  exact mul_comm (e x) (e (f.hom one))


/-- Scalars fill degree zero of the Yoneda algebra. -/
theorem scalar_extZero_surjective :
    Function.Surjective (fun c : k => Ext.mk₀ (c • 𝟙 (trivialModuleCat k A))) := by
  intro x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  exact ⟨f.hom (1 : k), congrArg Ext.mk₀ (trivialModule_end_eq_smul k A f).symm⟩

/-- With projective trivial coefficients in the first slot, the scalar map fills every degree. -/
theorem cohomologyRing_scalar_surjective_of_projective [Projective (trivialModuleCat k A)] :
    Function.Surjective (algebraMap k (cohomologyRing k A)) := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n x =>
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := scalar_extZero_surjective k A x
      exact ⟨c, cohomologyRing_algebraMap_apply k A c⟩
    | succ n =>
      exact ⟨0, by rw [Ext.eq_zero_of_projective x, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩

/-- Maschke's theorem supplies projectivity for the trivial group-algebra module. -/
theorem projective_trivialModule_of_card_ne_zero (G : Type u) [Group G] [Finite G]
    (hcard : (Nat.card G : k) ≠ 0) : Projective (trivialModuleCat k (MonoidAlgebra k G)) := by
  let : NeZero (Nat.card G : k) := ⟨hcard⟩
  let := Module.projective_of_isSemisimpleRing (MonoidAlgebra k G)
    (trivialModuleCat k (MonoidAlgebra k G))
  infer_instance

/-- The Evens–Venkov conclusion when the group order is nonzero in the coefficient field. -/
theorem finiteType_of_card_ne_zero (G : Type u) [Group G] [Finite G]
    (hcard : (Nat.card G : k) ≠ 0) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  let := projective_trivialModule_of_card_ne_zero k G hcard
  exact Algebra.FiniteType.of_surjective (Algebra.ofId k _)
    (cohomologyRing_scalar_surjective_of_projective k _)

end OMA.EV

/- Representations, bar cohomology, and Yoneda extensions -/

namespace OMA.EV

open CategoryTheory
open scoped MonoidAlgebra ModuleCat.Algebra DirectSum

universe u

noncomputable section

variable (k G : Type u) [Field k] [Group G]

/-- The counit action sends every group element to the identity. -/
def trivialRepIso :
    Rep.ofModuleMonoidAlgebra.obj (Bialgebra.trivialModuleCat k k[G]) ≅ Rep.trivial k G k where
  hom := ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => Bialgebra.trivialModuleCat_smul_base c x
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro x
      change @HMul.hMul k k k _ (Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k))) x = x
      simp only [MonoidAlgebra.counit_single, Bialgebra.counit_one]
      exact @one_mul k _ x }
  inv := ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => (Bialgebra.trivialModuleCat_smul_base c
      (show Bialgebra.trivialModuleCat k k[G] from x)).symm
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro x
      change (x : k) = Coalgebra.counit (R := k) (MonoidAlgebra.single g (1 : k)) * (x : k)
      simp }

local instance repHasExt : HasExt.{u} (Rep.{u} k G) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k G)

local instance moduleRepAdditive : (Rep.ofModuleMonoidAlgebra.{u} (k := k) (G := G)).Additive where
  map_add := by intros; ext; rfl

local instance moduleRepLinear : (Rep.ofModuleMonoidAlgebra.{u} (k := k) (G := G)).Linear k where
  map_smul := by intros; ext; rfl

/-- Transport of extensions by the equivalence with the representation category. -/
def moduleRepExtEquiv (X Y : ModuleCat.{u} k[G]) (n : ℕ) :
    Abelian.Ext X Y n ≃ₗ[k]
      Abelian.Ext (Rep.ofModuleMonoidAlgebra.obj X) (Rep.ofModuleMonoidAlgebra.obj Y) n :=
  LinearEquiv.ofBijective (Rep.ofModuleMonoidAlgebra.mapExtLinearMap k X Y n)
    (Rep.ofModuleMonoidAlgebra.mapExt_bijective_of_preservesProjectiveObjects X Y n)

section
variable {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [HasExt.{u} C]
variable {X X' Y Y' Z Z' : C}

/-- Change both endpoints of an extension by isomorphisms. -/
def extCongr (e : X ≅ X') (f : Y ≅ Y') (n : ℕ) :
    Abelian.Ext X Y n ≃ₗ[k] Abelian.Ext X' Y' n where
  toFun x := (Abelian.Ext.mk₀ e.inv).comp (x.comp (Abelian.Ext.mk₀ f.hom) (add_zero _)) (zero_add _)
  invFun x := (Abelian.Ext.mk₀ e.hom).comp (x.comp (Abelian.Ext.mk₀ f.inv) (add_zero _)) (zero_add _)
  left_inv x := by
    simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
      Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  right_inv x := by
    simp only [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc,
      Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_id_comp]
  map_add' := by simp
  map_smul' := by simp

theorem extCongr_comp (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    {a b : ℕ} (x : Abelian.Ext X Y a) (y : Abelian.Ext Y Z b) :
    extCongr k e g (a + b) (x.comp y rfl) =
      (extCongr k e f a x).comp (extCongr k f g b y) rfl := by
  change (Abelian.Ext.mk₀ e.inv).comp ((x.comp y rfl).comp _ (add_zero _)) (zero_add _) =
    ((Abelian.Ext.mk₀ e.inv).comp (x.comp _ (add_zero _)) (zero_add _)).comp
      ((Abelian.Ext.mk₀ f.inv).comp (y.comp _ (add_zero _)) (zero_add _)) rfl
  rw [Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e.inv) _ _ (zero_add a) rfl (by simp),
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc]
  simp

theorem extCongr_id (e : X ≅ X') :
    extCongr k e e 0 (Abelian.Ext.mk₀ (𝟙 X)) = Abelian.Ext.mk₀ (𝟙 X') := by
  change (Abelian.Ext.mk₀ e.inv).comp ((Abelian.Ext.mk₀ (𝟙 X)).comp
    (Abelian.Ext.mk₀ e.hom) rfl) rfl = _
  simp

end

/-- The degreewise identification between the two Yoneda constructions. -/
def groupAlgebraExtEquivRepExt (n : ℕ) :
    Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) n ≃ₗ[k]
      Abelian.Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  (moduleRepExtEquiv k G _ _ n).trans (extCongr k (trivialRepIso k G) (trivialRepIso k G) n)

theorem groupAlgebraExtEquivRepExt_comp {a b : ℕ}
    (x : Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) a)
    (y : Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) b) :
    groupAlgebraExtEquivRepExt k G (a + b) (x.comp y rfl) =
      (groupAlgebraExtEquivRepExt k G a x).comp (groupAlgebraExtEquivRepExt k G b y) rfl := by
  change extCongr k _ _ _ ((x.comp y rfl).mapExactFunctor _) = _
  rw [Abelian.Ext.mapExactFunctor_comp, extCongr_comp]
  rfl

theorem groupAlgebraExtEquivRepExt_id :
    groupAlgebraExtEquivRepExt k G 0 (Abelian.Ext.mk₀ (𝟙 _)) = Abelian.Ext.mk₀ (𝟙 _) := by
  change extCongr k _ _ 0 ((Abelian.Ext.mk₀ (𝟙 (Bialgebra.trivialModuleCat k k[G]))).mapExactFunctor
    Rep.ofModuleMonoidAlgebra) = _
  rw [Abelian.Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, extCongr_id]

set_option maxHeartbeats 1000000 in
/-- The direct-sum comparison preserves addition, scalars and the Yoneda multiplication. -/
def groupAlgebraCohomologyEquivRep :
    Bialgebra.cohomologyRing k k[G] ≃ₐ[k]
      ⨁ n, Abelian.Ext (Rep.trivial k G k) (Rep.trivial k G k) n := by
  let e := DirectSum.congrLinearEquiv (groupAlgebraExtEquivRepExt k G)
  let F := DirectSum.toAlgebra k _
    (fun n => (DirectSum.lof k ℕ _ n).comp (groupAlgebraExtEquivRepExt k G n).toLinearMap)
    (by
      change DirectSum.of _ 0 (groupAlgebraExtEquivRepExt k G 0 (Abelian.Ext.mk₀ (𝟙 _))) = _
      rw [groupAlgebraExtEquivRepExt_id]
      rfl)
    (fun {a b} x y => by
      change DirectSum.of _ (a + b) (groupAlgebraExtEquivRepExt k G (a + b) (x.comp y rfl)) =
        DirectSum.of _ a _ * DirectSum.of _ b _
      rw [DirectSum.of_mul_of, groupAlgebraExtEquivRepExt_comp]
      rfl)
  have h : F.toLinearMap = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    simp only [F, e, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      DirectSum.congrLinearEquiv_toLinearMap,
      DirectSum.toAlgebra_apply, DirectSum.lof_eq_of]
    exact (DirectSum.toSemiring_of _ _ _ n x).trans (DirectSum.lmap_of
      (fun j => (groupAlgebraExtEquivRepExt k G j).toLinearMap) n x).symm
  exact AlgEquiv.ofBijective F (show Function.Bijective F.toLinearMap from h ▸ e.bijective)

section
variable {C : Type*} [Category.{u} C] [Abelian C] [Linear k C] [HasExt.{u} C]
variable {X : C} (P : ProjectiveResolution X) (Y : C)

/-- A positive-degree class of the Hom complex determines a Yoneda extension.
Boundaries are exactly the kernel of the cocycle constructor. -/
def resolutionHomologyEquivExtSucc (n : ℕ) :
    ((P.complex.linearYonedaObj k Y).homology (n + 1)) ≃ₗ[k] Abelian.Ext X Y (n + 1) := by
  let K := P.complex.linearYonedaObj k Y
  let S := K.sc' n (n + 1) (n + 2)
  let L : LinearMap.ker S.g.hom →ₗ[k] Abelian.Ext X Y (n + 1) :=
    { toFun := fun f => P.extMk f.1 (n + 2) rfl f.2
      map_add' := fun f g => (P.add_extMk f.1 g.1 _ rfl f.2 g.2).symm
      map_smul' := fun c f => by
        symm
        refine (Abelian.Ext.smul_eq_comp_mk₀ _ c).trans ?_
        refine (P.extMk_comp_mk₀ (f.1 : P.complex.X (n + 1) ⟶ Y) _ rfl f.2 (c • 𝟙 Y)).trans ?_
        let f' : P.complex.X (n + 1) ⟶ Y := f.1
        have h : (f' ≫ (c • 𝟙 Y)) = c • f' := by simp
        congr 1 }
  have hker : LinearMap.range S.moduleCatToCycles = LinearMap.ker L := by
    ext f
    change (∃ g, S.moduleCatToCycles g = f) ↔ P.extMk f.1 (n + 2) rfl f.2 = 0
    refine Iff.trans ?_ (P.extMk_eq_zero_iff (f.1 : P.complex.X (n + 1) ⟶ Y) _ rfl f.2 n rfl).symm
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
  have hsurj : Function.Surjective L := by
    intro x
    obtain ⟨f, hf, h⟩ := P.extMk_surjective x (n + 2) rfl
    exact ⟨⟨f, hf⟩, h⟩
  exact ((K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    L.quotKerEquivOfSurjective hsurj

end

/-- In positive degree, inhomogeneous group cohomology calculates the Yoneda Ext of the
trivial representation with arbitrary representation coefficients. -/
def groupCohomologyEquivRepExtSucc (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A (n + 1) ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A (n + 1) :=
  (groupCohomologyIso A _ (Rep.barResolution k G)).toLinearEquiv ≪≫ₗ
    resolutionHomologyEquivExtSucc k (Rep.barResolution k G) A n

/-- Degree zero identifies both constructions with the invariant vectors. -/
def groupCohomologyEquivRepExtZero (A : Rep.{u} k G) :
    groupCohomology A 0 ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A 0 := by
  let e : (Rep.trivial k G k ⟶ A) ≃ₗ[k] (ModuleCat.of k k ⟶ (Rep.invariantsFunctor k G).obj A) :=
    { toEquiv := (Rep.invariantsAdjunction k G).homEquiv (ModuleCat.of k k) A
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  exact (groupCohomology.H0Iso A).toLinearEquiv ≪≫ₗ (LinearMap.ringLmapEquivSelf k k _).symm ≪≫ₗ
    (ModuleCat.homLinearEquiv (S := k) (M := ModuleCat.of k k) (N := (Rep.invariantsFunctor k G).obj A)).symm ≪≫ₗ e.symm ≪≫ₗ Abelian.Ext.linearEquiv₀.symm

/-- The bar-complex comparison with Yoneda Ext, in every degree. -/
def groupCohomologyEquivRepExt (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology A n ≃ₗ[k] Abelian.Ext (Rep.trivial k G k) A n :=
  match n with
  | 0 => groupCohomologyEquivRepExtZero k G A
  | m + 1 => groupCohomologyEquivRepExtSucc k G A m

/-- The bar complex computes extensions of the counit module with arbitrary coefficients. -/
def groupCohomologyEquivModuleExt (M : ModuleCat.{u} k[G]) (n : ℕ) :
    groupCohomology (Rep.ofModuleMonoidAlgebra.obj M) n ≃ₗ[k]
      Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) M n :=
  groupCohomologyEquivRepExt k G _ n ≪≫ₗ
    (extCongr k (trivialRepIso k G) (Iso.refl (Rep.ofModuleMonoidAlgebra.obj M)) n).symm ≪≫ₗ
    (moduleRepExtEquiv k G _ M n).symm

/-- Inhomogeneous cohomology with trivial coefficients computes the homogeneous pieces
of the group algebra cohomology ring. -/
def groupCohomologyEquivGroupAlgebraExt (n : ℕ) :
    groupCohomology (Rep.trivial k G k) n ≃ₗ[k]
      Abelian.Ext (Bialgebra.trivialModuleCat k k[G]) (Bialgebra.trivialModuleCat k k[G]) n :=
  groupCohomologyEquivRepExt k G _ n ≪≫ₗ (groupAlgebraExtEquivRepExt k G n).symm

/-- Finite-dimensional coefficients give finite-dimensional bar cohomology in each degree. -/
theorem finiteDimensional_groupCohomology [Finite G] (A : Rep.{u} k G)
    [FiniteDimensional k A] (n : ℕ) : FiniteDimensional k (groupCohomology A n) := by
  have : FiniteDimensional k ((groupCohomology.inhomogeneousCochains A).X n) :=
    inferInstanceAs (FiniteDimensional k ((Fin n → G) → A))
  have : FiniteDimensional k (groupCohomology.cocycles A n) :=
    FiniteDimensional.of_injective (groupCohomology.iCocycles A n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (groupCohomology.π A n).hom
    (fun x => groupCohomology_induction_on x (fun z => ⟨z, rfl⟩))

/-- Each graded piece is finite-dimensional, even when the characteristic divides the order. -/
theorem finiteDimensional_groupAlgebraExt [Finite G] (n : ℕ) :
    FiniteDimensional k (Abelian.Ext (Bialgebra.trivialModuleCat k k[G])
      (Bialgebra.trivialModuleCat k k[G]) n) := by
  have : FiniteDimensional k (Rep.trivial k G k) := inferInstanceAs (FiniteDimensional k k)
  have := finiteDimensional_groupCohomology k G (Rep.trivial k G k) n
  exact Module.Finite.equiv (groupCohomologyEquivGroupAlgebraExt k G n)

end
end OMA.EV

/- The cyclic period -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum ModuleCat.Algebra

universe u

theorem cyclic_connecting_surjective {R : Type u} [Ring R]
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Projective S.X₂]
    (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext S.X₃ Y (n + 1)) :
    ∃ y : Ext S.X₁ Y n, hS.extClass.comp y (by omega) = x :=
  Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (by omega)

theorem cyclic_basis_in {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    (S : Subalgebra k (cohomologyRing k A)) (n : ℕ)
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) n)]
    (h : ∀ i, DirectSum.of _ n (Module.finBasis k _ i) ∈ S)
    (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) n) : DirectSum.of _ n x ∈ S := by
  let f := DirectSum.lof k ℕ (fun j => Ext (trivialModuleCat k A) (trivialModuleCat k A) j) n
  have hspan : (⊤ : Submodule k _) ≤ S.toSubmodule.comap f := by
    rw [← (Module.finBasis k _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hspan (Submodule.mem_top (x := x))

theorem cyclic_of_comp {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    {i j l : ℕ} (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) i)
    (y : Ext (trivialModuleCat k A) (trivialModuleCat k A) j) (h : i + j = l) :
    (DirectSum.of _ l (x.comp y h) : cohomologyRing k A) =
      DirectSum.of _ i x * DirectSum.of _ j y := by
  subst l
  exact (cohomologyRing_of_mul_of _ _).symm

/-- A degree-two class inducing surjections by Yoneda composition gives finite generation
once degrees zero and one are finite-dimensional. -/
theorem finiteType_of_two_period {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) 0)]
    [FiniteDimensional k (Ext (trivialModuleCat k A) (trivialModuleCat k A) 1)]
    (v : Ext (trivialModuleCat k A) (trivialModuleCat k A) 2)
    (hv : ∀ n (x : Ext (trivialModuleCat k A) (trivialModuleCat k A) (n + 2)),
      ∃ y : Ext (trivialModuleCat k A) (trivialModuleCat k A) n, v.comp y (by omega) = x) :
    Algebra.FiniteType k (cohomologyRing k A) := by
  classical
  let X := trivialModuleCat k A
  let b₀ := Module.finBasis k (Ext X X 0)
  let b₁ := Module.finBasis k (Ext X X 1)
  let s₀ : Set (cohomologyRing k A) := Set.range (fun i => DirectSum.of _ 0 (b₀ i))
  let s₁ : Set (cohomologyRing k A) := Set.range (fun i => DirectSum.of _ 1 (b₁ i))
  let s := s₀ ∪ s₁ ∪ {DirectSum.of _ 2 v}
  let S := Algebra.adjoin k s
  have hfinite : s.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)
  have hof : ∀ n (x : Ext X X n), DirectSum.of _ n x ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => exact cyclic_basis_in S 0 fun i => Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
      | 1 => exact cyclic_basis_in S 1 fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      | n + 2 =>
        intro x
        obtain ⟨y, rfl⟩ := hv n x
        have hm := S.mul_mem (Algebra.subset_adjoin (Or.inr (Set.mem_singleton _)) :
          DirectSum.of _ 2 v ∈ S) (ih n (by omega) y)
        rw [cyclic_of_comp]
        exact hm
  have htop : S = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using DirectSum.induction_on with
    | zero => exact S.zero_mem
    | of i a => exact hof i a
    | add x y hx hy => exact S.add_mem hx hy
  exact ⟨⟨hfinite.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩⟩


section CyclicMaps

variable (k G : Type u) [Field k] [CommGroup G] [Fintype G]

abbrev cyclicTriv := trivialModuleCat k (MonoidAlgebra k G)

abbrev cyclicRegular := ModuleCat.of (MonoidAlgebra k G) (MonoidAlgebra k G)

def cyclicAug : cyclicRegular k G ⟶ cyclicTriv k G :=
  ModuleCat.ofHom (X := MonoidAlgebra k G) (Y := cyclicTriv k G) (LinearMap.toSpanSingleton _ (cyclicTriv k G) (1 : k))

omit [Fintype G] in
lemma cyclicAug_eval (x : MonoidAlgebra k G) :
    cyclicAug k G x = counitAlgHom k (MonoidAlgebra k G) x := by
  change HMul.hMul (α := k) _ 1 = _
  exact mul_one _

omit [Fintype G] in
lemma cyclicAug_sum (x : MonoidAlgebra k G) :
    cyclicAug k G x = x.coeff.linearCombination k (fun _ => (1 : k)) := by
  rw [cyclicAug_eval]
  change (counitAlgHom k (MonoidAlgebra k G)).toLinearMap x =
    ((Finsupp.linearCombination k (fun _ : G => (1 : k))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) x
  congr 1
  ext a
  simp

def cyclicDelta (g : G) : cyclicRegular k G ⟶ cyclicRegular k G :=
  ModuleCat.ofHom (LinearMap.mulRight _ (MonoidAlgebra.single g 1 - 1))

omit [Fintype G] in
lemma cyclicDelta_eval (g : G) (x : MonoidAlgebra k G) :
    cyclicDelta k G g x = Representation.leftRegular k G g x - x := by
  change x * (MonoidAlgebra.single g 1 - 1) = _
  rw [mul_sub, mul_one, mul_comm]
  congr 1
  ext t
  simp

def cyclicSum (r : k) : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g r

omit [CommGroup G] in
lemma cyclicSum_coeff (r : k) (g : G) : (cyclicSum k G r).coeff g = r := by
  classical
  simp [cyclicSum, MonoidAlgebra.coeff_sum]

lemma cyclicMul_sum (x : MonoidAlgebra k G) (r : k) :
    x * cyclicSum k G r = cyclicSum k G (counitAlgHom k (MonoidAlgebra k G) x * r) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    simp [MonoidAlgebra.of, cyclicSum_coeff]
  | add a b ha hb =>
    rw [add_mul, ha, hb, map_add, add_mul]
    ext h
    simp [cyclicSum_coeff]
  | smul c a ha =>
    rw [smul_mul_assoc, ha, map_smul]
    ext h
    simp [cyclicSum_coeff, smul_eq_mul, mul_assoc]

def cyclicIota : cyclicTriv k G ⟶ cyclicRegular k G :=
  ModuleCat.ofHom (X := cyclicTriv k G) (Y := MonoidAlgebra k G) {
    toFun := cyclicSum k G
    map_add' r s := by
      change cyclicSum k G ((r : k) + s) = cyclicSum k G r + cyclicSum k G s
      ext h
      rw [MonoidAlgebra.coeff_add]
      exact (cyclicSum_coeff k G _ h).trans (congrArg₂ (· + ·)
        (cyclicSum_coeff k G _ h) (cyclicSum_coeff k G _ h)).symm
    map_smul' a r := (cyclicMul_sum k G a r).symm }

lemma cyclic_delta_image (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (cyclicDelta k G g).hom = LinearMap.ker (cyclicAug k G).hom := by
  ext x
  change (∃ y : MonoidAlgebra k G, cyclicDelta k G g y = x) ↔ cyclicAug k G x = 0
  rw [cyclicAug_sum]
  have hr := SetLike.ext_iff.mp
    (Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination k g hg) x
  change (∃ y, Representation.leftRegular k G g y - y = x) ↔ _ at hr
  convert hr using 1
  · exact exists_congr fun y => by rw [cyclicDelta_eval k G g y]
  · rfl

lemma cyclic_iota_image (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.range (cyclicIota k G).hom = LinearMap.ker (cyclicDelta k G g).hom := by
  ext x
  change (∃ r : k, cyclicSum k G r = x) ↔ cyclicDelta k G g x = 0
  rw [cyclicDelta_eval, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    ext t
    simp [cyclicSum_coeff]
  · intro hx
    refine ⟨x.coeff g, ?_⟩
    ext t
    exact (cyclicSum_coeff k G _ t).trans
      (Representation.coeff_of_leftRegular_of_generator g hg x hx t).symm

abbrev cyclicImg (g : G) := ModuleCat.of (MonoidAlgebra k G) (cyclicDelta k G g).hom.range

abbrev cyclicAugSeq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ShortComplex (ModuleCat (MonoidAlgebra k G)) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((cyclicDelta k G g).hom.range.subtype) :
      cyclicImg k G g ⟶ cyclicRegular k G) (cyclicAug k G) (by
        ext x
        exact (cyclic_delta_image k G g hg).le x.property)

theorem cyclicAugSeq_exact (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicAugSeq k G g hg).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (Submodule.range_subtype _).trans (cyclic_delta_image k G g hg)
  · exact (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  · apply (ModuleCat.epi_iff_surjective _).2
    change Function.Surjective (fun x : MonoidAlgebra k G => (cyclicAug k G x : k))
    intro r
    refine ⟨MonoidAlgebra.single 1 (r : k), ?_⟩
    change cyclicAug k G _ = _
    rw [cyclicAug_eval]
    exact MonoidAlgebra.counit_single (R := k) (A := k) (1 : G) r

abbrev cyclicNormSeq (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ShortComplex (ModuleCat (MonoidAlgebra k G)) :=
  ShortComplex.mk (cyclicIota k G)
    (ModuleCat.ofHom ((cyclicDelta k G g).hom.rangeRestrict) :
      cyclicRegular k G ⟶ cyclicImg k G g) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact (cyclic_iota_image k G g hg).le ⟨x, rfl⟩)

theorem cyclicNormSeq_exact (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (cyclicNormSeq k G g hg).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact (cyclic_iota_image k G g hg).trans (LinearMap.ker_rangeRestrict _).symm
  · apply (ModuleCat.mono_iff_injective _).2
    intro a b hab
    change cyclicSum k G a = cyclicSum k G b at hab
    exact (cyclicSum_coeff k G a 1).symm.trans
      ((congrArg (fun t : MonoidAlgebra k G => t.coeff 1) hab).trans (cyclicSum_coeff k G b 1))
  · exact (ModuleCat.epi_iff_surjective _).2 (LinearMap.surjective_rangeRestrict (cyclicDelta k G g).hom)

theorem cyclic_finite_submodule {R : Type u} [Ring R] [Algebra k R]
    [FiniteDimensional k R] (M : ModuleCat.{u} R) (f : M ⟶ ModuleCat.of R R)
    (hf : Function.Injective f) : FiniteDimensional k M := by
  let j : M →ₗ[k] R :=
    { toFun := f
      map_add' := f.hom.map_add
      map_smul' := fun c x => by
        change f.hom ((algebraMap k R c) • x) = c • f.hom x
        rw [map_smul]
        exact (Algebra.smul_def c (f.hom x : R)).symm }
  exact FiniteDimensional.of_injective j hf

theorem cyclic_ext_zero_finite {R : Type u} [Ring R] [Algebra k R]
    (M N : ModuleCat.{u} R) [FiniteDimensional k M] [FiniteDimensional k N] :
    FiniteDimensional k (Ext M N 0) := by
  let e : Ext M N 0 ≃ₗ[k] (M →ₗ[R] N) := Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv
  let incl : (M →ₗ[R] N) →ₗ[k] (M →ₗ[k] N) :=
    { toFun := fun f => f.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun _ _ h =>
    LinearMap.ext fun x => congrFun (congrArg DFunLike.coe h) x
  have : FiniteDimensional k (M →ₗ[R] N) := FiniteDimensional.of_injective incl hinj
  exact Module.Finite.equiv e.symm

/-- A single degree-two class gives periodicity with arbitrary coefficient modules. It gives a
surjection starting in degree zero and an isomorphism in every positive degree. -/
theorem exists_cyclic_period (k G : Type u) [Field k] [Group G] [Finite G] [IsCyclic G] :
    ∃ v : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) 2,
      ∀ (Y : ModuleCat.{u} (MonoidAlgebra k G)) (n : ℕ),
        Function.Surjective (v.precompOfLinear k Y (a := n) (b := n + 2) (by omega)) ∧
        Function.Injective (v.precompOfLinear k Y (a := n + 1) (b := n + 3) (by omega)) := by
  classical
  let := IsCyclic.commGroup (α := G)
  let := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let S := cyclicAugSeq_exact k G g hg
  let T := cyclicNormSeq_exact k G g hg
  have : Projective (cyclicRegular k G) := by apply ModuleCat.projective_of_categoryTheory_projective
  have : Projective (cyclicAugSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  have : Projective (cyclicNormSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  refine ⟨S.extClass.comp T.extClass rfl, fun Y n => ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨t, ht⟩ := cyclic_connecting_surjective S Y (n + 1) x
    obtain ⟨y, hy⟩ := cyclic_connecting_surjective T Y n t
    refine ⟨y, ?_⟩
    exact (Ext.comp_assoc S.extClass T.extClass y rfl (by omega : 1 + n = n + 1)
      (by omega : 1 + 1 + n = n + 2)).trans ((congrArg (fun z : Ext (cyclicImg k G g) Y (n + 1) =>
        S.extClass.comp z (by omega : 1 + (n + 1) = n + 2)) hy).trans ht)
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have heq : S.extClass.comp (T.extClass.comp x (by omega : 1 + (n + 1) = n + 2))
        (by omega : 1 + (n + 2) = n + 3) = 0 :=
      (Ext.comp_assoc S.extClass T.extClass x rfl (by omega) (by omega)).symm.trans hx
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ S Y _ (by omega) heq
    rw [Ext.eq_zero_of_projective a, Ext.comp_zero] at ha
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ T Y _ (by omega) ha.symm
    rw [Ext.eq_zero_of_projective b, Ext.comp_zero] at hb
    exact hb.symm

/-- The Yoneda algebra of the trivial module of a finite cyclic group is finitely generated. -/
theorem finiteType_of_isCyclic (k G : Type u) [Field k] [Group G] [Finite G] [IsCyclic G] :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  classical
  let := IsCyclic.commGroup (α := G)
  let := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let hS := cyclicAugSeq_exact k G g hg
  let X := cyclicTriv k G
  let I := cyclicImg k G g
  have : Projective (cyclicRegular k G) := by
    apply ModuleCat.projective_of_categoryTheory_projective
  have : Projective (cyclicAugSeq k G g hg).X₂ := ‹Projective (cyclicRegular k G)›
  have hI : @Module.Finite k I _ _ (ModuleCat.moduleOfAlgebraModule (k := k) I) :=
    cyclic_finite_submodule k I (cyclicAugSeq k G g hg).f Subtype.val_injective
  have : FiniteDimensional k (Ext I X 0) := @cyclic_ext_zero_finite k _ _ _ _ I X hI inferInstance
  have : FiniteDimensional k (Ext X X 0) := cyclic_ext_zero_finite k X X
  have : FiniteDimensional k (Ext X X 1) := Module.Finite.of_surjective
    (hS.extClass.precompOfLinear k X (a := 0) (b := 1) rfl)
    (cyclic_connecting_surjective hS X 0)
  obtain ⟨v, hv⟩ := exists_cyclic_period k G
  exact finiteType_of_two_period v fun n => (hv X n).1

end CyclicMaps

end OMA.EV

end

/- Restriction of Yoneda classes -/

noncomputable section

namespace OMA.EV

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation
open scoped BigOperators

universe u

section Restriction

variable {k G : Type u} [Field k] [Group G] (H : Subgroup G)
variable {X Y Z : Rep.{u} k G}

def cosetConjugate (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (q : G ⧸ H) : X.V →ₗ[k] Y.V :=
  Quotient.liftOn' q (fun g => linHom X.ρ Y.ρ g b.hom.toLinearMap) (by
    intro g t h
    let a : H := ⟨g⁻¹ * t, QuotientGroup.leftRel_apply.mp h⟩
    have hfix : linHom X.ρ Y.ρ a.val b.hom.toLinearMap = b.hom.toLinearMap :=
      (linHom.mem_invariants_iff_comm _ _).mpr (b.hom.2 a)
    change _ = linHom X.ρ Y.ρ t _
    rw [show t = g * a.val by simp [a], map_mul, Module.End.mul_apply, hfix])

lemma cosetConjugate_smul (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (s : G) (q : G ⧸ H) :
    linHom X.ρ Y.ρ s (cosetConjugate H b q) = cosetConjugate H b (s • q) := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change linHom X.ρ Y.ρ s (linHom X.ρ Y.ρ t _) = linHom X.ρ Y.ρ (s*t) _
    rw [map_mul, Module.End.mul_apply]

/-- Sum the conjugates of an intertwiner over the left cosets. -/
def homTrace [Fintype (G ⧸ H)] (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y) :
    X ⟶ Y :=
  linHom.invariantsEquivRepHom X Y ⟨∑ q, cosetConjugate H b q, fun s => by
    rw [map_sum]
    simp_rw [cosetConjugate_smul]
    exact Equiv.sum_comp (MulAction.toPerm s) (cosetConjugate H b)⟩

/-- A lift of an equivariant map on restriction can be averaged to an equivariant lift
when the subgroup index is invertible. -/
theorem averageExtension [Finite G] (hi : (H.index : k) ≠ 0) (i : Z ⟶ X) (a : Z ⟶ Y)
    (b : Rep.res H.subtype X ⟶ Rep.res H.subtype Y)
    (hb : CategoryStruct.comp ((Rep.resFunctor H.subtype).map i) b = (Rep.resFunctor H.subtype).map a) :
    ∃ c : X ⟶ Y, CategoryStruct.comp i c = a := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  refine ⟨(H.index : k)⁻¹ • homTrace H b, ?_⟩
  have hpoint (q : G ⧸ H) (z : Z.V) : cosetConjugate H b q (i.hom z) = a.hom z := by
    induction q using QuotientGroup.induction_on with
    | H t =>
      change Y.ρ t (b.hom (X.ρ t⁻¹ (i.hom z))) = a.hom z
      rw [← Rep.hom_comm_apply i, show b.hom (i.hom (Z.ρ t⁻¹ z)) = a.hom (Z.ρ t⁻¹ z) from
        congrArg (fun f : Rep.res H.subtype Z ⟶ Rep.res H.subtype Y => Rep.Hom.hom f (Z.ρ t⁻¹ z)) hb, Rep.hom_comm_apply a,
        ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  apply Rep.hom_ext
  ext z
  change (H.index : k)⁻¹ • (∑ q, cosetConjugate H b q) (i.hom z) = a.hom z
  simp only [LinearMap.sum_apply, hpoint, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul k,
    inv_smul_smul₀ hi]

local instance repExtInstance (L : Type u) [Group L] : HasExt.{u} (Rep.{u} k L) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k L)

/-- Restriction is injective on Yoneda extensions whenever the subgroup index is invertible.
The degree-one argument averages a lift, and the higher degrees use dimension shifting. -/
theorem restrictionExt_injective [Finite G] (hi : (H.index : k) ≠ 0)
    (X Y : Rep.{u} k G) (n : ℕ) :
    Function.Injective ((Rep.resFunctor H.subtype).mapExtAddHom X Y n) := by
  let F := Rep.resFunctor (k := k) H.subtype
  induction n generalizing X with
  | zero =>
    exact (show Function.Injective (Ext.mapExactFunctor F (X := X) (Y := Y) (n := 0)) by
      rw [Ext.mapExactFunctor₀]
      exact Ext.homEquiv₀.symm.injective.comp (F.map_injective.comp Ext.homEquiv₀.injective))
  | succ n ih =>
    apply (injective_iff_map_eq_zero _).2
    intro e he
    let P : ProjectivePresentation X := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have hP : Projective S.X₂ := P.projective
    have hPF : Projective (S.map F).X₂ :=
      Functor.PreservesProjectiveObjects.projective_obj (F := F) hP
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hS Y e
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    have hz : (hS.map_of_exact F).extClass.comp (v.mapExactFunctor F) (Nat.add_comm 1 n) = 0 := by
      rw [← Ext.mapExactFunctor_extClass F hS]
      exact (Ext.mapExactFunctor_comp F hS.extClass v (Nat.add_comm 1 n)).symm.trans
        ((congrArg (F.mapExtAddHom X Y (n+1)) hv).trans he)
    obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) _ _
      (Nat.add_comm 1 n) hz
    rw [← hv]
    cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).surjective v
      obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).surjective w
      rw [Ext.mk₀_comp_mk₀, Ext.mapExactFunctor_mk₀] at hw
      obtain ⟨c, hc⟩ := averageExtension H hi S.f a b ((Ext.mk₀_bijective _ _).injective hw)
      rw [← hc, ← Ext.mk₀_comp_mk₀]
      exact hS.extClass_comp_assoc _
    | succ m =>
      rw [Ext.eq_zero_of_projective w, Ext.comp_zero] at hw
      have hv0 : v = 0 := (ih S.X₁) (show F.mapExtAddHom S.X₁ Y _ v =
          F.mapExtAddHom S.X₁ Y _ 0 from hw.symm.trans (map_zero _).symm)
      rw [hv0, Ext.comp_zero]

open scoped DirectSum

/-- Restriction along a group homomorphism is a unital algebra map for the Yoneda product. -/
def repCohomologyResHom {L : Type u} [Group L] (f : L →* G) :
    (⨁ n, Ext.{u} (Rep.trivial k G k) (Rep.trivial k G k) n) →ₐ[k]
      ⨁ n, Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n := by
  let F := Rep.resFunctor (k := k) f
  let T := Rep.trivial k G k
  let r (n : ℕ) : Ext.{u} T T n →ₗ[k] Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n :=
    F.mapExtLinearMap k T T n
  refine DirectSum.toAlgebra k _ (fun n => (DirectSum.lof k ℕ _ n).comp (r n)) ?_ ?_
  · change DirectSum.of _ 0 ((Ext.mk₀ (𝟙 T)).mapExactFunctor F) = _
    rw [Ext.mapExactFunctor_mk₀, F.map_id]
    rfl
  · intro i j a b
    change DirectSum.of _ (i+j) ((a.comp b rfl).mapExactFunctor F) =
      DirectSum.of _ i (r i a) * DirectSum.of _ j (r j b)
    rw [DirectSum.of_mul_of]
    exact congrArg (DirectSum.of _ (i+j)) (Ext.mapExactFunctor_comp F a b rfl)

theorem repCohomologyResHom_of {L : Type u} [Group L] (f : L →* G) (n : ℕ)
    (z : Ext.{u} (Rep.trivial k G k) (Rep.trivial k G k) n) :
    repCohomologyResHom (k := k) f (DirectSum.of _ n z) =
      DirectSum.of _ n ((Rep.resFunctor (k := k) f).mapExtLinearMap k
        (Rep.trivial k G k) (Rep.trivial k G k) n z) :=
  DirectSum.toAddMonoid_of
    (fun i => ((DirectSum.lof k ℕ _ i).comp
      ((Rep.resFunctor (k := k) f).mapExtLinearMap k
        (Rep.trivial k G k) (Rep.trivial k G k) i)).toAddMonoidHom) n z

/-- Restriction is a unital algebra map for the Yoneda product. -/
abbrev repCohomologyRes := repCohomologyResHom (k := k) H.subtype

theorem repCohomologyResHom_injective {L : Type u} [Group L] (f : L →* G)
    (hinj : ∀ n, Function.Injective
      ((Rep.resFunctor (k := k) f).mapExtAddHom (Rep.trivial k G k) (Rep.trivial k G k) n)) :
    Function.Injective (repCohomologyResHom (k := k) f) := by
  let T := Rep.trivial k G k
  let r (n : ℕ) : Ext.{u} T T n →ₗ[k] Ext.{u} (Rep.trivial k L k) (Rep.trivial k L k) n :=
    (Rep.resFunctor f).mapExtLinearMap k T T n
  have hmap : (repCohomologyResHom (k := k) f).toLinearMap = DirectSum.lmap r := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro a
    change repCohomologyResHom f (DirectSum.of _ n a) = DirectSum.lmap r (DirectSum.of _ n a)
    rw [DirectSum.lmap_of]
    exact DirectSum.toAddMonoid_of
      (fun i => ((DirectSum.lof k ℕ _ i).comp (r i)).toAddMonoidHom) n a
  exact (show Function.Injective (repCohomologyResHom (k := k) f).toLinearMap by
    rw [hmap, DirectSum.lmap_injective]
    exact hinj)

/-- Restriction to a subgroup of index prime to the characteristic embeds the entire algebra. -/
theorem repCohomologyRes_injective [Finite G] (hi : (H.index : k) ≠ 0) :
    Function.Injective (repCohomologyRes (k := k) H) :=
  repCohomologyResHom_injective (k := k) H.subtype
    fun n => restrictionExt_injective H hi (Rep.trivial k G k) (Rep.trivial k G k) n

end Restriction

end OMA.EV

end

/- Finiteness over the central restriction image -/

noncomputable section

namespace OMA.EV

section Descent

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The commutative ring of central elements of the target that lift to the source. -/
abbrev centralImage (f : A →ₐ[k] B) : Subalgebra k (Subalgebra.center k B) :=
  f.range.comap (Subalgebra.center k B).val

abbrev centralImageMap (f : A →ₐ[k] B) : centralImage f →ₐ[k] B :=
  (Subalgebra.center k B).val.comp (centralImage f).val

abbrev centralImageAction (f : A →ₐ[k] B) : Algebra (centralImage f) B :=
  (centralImageMap f).toRingHom.toAlgebra' fun c b =>
    ((Subalgebra.mem_center_iff.mp c.val.property) b).symm

/-- Module-finiteness of the subgroup algebra over the central classes in the restriction image. -/
def FiniteOverCentralImage (f : A →ₐ[k] B) : Prop :=
  letI := centralImageAction f
  Module.Finite (centralImage f) B

/-- Descent through an injective algebra map. Coefficient extraction first gives a finite-type
ring of scalars in the central image. Noetherianity then gives finiteness of the source. -/
theorem finiteType_of_finiteOverCentralImage (f : A →ₐ[k] B) (hf : Function.Injective f)
    (hB : Algebra.FiniteType k B) (hc : FiniteOverCentralImage f) : Algebra.FiniteType k A := by
  let C := centralImage f
  let : Algebra C B := centralImageAction f
  have htB : IsScalarTower k C B := IsScalarTower.of_algebraMap_eq fun r =>
    ((centralImageMap f).commutes r).symm
  let j : C →ₐ[k] f.range := (centralImageMap f).codRestrict f.range fun c => c.property
  let : Algebra C f.range := j.toRingHom.toAlgebra' fun c b =>
    Subtype.ext ((Subalgebra.mem_center_iff.mp c.val.property) b.val).symm
  have htA : IsScalarTower k C f.range := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  have hfin : Module.Finite C B := hc
  obtain ⟨D, hD, hDB⟩ := @exists_subalgebra_of_fg k C B _ _ _ _ (centralImageAction f) _ htB hB.out hfin.fg_top
  have hnoeth : IsNoetherianRing D := isNoetherianRing_of_fg hD
  have hfiniteDB : Module.Finite D B := ⟨hDB⟩
  have hN : IsNoetherian D B := @isNoetherian_of_isNoetherianRing_of_finite D B _ _ _ hnoeth hfiniteDB
  let l : f.range →ₗ[D] B :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite D f.range := Module.Finite.of_injective l Subtype.val_injective
  have hmid : Algebra.FiniteType k f.range :=
    Algebra.FiniteType.trans (S := D) ⟨D.fg_top.mpr hD⟩ inferInstance
  exact hmid.equiv (AlgEquiv.ofInjective f hf).symm

end Descent

end OMA.EV

end

/- Integral equations and finite coefficient rings -/

namespace OMA.EV

open Polynomial

section Coefficients

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- The factor contributed by a fixed coset in the norm polynomial gives integrality. -/
theorem isIntegral_of_fixedCoset_factor (x : B) (F : A[X]) (hF : F.Monic)
    (hfactor : X + C x ∣ F.map (algebraMap A B)) : IsIntegral A x := by
  have hr : (F.map (algebraMap A B)).IsRoot (-x) := by
    apply dvd_iff_isRoot.mp
    simpa using hfactor
  have hneg : IsIntegral A (-x) := ⟨F, hF, by simpa only [IsRoot, eval_map] using hr⟩
  simpa using hneg.neg

/-- Collect the coefficients of integral equations for finitely many algebra generators.
The resulting finite-type subalgebra of the source makes the target module-finite. -/
theorem exists_finiteType_coefficients_of_integral_generators
    (s : Finset B) (hgen : Algebra.adjoin k (s : Set B) = ⊤)
    (hint : ∀ b ∈ s, IsIntegral A b) :
    ∃ T : Subalgebra k A, Algebra.FiniteType k T ∧ Module.Finite T B := by
  classical
  choose p hm hp using fun i : s => hint i i.property
  let t : Finset A := Finset.univ.biUnion fun i : s => (p i).coeffs
  let T := Algebra.adjoin k (t : Set A)
  refine ⟨T, Algebra.FiniteType.adjoin_of_finite t.finite_toSet, ?_⟩
  have integralGenerator (i : s) : IsIntegral T (i : B) := by
    have hcoeff : ((p i).coeffs : Set A) ⊆ T.toSubring := by
      intro c hc
      apply Algebra.subset_adjoin
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hc⟩
    let q := (p i).toSubring T.toSubring hcoeff
    refine ⟨q, ((p i).monic_toSubring _ _).mpr (hm i), ?_⟩
    change q.eval₂ ((algebraMap A B).comp T.toSubring.subtype) (i : B) = 0
    rw [← eval₂_map, (p i).map_toSubring T.toSubring hcoeff]
    exact hp i
  have htop : Algebra.adjoin T (s : Set B) = ⊤ := by
    apply Subalgebra.restrictScalars_injective (R := k)
    rw [Subalgebra.restrictScalars_top, Algebra.Subalgebra.restrictScalars_adjoin, hgen, sup_top_eq]
  have hfg := fg_adjoin_of_finite (R := T) s.finite_toSet
    (fun x hx => integralGenerator ⟨x, hx⟩)
  exact ⟨by simpa only [htop, Algebra.top_toSubmodule] using hfg⟩

end Coefficients

/-- Restrict a map of commutative algebras to a finite-type coefficient algebra.
For the Evens norm, the displayed factor comes from the coset of the identity. -/
theorem exists_finite_restriction_of_fixedCoset_factors
    {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (s : Finset B) (hgen : Algebra.adjoin k (s : Set B) = ⊤)
    (hfactor : ∀ b ∈ s, ∃ F : A[X], F.Monic ∧ X + C b ∣ F.map f.toRingHom) :
    ∃ T : Subalgebra k A, Algebra.FiniteType k T ∧ (f.comp T.val).Finite := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hint (b : B) (hb : b ∈ s) : IsIntegral A b := by
    obtain ⟨F, hm, hF⟩ := hfactor b hb
    exact isIntegral_of_fixedCoset_factor b F hm hF
  obtain ⟨T, hT, hB⟩ := exists_finiteType_coefficients_of_integral_generators s hgen hint
  exact ⟨T, hT, RingHom.finite_algebraMap.mpr hB⟩

end OMA.EV

/- Even generators in a graded algebra -/

namespace OMA.EV

open scoped Pointwise DirectSum

/-- Products of two odd generators land in the coefficient ring. Consequently one and
the odd generators already span the algebra as a module. -/
theorem moduleFinite_of_pair_products {E H : Type*} [CommRing E] [Ring H] [Algebra E H]
    (s : Finset H) (hgen : Algebra.adjoin E (s : Set H) = ⊤)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ Set.range (algebraMap E H)) : Module.Finite E H := by
  classical
  let W := Submodule.span E (insert (1 : H) (s : Set H))
  have h1 : (1 : H) ∈ W := Submodule.subset_span (Set.mem_insert 1 _)
  have hmul : W * W ≤ W := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | hx
    · simpa using (Submodule.subset_span hy : y ∈ W)
    rcases hy with rfl | hy
    · simpa using (Submodule.subset_span (Set.mem_insert_of_mem _ hx) : x ∈ W)
    obtain ⟨c, hc⟩ := hp x hx y hy
    change x * y ∈ W
    simpa only [Algebra.smul_def, mul_one, hc] using W.smul_mem c h1
  let S := W.toSubalgebra h1 fun _ _ hx hy => hmul (Submodule.mul_mem_mul hx hy)
  have hS : Algebra.adjoin E (s : Set H) ≤ S :=
    Algebra.adjoin_le fun x hx => Submodule.subset_span (Set.mem_insert_of_mem _ hx)
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    exact hS (hgen ▸ Algebra.mem_top)
  exact ⟨insert 1 s, by simpa only [Finset.coe_insert] using htop⟩

/-- Artin–Tate descent when the top algebra is associative and the middle ring is central. -/
theorem finiteType_of_central_finite_extension (k E H : Type*) [CommRing k] [IsNoetherianRing k]
    [CommRing E] [Ring H] [Algebra k E] [Algebra k H] [Algebra E H] [IsScalarTower k E H]
    [Algebra.FiniteType k H] [Module.Finite E H] (hi : Function.Injective (algebraMap E H)) :
    Algebra.FiniteType k E := by
  obtain ⟨T, hT, hH⟩ := exists_subalgebra_of_fg k E H Algebra.FiniteType.out Module.Finite.fg_top
  have : Algebra.FiniteType k T := T.fg_iff_finiteType.mp hT
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have : Module.Finite T H := ⟨hH⟩
  have : Module.Finite T E := Module.Finite.of_injective
    ((Algebra.linearMap E H).restrictScalars T) hi
  exact Algebra.FiniteType.trans (S := T) inferInstance inferInstance

section Parity

variable {k : Type*} [CommRing k] (D : ℕ → Type*) [∀ n, AddCommGroup (D n)]
  [DirectSum.GRing D] [∀ n, Module k (D n)] [DirectSum.GAlgebra k D]

/-- A central coefficient ring containing all even components makes a finite-type graded
algebra module-finite. Splitting a list of algebra generators into components leaves just
the odd components to adjoin, and every product of two such components is even. -/
theorem moduleFinite_of_contains_even (E : Type*) [CommRing E]
    [Algebra k E] [Algebra E (⨁ n, D n)] [IsScalarTower k E (⨁ n, D n)]
    [Algebra.FiniteType k (⨁ n, D n)]
    (he : ∀ n, Even n → ∀ x : D n, DirectSum.of D n x ∈ Set.range (algebraMap E (⨁ n, D n))) :
    Module.Finite E (⨁ n, D n) := by
  classical
  have hft := Algebra.FiniteType.of_restrictScalars_finiteType k E (⨁ n, D n)
  obtain ⟨s, hs⟩ := hft.out
  let pieces (z : ⨁ n, D n) :=
    (z.support.filter Odd).image fun n => DirectSum.of D n (z n)
  let t := s.biUnion pieces
  have ht : Algebra.adjoin E (t : Set (⨁ n, D n)) = ⊤ := by
    apply top_unique
    rw [← hs]
    apply Algebra.adjoin_le
    intro z hz
    rw [← DirectSum.sum_support_of z]
    apply Subalgebra.sum_mem
    intro n hn
    rcases Nat.even_or_odd n with h | h
    · obtain ⟨a, ha⟩ := he n h (z n)
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ _
    · apply Algebra.subset_adjoin
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨hn, h⟩, rfl⟩⟩
  have hodd (x : ⨁ n, D n) (hx : x ∈ t) :
      ∃ n, Odd n ∧ ∃ b : D n, x = DirectSum.of D n b := by
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨n, (Finset.mem_filter.mp hn).2, z n, rfl⟩
  apply moduleFinite_of_pair_products t ht
  intro x hx y hy
  obtain ⟨m, hm, a, rfl⟩ := hodd x hx
  obtain ⟨n, hn, b, rfl⟩ := hodd y hy
  rw [DirectSum.of_mul_of]
  exact he (m + n) (hm.add_odd hn) _

/-- The subalgebra generated by all homogeneous classes of even degree. -/
def evenSubalgebra : Subalgebra k (⨁ n, D n) :=
  Algebra.adjoin k {a | ∃ n, Even n ∧ ∃ x : D n, a = DirectSum.of D n x}

/-- The part of the sign rule needed for parity arguments. -/
def EvenClassesCommute : Prop :=
  ∀ m, Even m → ∀ (x : D m) n (y : D n),
    Commute (DirectSum.of D m x) (DirectSum.of D n y)

omit [DirectSum.GAlgebra k D] in
/-- The usual graded-commutativity formula implies centrality in even degrees. -/
theorem evenClassesCommute_of_sign
    (hsign : ∀ m n (x : D m) (y : D n), DirectSum.of D m x * DirectSum.of D n y =
      (-1 : k) ^ (m * n) • (DirectSum.of D n y * DirectSum.of D m x)) :
    EvenClassesCommute D := by
  intro m hm x n y
  change DirectSum.of D m x * DirectSum.of D n y = DirectSum.of D n y * DirectSum.of D m x
  simpa only [(hm.mul_right n).neg_one_pow, one_smul] using hsign m n x y

/-- Centrality on homogeneous inputs extends to the full even subalgebra. -/
theorem evenSubalgebra_le_center (hc : EvenClassesCommute D) :
    evenSubalgebra (k := k) D ≤ Subalgebra.center k (⨁ n, D n) := by
  apply Algebra.adjoin_le
  rintro a ⟨m, hm, x, rfl⟩
  apply Subalgebra.mem_center_iff.mpr
  intro z
  suffices h : Commute (DirectSum.of D m x) z from h.eq.symm
  induction z using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of n y => exact hc m hm x n y
  | add _ _ h₁ h₂ => exact h₁.add_right h₂

/-- Under the homogeneous sign rule, the even subalgebra is an ordinary commutative ring. -/
abbrev evenSubalgebraCommRing (hc : EvenClassesCommute D) :
    CommRing (evenSubalgebra (k := k) D) where
  __ := (evenSubalgebra (k := k) D).toRing
  mul_comm x y := Subtype.ext ((Subalgebra.mem_center_iff.mp
    (evenSubalgebra_le_center D hc y.property)) (x : ⨁ n, D n))

/-- Over a Noetherian base the even part of a finite-type graded algebra is of finite
type, and the entire algebra is finite over the even part. -/
theorem evenSubalgebra_finiteType_and_moduleFinite [IsNoetherianRing k]
    [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D) :
    Algebra.FiniteType k (evenSubalgebra (k := k) D) ∧
      Module.Finite (evenSubalgebra (k := k) D) (⨁ n, D n) := by
  let E := evenSubalgebra (k := k) D
  let : CommRing E := evenSubalgebraCommRing D hc
  let : Algebra E (⨁ n, D n) := E.val.toRingHom.toAlgebra' fun e x =>
    ((Subalgebra.mem_center_iff.mp (evenSubalgebra_le_center D hc e.property)) x).symm
  have tower := @IsScalarTower.of_algebraMap_eq k E (⨁ n, D n) _ _ _ _ _ _ (fun _ => rfl)
  have hM := moduleFinite_of_contains_even (k := k) D E fun n hn x =>
    ⟨⟨DirectSum.of D n x, Algebra.subset_adjoin ⟨n, hn, x, rfl⟩⟩, rfl⟩
  exact ⟨finiteType_of_central_finite_extension k E (⨁ n, D n) Subtype.val_injective, hM⟩

end Parity

/-- Replace a generating set of a finite-type algebra by a finite subset of that same set. -/
theorem finite_subset_of_generating_set {k H : Type*} [CommRing k] [Ring H] [Algebra k H]
    [Algebra.FiniteType k H] (S : Set H) (hS : Algebra.adjoin k S = ⊤) :
    ∃ t : Finset H, (t : Set H) ⊆ S ∧ Algebra.adjoin k (t : Set H) = ⊤ := by
  classical
  have hfin (x : H) (hx : x ∈ Algebra.adjoin k S) :
      ∃ t : Finset H, (t : Set H) ⊆ S ∧ x ∈ Algebra.adjoin k (t : Set H) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (Finset.mem_singleton_self x)⟩
    | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ _⟩
    | add x y _ _ hx hy | mul x y _ _ hx hy =>
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨b, hb, hy⟩ := hy
      refine ⟨a ∪ b, by simpa using Set.union_subset ha hb, ?_⟩
      rw [Finset.coe_union]
      have hx' := Algebra.adjoin_mono (R := k) (Set.subset_union_left (s := (a : Set H))
        (t := (b : Set H))) hx
      have hy' := Algebra.adjoin_mono (R := k) (Set.subset_union_right (s := (a : Set H))
        (t := (b : Set H))) hy
      first | exact Subalgebra.add_mem _ hx' hy' | exact Subalgebra.mul_mem _ hx' hy'
  obtain ⟨u, hu⟩ := (inferInstance : Algebra.FiniteType k H).out
  choose t ht hgen using fun i : u => hfin (i : H) (hS ▸ Algebra.mem_top)
  let v := Finset.univ.biUnion t
  refine ⟨v, ?_, top_unique ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ht i hi
  · rw [← hu]
    apply Algebra.adjoin_le
    intro x hx
    exact Algebra.adjoin_mono (fun b hb => Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, hb⟩)
      (hgen ⟨x, hx⟩)

/-- The generators of the even subalgebra can be chosen homogeneous. -/
theorem exists_even_homogeneous_generators {k : Type*} [CommRing k] [IsNoetherianRing k]
    (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [DirectSum.GRing D] [∀ n, Module k (D n)]
    [DirectSum.GAlgebra k D] [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D) :
    ∃ s : Finset (evenSubalgebra (k := k) D),
      (∀ a ∈ s, ∃ n, Even n ∧ ∃ x : D n, a.val = DirectSum.of D n x) ∧
      Algebra.adjoin k (s : Set (evenSubalgebra (k := k) D)) = ⊤ := by
  let E := evenSubalgebra (k := k) D
  let S : Set E := {a | ∃ n, Even n ∧ ∃ x : D n, a.val = DirectSum.of D n x}
  have : Algebra.FiniteType k E := (evenSubalgebra_finiteType_and_moduleFinite D hc).1
  have hS : Algebra.adjoin k S = ⊤ := by
    apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Algebra.map_top, E.range_val]
    apply congrArg (Algebra.adjoin k)
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro h
      exact ⟨⟨a, Algebra.subset_adjoin h⟩, h, rfl⟩
  exact finite_subset_of_generating_set S hS

end OMA.EV

/- The fixed-coset factor and central restriction -/

namespace OMA.EV

open Polynomial
open scoped DirectSum

section NormDescent

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [DirectSum.GRing D]
  [∀ n, Module k (D n)] [DirectSum.GAlgebra k D] (f : A →ₐ[k] (⨁ n, D n))

/-- Even elements in the restriction image, regarded as a subalgebra of the even ring. -/
abbrev liftableEven : Subalgebra k (evenSubalgebra (k := k) D) :=
  f.range.comap (evenSubalgebra (k := k) D).val

set_option synthInstance.maxHeartbeats 120000 in
/-- Fixed-coset norm factors on homogeneous even classes imply finite generation of
the entire target as a module over the central restriction image. -/
theorem finiteOverCentralImage_of_even_norm_factors
    [Algebra.FiniteType k (⨁ n, D n)] (hc : EvenClassesCommute D)
    (hfactor : ∀ b : evenSubalgebra (k := k) D,
      (∃ n, Even n ∧ ∃ x : D n, b.val = DirectSum.of D n x) →
      ∃ F : Polynomial (liftableEven D f), F.Monic ∧
        X + Polynomial.C b ∣ F.map (liftableEven D f).val.toRingHom) :
    FiniteOverCentralImage f := by
  let H := ⨁ n, D n
  let E := evenSubalgebra (k := k) D
  let L := liftableEven D f
  let Z := centralImage f
  let : CommRing E := evenSubalgebraCommRing D hc
  let : Algebra E H := E.val.toRingHom.toAlgebra' fun e x =>
    ((Subalgebra.mem_center_iff.mp (evenSubalgebra_le_center D hc e.property)) x).symm
  let : Algebra Z H := centralImageAction f
  have hEZ := evenSubalgebra_finiteType_and_moduleFinite (k := k) D hc
  have : Module.Finite E H := hEZ.2
  obtain ⟨s, hs, hgen⟩ := exists_even_homogeneous_generators (k := k) D hc
  have hint (b : E) (hb : b ∈ s) : IsIntegral L b := by
    obtain ⟨F, hm, hf⟩ := hfactor b (hs b hb)
    exact isIntegral_of_fixedCoset_factor b F hm hf
  obtain ⟨T, _, hT⟩ := exists_finiteType_coefficients_of_integral_generators s hgen hint
  have : Module.Finite L E := Module.Finite.of_restrictScalars_finite T L E
  have : Module.Finite L H := Module.Finite.trans E H
  let j : L →+* Z :=
    { toFun := fun x => ⟨⟨x.val.val, evenSubalgebra_le_center D hc x.val.property⟩, x.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  let := j.toAlgebra
  have tower := @IsScalarTower.of_algebraMap_eq L Z H _ _ _ _ _ _ (fun _ => rfl)
  exact @Module.Finite.of_restrictScalars_finite L Z H _ _ _ _ _ _ tower ‹Module.Finite L H›

end NormDescent

end OMA.EV

/- Finite filtration in each degree -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum

universe u v

/-- Project elements of `L` lying in `P` to the layer of `P` modulo `P ⊓ Q`.
For successive terms of a decreasing filtration the target is `P / Q`. -/
def filtrationSymbol {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (P Q L : Submodule k V) :
    (P ⊓ L : Submodule k V) →ₗ[k] P ⧸ Q.comap P.subtype :=
  (Q.comap P.subtype).mkQ.comp (Submodule.inclusion inf_le_left)

/-- Surjectivity onto a layer is precisely the ability to subtract a representative in `L`
and move the residual element into the next filtration term. -/
theorem filtrationSymbol_surjective_iff {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (P Q L : Submodule k V) :
    Function.Surjective (filtrationSymbol P Q L) ↔
      ∀ x ∈ P, ∃ y ∈ P, y ∈ L ∧ x - y ∈ Q := by
  constructor
  · intro h x hx
    let a : P := ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h ((Q.comap P.subtype).mkQ a)
    let z : P := ⟨y, y.property.1⟩
    have hdiff : a - z ∈ Q.comap P.subtype := (Submodule.Quotient.eq _).mp hy.symm
    exact ⟨y, y.property.1, y.property.2, hdiff⟩
  · intro h t
    obtain ⟨x, rfl⟩ := (Q.comap P.subtype).mkQ_surjective t
    obtain ⟨y, hyP, hyL, hxy⟩ := h x x.property
    refine ⟨⟨y, hyP, hyL⟩, Eq.symm ?_⟩
    exact (Submodule.Quotient.eq _).mpr hxy

/-- Surjectivity onto each layer lets one subtract successive lifts until the error is zero. -/
theorem eq_top_of_filtrationSymbol_surjective {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (L : Submodule k V) (F : ℕ → Submodule k V) (b : ℕ) (h₀ : F 0 = ⊤) (hb : F b = ⊥)
    (hs : ∀ p < b, Function.Surjective (filtrationSymbol (F p) (F (p + 1)) L)) :
    L = ⊤ := by
  have hfull : F 0 ≤ L := by
    refine Nat.decreasingInduction (motive := fun p _ => F p ≤ L) ?_ ?_ (Nat.zero_le b)
    · intro p hp ih x hx
      obtain ⟨y, _, hy, hrem⟩ := (filtrationSymbol_surjective_iff _ _ _).1 (hs p hp) x hx
      exact sub_add_cancel x y ▸ L.add_mem (ih hrem) hy
    · simp [hb]
  exact top_unique (h₀ ▸ hfull)

section Yoneda

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A]

/-- A homogeneous component of the Yoneda cohomology algebra. -/
abbrev cohomologyDegree (k : Type u) [Field k] (A : Type u) [Ring A] [Bialgebra k A] (n : ℕ) :=
  Ext (trivialModuleCat k A) (trivialModuleCat k A) n

/-- The part of a subspace of the cohomology ring in degree `n`. -/
def homogeneousSlice (U : Submodule k (cohomologyRing k A)) (n : ℕ) :
    Submodule k (cohomologyDegree k A n) :=
  U.comap (DirectSum.lof k ℕ (cohomologyDegree k A) n)

/-- Degreewise filtered reconstruction of a subspace in the full Yoneda algebra. The termination
bound may depend on the degree. -/
theorem cohomologySubmodule_eq_top_of_filtered_symbols (U : Submodule k (cohomologyRing k A))
    (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n)) (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective
      (filtrationSymbol (F n p) (F n (p + 1)) (homogeneousSlice U n))) : U = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact U.zero_mem
  | of n a =>
    have ht := eq_top_of_filtrationSymbol_surjective _ (F n) (b n) (h₀ n) (hb n) (hs n)
    exact (show a ∈ homogeneousSlice U n by rw [ht]; exact Submodule.mem_top)
  | add x y hx hy => exact U.add_mem hx hy

/-- Lifts of associated-graded module generators generate the whole cohomology ring as a module
over the chosen subalgebra, provided their span maps onto every filtration layer. -/
theorem cohomologyModuleFinite_of_filtered_symbols (C : Subalgebra k (cohomologyRing k A))
    (m : Finset (cohomologyRing k A)) (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n)) (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective (filtrationSymbol (F n p) (F n (p + 1))
      (homogeneousSlice ((Submodule.span C (m : Set _)).restrictScalars k) n))) :
    Module.Finite C (cohomologyRing k A) := by
  have h := cohomologySubmodule_eq_top_of_filtered_symbols _ F b h₀ hb hs
  refine ⟨⟨m, top_unique ?_⟩⟩
  intro x _
  exact (show x ∈ (Submodule.span C (m : Set _)).restrictScalars k by rw [h]; exact Submodule.mem_top)

/-- If all associated-graded layers are represented by expressions in finitely many lifted
classes, these same classes generate the Yoneda algebra. -/
theorem finiteType_of_filtered_symbols (s : Finset (cohomologyRing k A))
    (F : ∀ n, ℕ → Submodule k (cohomologyDegree k A n)) (b : ℕ → ℕ)
    (h₀ : ∀ n, F n 0 = ⊤) (hb : ∀ n, F n (b n) = ⊥)
    (hs : ∀ n p, p < b n → Function.Surjective (filtrationSymbol (F n p) (F n (p + 1))
      (homogeneousSlice (Algebra.adjoin k (s : Set _)).toSubmodule n))) :
    Algebra.FiniteType k (cohomologyRing k A) := by
  refine ⟨⟨s, top_unique ?_⟩⟩
  have h := cohomologySubmodule_eq_top_of_filtered_symbols _ F b h₀ hb hs
  intro x _
  exact (show x ∈ (Algebra.adjoin k (s : Set _)).toSubmodule by rw [h]; exact Submodule.mem_top)

end Yoneda
end OMA.EV

end

/- Corestriction and the projection formula -/

namespace OMA.EV
open CategoryTheory
universe u
noncomputable section

variable {G : Type u} [Group G] (k : Type u) [Field k] (H : Subgroup G)

abbrev coindScalars := Rep.coind H.subtype (Rep.trivial k H k)

/-- Coinduced scalar functions are constant on right cosets. Inversion identifies their
arguments with the usual quotient by left cosets. -/
def cosetValue (f : coindScalars k H) : G ⧸ H → k :=
  Quotient.lift (fun a : G => f.1 a⁻¹) fun a b h => by
    have h' : b⁻¹ * a ∈ H := by
      simpa using H.inv_mem (QuotientGroup.leftRel_apply.mp h)
    have hf := f.2 (⟨b⁻¹ * a, h'⟩ : H) a⁻¹
    simpa [mul_assoc] using hf.symm

lemma cosetValue_smul (g : G) (f : coindScalars k H) (q : G ⧸ H) :
    cosetValue k H ((coindScalars k H).ρ g f) q = cosetValue k H f (g⁻¹ • q) := by
  induction q using Quotient.inductionOn with
  | _ a =>
    change f.1 (a⁻¹ * g) = f.1 ((g⁻¹ * a)⁻¹)
    simp

/-- The coefficient map for restriction sends a scalar to the constant coset function. -/
def coindScalarConst : Rep.trivial k G k ⟶ coindScalars k H :=
  Rep.resCoindToHom H.subtype _ _ (𝟙 _)

/-- The norm on coinduced coefficients adds one value per coset. -/
def coindScalarSum [H.FiniteIndex] : coindScalars k H ⟶ Rep.trivial k G k := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  refine ConcreteCategory.ofHom (C := Rep k G) {
    toFun := fun f => ∑ q : G ⧸ H, cosetValue k H f q
    map_add' := ?_
    map_smul' := ?_
    isIntertwining' := ?_ }
  · intro f z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro c f
    change (∑ q : G ⧸ H, cosetValue k H (c • f) q) = c • ∑ q : G ⧸ H, cosetValue k H f q
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro g
    apply LinearMap.ext
    intro f
    change (∑ q : G ⧸ H, cosetValue k H ((coindScalars k H).ρ g f) q) =
      ∑ q : G ⧸ H, cosetValue k H f q
    calc
      _ = ∑ q : G ⧸ H, cosetValue k H f (g⁻¹ • q) := Finset.sum_congr rfl fun q _ => cosetValue_smul k H g f q
      _ = _ := Equiv.sum_comp (MulAction.toPerm g⁻¹) (cosetValue k H f)

theorem coindScalarConst_comp_sum [H.FiniteIndex] :
    (coindScalarConst k H ≫ coindScalarSum k H) = H.index • 𝟙 (Rep.trivial k G k) := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  change (∑ q : G ⧸ H, cosetValue k H (coindScalarConst k H c) q) = H.index • c
  have hq (q : G ⧸ H) : cosetValue k H (coindScalarConst k H c) q = c := by
    induction q using Quotient.inductionOn with
    | _ a => rfl
  simp only [hq, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card]
  rfl

/-- Restriction expressed through the coefficient adjunction and Shapiro's lemma. -/
def shapiroRestriction (n : ℕ) : groupCohomology (Rep.trivial k G k) n ⟶
    groupCohomology (Rep.trivial k H k) n :=
  (groupCohomology.functor k G n).map (coindScalarConst k H) ≫
    (groupCohomology.coindIso (Rep.trivial k H k) n).hom

/-- Additive transfer, calculated by summing coinduced coefficients. -/
def shapiroTransfer [H.FiniteIndex] (n : ℕ) : groupCohomology (Rep.trivial k H k) n ⟶
    groupCohomology (Rep.trivial k G k) n :=
  (groupCohomology.coindIso (Rep.trivial k H k) n).inv ≫
    (groupCohomology.functor k G n).map (coindScalarSum k H)

theorem shapiroRestriction_comp_transfer [H.FiniteIndex] (n : ℕ) :
    (shapiroRestriction k H n ≫ shapiroTransfer k H n) = H.index • 𝟙 _ := by
  unfold shapiroRestriction shapiroTransfer
  erw [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, coindScalarConst_comp_sum]
  change (HomologicalComplex.homologyFunctor _ _ n).map
    ((groupCohomology.cochainsFunctor k G).map (H.index • 𝟙 _)) = _
  rw [(groupCohomology.cochainsFunctor k G).map_nsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

section
open Abelian Limits
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [Abelian C] [Abelian D]
  [EnoughProjectives C] [HasExt.{u} C] [HasExt.{u} D]
variable (F : C ⥤ D) (U : D ⥤ C) [F.Additive] [U.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Naturality of a transformation out of the identity on both endpoints of an
extension. Dimension shifting reduces the statement to naturality for short exact sequences. -/
theorem mapExt_unit_naturality (η : 𝟭 C ⟶ F ⋙ U) {X Y : C} {n : ℕ} (e : Ext X Y n) :
    e.comp (Ext.mk₀ (η.app Y)) (add_zero _) =
      (Ext.mk₀ (η.app X)).comp ((e.mapExactFunctor F).mapExactFunctor U) (zero_add _) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg Ext.mk₀ (η.naturality f)
  | succ n ih =>
    let P : ProjectivePresentation X := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (kernel.condition P.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have : Projective S.X₂ := P.projective
    obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ hS Y e
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    rw [← hv, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.comp_assoc_of_third_deg_zero, ih]
    rw [← Ext.comp_assoc_of_second_deg_zero]
    erw [Ext.mapExactFunctor_extClass F hS, Ext.mapExactFunctor_extClass U (hS.map_of_exact F)]
    have h := hS.extClass_naturality ((hS.map_of_exact F).map_of_exact U) (S.mapNatTrans η)
    rw [show hS.extClass.comp (Ext.mk₀ (η.app S.X₁)) (add_zero 1) =
      (Ext.mk₀ (η.app S.X₃)).comp ((hS.map_of_exact F).map_of_exact U).extClass (zero_add 1) from h]
    apply Ext.comp_assoc
    omega

theorem transfer_projection_aux (η : 𝟭 C ⟶ F ⋙ U) (T : C) (ε : U.obj (F.obj T) ⟶ T)
    {a b : ℕ} (x : Ext T T a) (y : Ext (F.obj T) (F.obj T) b) :
    ((Ext.mk₀ (η.app T)).comp (((x.mapExactFunctor F).comp y rfl).mapExactFunctor U)
      (zero_add _)).comp (Ext.mk₀ ε) (add_zero _) =
      x.comp (((Ext.mk₀ (η.app T)).comp (y.mapExactFunctor U) (zero_add _)).comp
        (Ext.mk₀ ε) (add_zero _)) rfl := by
  rw [Ext.mapExactFunctor_comp, ← Ext.comp_assoc (Ext.mk₀ (η.app T)) _ _ (zero_add a) rfl
    (by simp), ← mapExt_unit_naturality, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero]


end

open Abelian Limits

local instance transferHasExt (J : Type u) [Group J] : HasExt.{u} (Rep.{u} k J) :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k J)

local instance : (Rep.coindFunctor.{u} k H.subtype).Additive where
  map_add := by intros; rfl

local instance : PreservesFiniteColimits (Rep.coindFunctor.{u} k H.subtype) := by
  let F := Rep.coindFunctor.{u} k H.subtype
  have : F.PreservesHomology := F.preservesHomology_of_preservesEpis_and_kernels
  exact F.preservesFiniteColimits_of_preservesHomology

/-- Corestriction on Yoneda extensions: coinduce the extension, pull back along the
constant functions, and push out along the sum over cosets. -/
def yonedaTransfer [H.FiniteIndex] (n : ℕ) :
    Ext (Rep.trivial k H k) (Rep.trivial k H k) n →+
      Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  ((Ext.mk₀ (coindScalarSum k H)).postcomp _ (add_zero _)).comp <|
    ((Ext.mk₀ (coindScalarConst k H)).precomp _ (zero_add _)).comp <|
      (Rep.coindFunctor.{u} k H.subtype).mapExtAddHom _ _ n

/-- The projection formula for homogeneous Yoneda classes. -/
theorem yonedaTransfer_projection [H.FiniteIndex] {a b : ℕ}
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) a)
    (y : Ext (Rep.trivial k H k) (Rep.trivial k H k) b) :
    yonedaTransfer k H (a + b) ((x.mapExactFunctor (Rep.resFunctor H.subtype)).comp y rfl) =
      x.comp (yonedaTransfer k H b y) rfl :=
  transfer_projection_aux (Rep.resFunctor (k := k) H.subtype) (Rep.coindFunctor.{u} k H.subtype)
    (Rep.resCoindAdjunction.{u} k H.subtype).unit (Rep.trivial k G k) (coindScalarSum k H) x y

set_option maxHeartbeats 650000 in
/-- On the actual restriction of Yoneda extensions the transfer is multiplication by the index. -/
theorem yonedaTransfer_restriction [H.FiniteIndex] {n : ℕ}
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) n) :
    yonedaTransfer k H n (x.mapExactFunctor (Rep.resFunctor H.subtype)) = H.index • x := by
  let F := Rep.resFunctor (k := k) H.subtype
  let U := Rep.coindFunctor.{u} k H.subtype
  let η := (Rep.resCoindAdjunction.{u} k H.subtype).unit
  let T := Rep.trivial k G k
  change ((Ext.mk₀ (η.app T)).comp ((x.mapExactFunctor F).mapExactFunctor U) (zero_add n)).comp
    (Ext.mk₀ (coindScalarSum k H)) (add_zero n) = _
  rw [← mapExt_unit_naturality, Ext.comp_assoc_of_second_deg_zero]
  change x.comp ((Ext.mk₀ (coindScalarConst k H)).comp (Ext.mk₀ (coindScalarSum k H)) rfl) (add_zero n) = _
  rw [Ext.mk₀_comp_mk₀]
  rw [coindScalarConst_comp_sum, ← Nat.cast_smul_eq_nsmul k, Ext.mk₀_smul, Ext.comp_smul,
    Ext.comp_mk₀_id, Nat.cast_smul_eq_nsmul]

end
end OMA.EV

/- Inflating the cyclic two-extension -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian Bialgebra

universe u

/-- The data of a length-two extension with endpoints `X` and both middle terms `T`,
split into its two short exact sequences at the intermediate image. -/
structure TwoStepExtension {R : Type u} [Ring R] (X T : ModuleCat.{u} R) where
  I : ModuleCat.{u} R
  i : I ⟶ T
  ε : T ⟶ X
  j : X ⟶ T
  d : T ⟶ I
  iε : CategoryStruct.comp i ε = 0
  jd : CategoryStruct.comp j d = 0
  first : (ShortComplex.mk i ε iε).ShortExact
  second : (ShortComplex.mk j d jd).ShortExact

namespace TwoStepExtension

variable {R : Type u} [Ring R] {X T : ModuleCat.{u} R} (P : TwoStepExtension X T)

/-- The two-step Yoneda extension class. -/
def period : Ext X X 2 := P.first.extClass.comp P.second.extClass rfl

/-- Pullback to the first middle term detects precisely which classes lift along the first
connecting map. -/
theorem first_obstruction (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext X Y (n + 1)) :
    (Ext.mk₀ P.ε).comp x (zero_add _) = 0 ↔
      ∃ z : Ext P.I Y n, P.first.extClass.comp z (by omega) = x := by
  constructor
  · exact fun hx => Ext.contravariant_sequence_exact₃ P.first Y x hx (by omega)
  · rintro ⟨z, rfl⟩
    exact P.first.comp_extClass_assoc z (by omega)

/-- The residual obstruction lives in the same coefficient group for the second middle term.
Its vanishing for some lift is equivalent to divisibility by the period. -/
theorem period_divides_iff (Y : ModuleCat.{u} R) (n : ℕ) (x : Ext X Y (n + 2)) :
    (∃ y : Ext X Y n, P.period.comp y (by omega) = x) ↔
      ∃ z : Ext P.I Y (n + 1), P.first.extClass.comp z (by omega) = x ∧
        (Ext.mk₀ P.d).comp z (zero_add _) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨P.second.extClass.comp y (by omega), ?_, ?_⟩
    · exact (Ext.comp_assoc P.first.extClass P.second.extClass y rfl (by omega) (by omega)).symm
    · exact P.second.comp_extClass_assoc y (by omega)
  · rintro ⟨z, hz, hd⟩
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ P.second Y z hd (by omega : 1 + n = n + 1)
    refine ⟨y, ?_⟩
    exact (Ext.comp_assoc P.first.extClass P.second.extClass y rfl (by omega : 1 + n = n + 1)
      (by omega : 1 + 1 + n = n + 2)).trans ((congrArg (fun t : Ext P.I Y (n + 1) =>
        P.first.extClass.comp t (by omega : 1 + (n + 1) = n + 2)) hy).trans hz)

/-- The two obstructions are linear pullbacks to the same middle term, in adjacent degrees. -/
theorem obstruction_ranges (k : Type u) [Field k] [Algebra k R] (Y : ModuleCat.{u} R) (n : ℕ) :
    (P.second.extClass.precompOfLinear k Y (a := n) (b := n + 1) (by omega)).range =
        ((Ext.mk₀ P.d).precompOfLinear k Y (zero_add (n + 1))).ker ∧
      (P.first.extClass.precompOfLinear k Y (a := n + 1) (b := n + 2) (by omega)).range =
        ((Ext.mk₀ P.ε).precompOfLinear k Y (zero_add (n + 2))).ker := by
  constructor
  · ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact P.second.comp_extClass_assoc y (by omega)
    · intro hz
      exact Ext.contravariant_sequence_exact₃ P.second Y z hz (by omega)
  · ext x
    exact (P.first_obstruction Y (n + 1) x).symm

end TwoStepExtension

section Cokernels

variable {C V W Z B D : Type*} [Ring C]
  [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W] [AddCommGroup Z] [Module C Z]
  [AddCommGroup B] [Module C B] [AddCommGroup D] [Module C D]

/-- The canonical three-term sequence of cokernels of two composable maps. -/
theorem cokernel_comp_exact (f : V →ₗ[C] W) (g : W →ₗ[C] Z) :
    ∃ a : (W ⧸ f.range) →ₗ[C] Z ⧸ (g.comp f).range,
      ∃ b : (Z ⧸ (g.comp f).range) →ₗ[C] Z ⧸ g.range, Function.Exact a b ∧ Function.Surjective b := by
  let J := (g.comp f).range
  have hJ : J ≤ g.range := LinearMap.range_comp_le_range _ _
  let a : (W ⧸ f.range) →ₗ[C] (Z ⧸ J) := f.range.mapQ J g (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)
  let b : (Z ⧸ J) →ₗ[C] (Z ⧸ g.range) := J.mapQ g.range LinearMap.id hJ
  refine ⟨a, b, ?_, ?_⟩
  · intro t
    obtain ⟨x, rfl⟩ := J.mkQ_surjective t
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero g.range).mp hx
      refine ⟨f.range.mkQ w, ?_⟩
      exact congrArg J.mkQ hw
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := f.range.mkQ_surjective w
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero g.range).mpr ⟨y, rfl⟩
  · intro t
    obtain ⟨x, rfl⟩ := g.range.mkQ_surjective t
    exact ⟨J.mkQ x, rfl⟩

/-- The cokernel of the composite is an extension of one obstruction image by a quotient
of the other obstruction image. -/
theorem cokernel_layers_of_two_obstructions (f : V →ₗ[C] W) (g : W →ₗ[C] Z)
    (d : W →ₗ[C] B) (e : Z →ₗ[C] D) (hf : f.range = d.ker) (hg : g.range = e.ker) :
    ∃ a : d.range →ₗ[C] Z ⧸ (g.comp f).range,
      ∃ b : (Z ⧸ (g.comp f).range) →ₗ[C] e.range, Function.Exact a b ∧ Function.Surjective b := by
  obtain ⟨a, b, hab, hb⟩ := cokernel_comp_exact f g
  let u := (Submodule.quotEquivOfEq _ _ hf).trans d.quotKerEquivRange
  let v := (Submodule.quotEquivOfEq _ _ hg).trans e.quotKerEquivRange
  refine ⟨a.comp u.symm.toLinearMap, v.toLinearMap.comp b, ?_, v.surjective.comp hb⟩
  intro x
  change v (b x) = 0 ↔ ∃ y, a (u.symm y) = x
  rw [map_eq_zero_iff v v.injective, hab x]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨u z, by rw [u.symm_apply_apply]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨u.symm z, rfl⟩

/-- If the cokernels of two successive maps inject into Noetherian obstruction modules, their
composite has finitely generated cokernel. -/
theorem finite_cokernel_of_two_obstructions (f : V →ₗ[C] W) (g : W →ₗ[C] Z)
    (d : W →ₗ[C] B) (e : Z →ₗ[C] D) [IsNoetherian C B] [IsNoetherian C D]
    (hf : f.range = d.ker) (hg : g.range = e.ker) :
    Module.Finite C (Z ⧸ (g.comp f).range) := by
  obtain ⟨a, b, hab, hb⟩ := cokernel_layers_of_two_obstructions f g d e hf hg
  exact Module.Finite.of_exact hab hb

end Cokernels

/-- In each degree the cokernel of multiplication by the splice is an extension of a subspace
of `Ext T Y (n + 2)` by a quotient of a subspace of `Ext T Y (n + 1)`. -/
theorem TwoStepExtension.period_cokernel_layers {R k : Type u} [Field k] [Ring R] [Algebra k R]
    {X T : ModuleCat.{u} R} (P : TwoStepExtension X T) (Y : ModuleCat.{u} R) (n : ℕ) :
    ∃ U : Submodule k (Ext T Y (n + 1)), ∃ W : Submodule k (Ext T Y (n + 2)),
      ∃ a : U →ₗ[k] Ext X Y (n + 2) ⧸
        (P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega)).range,
      ∃ b : (Ext X Y (n + 2) ⧸
        (P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega)).range) →ₗ[k] W,
          Function.Exact a b ∧ Function.Surjective b := by
  let f := P.second.extClass.precompOfLinear k Y (a := n) (b := n + 1) (by omega)
  let g := P.first.extClass.precompOfLinear k Y (a := n + 1) (b := n + 2) (by omega)
  have hm : P.period.precompOfLinear k Y (a := n) (b := n + 2) (by omega) = g.comp f := by
    ext x
    exact Ext.comp_assoc P.first.extClass P.second.extClass x rfl (by omega) (by omega)
  rw [hm]
  obtain ⟨hf, hg⟩ := P.obstruction_ranges k Y n
  exact ⟨_, _, cokernel_layers_of_two_obstructions f g _ _ hf hg⟩

section Inflation

variable (k : Type u) [Field k] {G Q : Type u} [Group G] [Group Q] (φ : G →* Q)

/-- Inflating the regular representation of the quotient gives the permutation module
`k[Q]` over `k[G]`. -/
abbrev inflatedRegular : ModuleCat.{u} (MonoidAlgebra k G) :=
  (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k φ)).obj
    (ModuleCat.of (MonoidAlgebra k Q) (MonoidAlgebra k Q))

theorem counit_map_group (x : MonoidAlgebra k G) :
    counitAlgHom k (MonoidAlgebra k Q) (MonoidAlgebra.mapDomainRingHom k φ x) =
      counitAlgHom k (MonoidAlgebra k G) x := by
  have h : (counitAlgHom k (MonoidAlgebra k Q)).comp (MonoidAlgebra.mapDomainAlgHom k k φ) =
      counitAlgHom k (MonoidAlgebra k G) := by ext; simp
  exact DFunLike.congr_fun h x

theorem inflate_trivial_eq :
    (ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k φ)).obj
      (trivialModuleCat k (MonoidAlgebra k Q)) = trivialModuleCat k (MonoidAlgebra k G) := by
  apply congrArg (fun m : Module (MonoidAlgebra k G) k => @ModuleCat.of _ _ k _ m)
  apply Module.ext'
  intro r a
  exact congrArg (fun c : k => HMul.hMul (α := k) (β := k) c a) (counit_map_group k φ r)

theorem shortExact_restrict {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (C : ShortComplex (ModuleCat.{u} S)) (h : C.ShortExact) :
    (C.map (ModuleCat.restrictScalars f)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.moduleCat_exact_iff _).mpr ((ShortComplex.moduleCat_exact_iff C).mp h.exact)
  · exact (ModuleCat.mono_iff_injective _).2 h.moduleCat_injective_f
  · exact (ModuleCat.epi_iff_surjective _).2 h.moduleCat_surjective_g

/-- Pulling the cyclic augmentation and norm sequences back along `φ` constructs the extension
with both middle terms equal to the inflated regular module. In particular one can take `φ` to be
the quotient map by a normal subgroup of prime index. -/
def inflatedCyclicExtension [Finite Q] [IsCyclic Q] :
    TwoStepExtension (trivialModuleCat k (MonoidAlgebra k G)) (inflatedRegular k φ) := by
  classical
  letI := IsCyclic.commGroup (α := Q)
  letI := Fintype.ofFinite Q
  let g := Classical.choose (IsCyclic.exists_generator (α := Q))
  let hg := Classical.choose_spec (IsCyclic.exists_generator (α := Q))
  let f := MonoidAlgebra.mapDomainRingHom k φ
  let F := ModuleCat.restrictScalars f
  rw [← inflate_trivial_eq k φ]
  let S := cyclicAugSeq k Q g hg
  let T := cyclicNormSeq k Q g hg
  exact {
    I := F.obj (cyclicImg k Q g)
    i := F.map S.f
    ε := F.map S.g
    j := F.map T.f
    d := F.map T.g
    iε := by rw [← F.map_comp, S.zero, F.map_zero]
    jd := by rw [← F.map_comp, T.zero, F.map_zero]
    first := shortExact_restrict f S (cyclicAugSeq_exact k Q g hg)
    second := shortExact_restrict f T (cyclicNormSeq_exact k Q g hg) }

/-- At prime index the cyclic quotient hypothesis is automatic. -/
def primeIndexExtension [Finite G] (H : Subgroup G) [H.Normal] (h : H.index.Prime) :
    TwoStepExtension (trivialModuleCat k (MonoidAlgebra k G))
      (inflatedRegular k (QuotientGroup.mk' H)) := by
  letI : Fact H.index.Prime := ⟨h⟩
  letI : IsCyclic (G ⧸ H) := isCyclic_of_prime_card H.index_eq_card.symm
  exact inflatedCyclicExtension k (QuotientGroup.mk' H)

end Inflation

end OMA.EV

end

/- Adjunction on extensions and the permutation representation -/

namespace OMA.EV

open CategoryTheory Limits Abelian

section ExtAdjunction

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- Restriction followed by pullback along the unit of the adjunction. -/
noncomputable def extAdjunctionMap (X : C) (Y : D) (n : ℕ) :
    Ext (L.obj X) Y n →+ Ext X (R.obj Y) n :=
  ((Ext.mk₀ (adj.unit.app X)).precomp (R.obj Y) (zero_add n)).comp (R.mapExtAddHom _ _ n)

/-- Adjunction on extensions respects the right action by Yoneda composition. -/
theorem extAdjunctionMap_comp {X : C} {Y Z : D} {n m l : ℕ}
    (a : Ext (L.obj X) Y n) (b : Ext Y Z m) (h : n + m = l) :
    extAdjunctionMap adj X Z l (a.comp b h) =
      (extAdjunctionMap adj X Y n a).comp (b.mapExactFunctor R) h := by
  change (Ext.mk₀ _).comp ((a.comp b h).mapExactFunctor R) (zero_add l) = _
  rw [Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add n) h (by lia)).symm

theorem extAdjunctionMap_mk₀ {X : C} {Y : D} (g : L.obj X ⟶ Y) :
    extAdjunctionMap adj X Y 0 (Ext.mk₀ g) = Ext.mk₀ (adj.homEquiv X Y g) := by
  change (Ext.mk₀ _).comp ((Ext.mk₀ g).mapExactFunctor R) rfl = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_unit]

/-- An exact right adjoint preserving injective objects gives adjunction in every Ext degree. -/
theorem extAdjunctionMap_bijective [EnoughInjectives D] [R.PreservesInjectiveObjects]
    (X : C) (Y : D) (n : ℕ) : Function.Bijective (extAdjunctionMap adj X Y n) := by
  induction n generalizing Y with
  | zero =>
    have h : extAdjunctionMap adj X Y 0 ∘ Ext.mk₀ = Ext.mk₀ ∘ (adj.homEquiv X Y) :=
      funext (extAdjunctionMap_mk₀ adj)
    apply (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective (L.obj X) Y)).mp
    rw [h]
    exact (Ext.mk₀_bijective _ _).comp (adj.homEquiv X Y).bijective
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι Y))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
    have hR := hS.map_of_exact R
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under Y))
    have : Injective ((S.map R).X₂) := R.injective_obj S.X₂
    apply AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
      ((Ext.mk₀ S.g).postcomp (L.obj X) (add_zero n)) (hS.extClass.postcomp (L.obj X) rfl)
      ((Ext.mk₀ (R.map S.g)).postcomp X (add_zero n)) (hR.extClass.postcomp X rfl)
      (extAdjunctionMap adj X S.X₂ n) (extAdjunctionMap adj X S.X₃ n)
    · ext a
      change ((extAdjunctionMap adj X S.X₂ n) a).comp (Ext.mk₀ (R.map S.g)) (add_zero n) =
        (extAdjunctionMap adj X S.X₃ n) (a.comp (Ext.mk₀ S.g) (add_zero n))
      simpa only [Ext.mapExactFunctor_mk₀] using
        (extAdjunctionMap_comp adj a (Ext.mk₀ S.g) (add_zero n)).symm
    · ext a
      change ((extAdjunctionMap adj X S.X₃ n) a).comp hR.extClass rfl =
        (extAdjunctionMap adj X S.X₁ (n+1)) (a.comp hS.extClass rfl)
      rw [← Ext.mapExactFunctor_extClass R hS]
      exact (extAdjunctionMap_comp adj a hS.extClass rfl).symm
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hS n (n+1) rfl)
    · exact (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.covariant_sequence_exact₃' _ hR n (n+1) rfl)
    · exact (ih _).surjective
    · exact ih _
    · intro e
      exact Ext.covariant_sequence_exact₁ _ hS e (Ext.eq_zero_of_injective _) rfl
    · intro e
      exact Ext.covariant_sequence_exact₁ _ hR e (Ext.eq_zero_of_injective _) rfl

/-- The degreewise Shapiro equivalence for a linear adjunction. -/
noncomputable def extAdjunctionLinearEquiv (k : Type*) [CommRing k]
    [Linear k C] [Linear k D] [R.Linear k] [EnoughInjectives D] [R.PreservesInjectiveObjects]
    (X : C) (Y : D) (n : ℕ) : Ext (L.obj X) Y n ≃ₗ[k] Ext X (R.obj Y) n :=
  LinearEquiv.ofBijective (((Ext.mk₀ (adj.unit.app X)).precompOfLinear k (R.obj Y) (zero_add n)).comp
    (R.mapExtLinearMap k (L.obj X) Y n)) (extAdjunctionMap_bijective adj X Y n)

end ExtAdjunction

section Induced

universe a

variable {k G : Type a} [Field k] [Group G] (S : Subgroup G) [S.FiniteIndex]

local instance shapiroHasExt (M : Type a) [Group M] : HasExt.{a} (Rep.{a} k M) :=
  hasExt_of_enoughProjectives.{a} (Rep.{a} k M)

local instance shapiroEnoughInjectives : EnoughInjectives (Rep.{a} k G) :=
  (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).enoughInjectives_iff.mpr inferInstance

local instance shapiroResInjectives : (Rep.resFunctor.{a} (k := k) S.subtype).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Rep.indResAdjunction.{a} k S.subtype)

/-- Shapiro's equivalence with the induced module in the contravariant argument. -/
noncomputable def indShapiroEquiv (X : Rep.{a} k S) (Y : Rep.{a} k G) (n : ℕ) :
    Ext (Rep.ind S.subtype X) Y n ≃ₗ[k] Ext X (Rep.res S.subtype Y) n :=
  extAdjunctionLinearEquiv (L := Rep.indFunctor.{a} k S.subtype)
    (R := Rep.resFunctor.{a} (k := k) S.subtype) (Rep.indResAdjunction.{a} k S.subtype) k X Y n

/-- Postcomposing against a class over the large group acts on the subgroup side by restriction. -/
theorem indShapiroEquiv_comp {X : Rep.{a} k S} {Y Z : Rep.{a} k G} {i j : ℕ}
    (x : Ext (Rep.ind S.subtype X) Y i) (z : Ext Y Z j) :
    indShapiroEquiv S X Z (i + j) (x.comp z rfl) =
      (indShapiroEquiv S X Y i x).comp (z.mapExactFunctor (Rep.resFunctor S.subtype)) rfl :=
  extAdjunctionMap_comp (Rep.indResAdjunction.{a} k S.subtype) x z rfl

variable [S.Normal]

noncomputable abbrev quotientRegularRep : Rep.{a} k G :=
  Rep.ofModuleMonoidAlgebra.obj
    ((ModuleCat.restrictScalars (MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S))).obj
      (ModuleCat.of (MonoidAlgebra k (G ⧸ S)) (MonoidAlgebra k (G ⧸ S))))

abbrev quotientCoe (a : quotientRegularRep (k := k) S) : MonoidAlgebra k (G ⧸ S) := a

/-- Identify the inflated regular module of the quotient with the representation coinduced
from the trivial module. A group-algebra element is sent to its coefficient at the inverse coset. -/
noncomputable def quotientCoindHom : quotientRegularRep (k := k) S ⟶
    Rep.coind S.subtype (Rep.trivial k S k) := ConcreteCategory.ofHom (C := Rep k G) {
  toFun a := ⟨fun g => (quotientCoe S a).coeff ((QuotientGroup.mk' S g)⁻¹), by
    intro h g
    change (quotientCoe S a).coeff ((QuotientGroup.mk' S (h.val * g))⁻¹) = _
    rw [map_mul, show QuotientGroup.mk' S h.val = 1 from (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' c a := by
    apply Subtype.ext
    ext g
    change ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S)
      (algebraMap k (MonoidAlgebra k G) c)) * (quotientCoe S a)).coeff _ = _
    simp
  isIntertwining' g := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    ext h
    change ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' S)
      (MonoidAlgebra.single g 1)) * (quotientCoe S a)).coeff
      ((QuotientGroup.mk' S h)⁻¹) = (quotientCoe S a).coeff
      ((QuotientGroup.mk' S (h*g))⁻¹)
    simp }

/-- The inflated quotient regular representation is induced from the subgroup's trivial module. -/
noncomputable def quotientIndTrivialIso :
    quotientRegularRep (k := k) S ≅ Rep.ind S.subtype (Rep.trivial k S k) := by
  classical
  let f := quotientCoindHom (k := k) S
  have hinj : Function.Injective f.hom := by
    intro a b h
    apply MonoidAlgebra.ext
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective S q
    have e := congrArg (fun y : Rep.coind S.subtype (Rep.trivial k S k) => y.val g⁻¹) h
    change (quotientCoe S a).coeff ((QuotientGroup.mk' S g⁻¹)⁻¹) =
      (quotientCoe S b).coeff ((QuotientGroup.mk' S g⁻¹)⁻¹) at e
    simpa using e
  have hsurj : Function.Surjective f.hom := by
    intro y
    let u : G ⧸ S → k := Quotient.lift (fun g : G => y.val g⁻¹) (by
      intro a b hab
      let t : S := ⟨(a⁻¹ * b)⁻¹, S.inv_mem (QuotientGroup.leftRel_apply.mp hab)⟩
      have e := y.property t a⁻¹
      change y.val ((a⁻¹ * b)⁻¹ * a⁻¹) = y.val a⁻¹ at e
      simpa [mul_assoc] using e.symm)
    let a : MonoidAlgebra k (G ⧸ S) := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm u)
    refine ⟨a, Subtype.ext <| funext fun g => ?_⟩
    change (Finsupp.equivFunOnFinite.symm u) ((QuotientGroup.mk' S g)⁻¹) = y.val g
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, ← map_inv]
    change y.val g⁻¹⁻¹ = y.val g
    simp
  have : Mono f := (Rep.mono_iff_injective f).mpr hinj
  have : Epi f := (Rep.epi_iff_surjective f).mpr hsurj
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f ≪≫ (Rep.indCoindIso (Rep.trivial k S k)).symm

end Induced

end OMA.EV

/- Composition across all degrees -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

noncomputable section

universe u

variable {A : Type u} [Ring A]
abbrev TotalExt (X Y : ModuleCat.{u} A) := ⨁ n, Ext X Y n

variable {X Y Z W : ModuleCat.{u} A}

/-- Composition with both arguments allowed to be inhomogeneous. -/
def totalYoneda : TotalExt X Y →+ TotalExt Y Z →+ TotalExt X Z :=
  DirectSum.toAddMonoid fun i => AddMonoidHom.flip <|
    DirectSum.toAddMonoid fun j => AddMonoidHom.flip <|
      (DirectSum.of _ (i+j)).compHom.comp (Ext.bilinearComp X Y Z i j (i+j) rfl)

theorem totalYoneda_of {i j : ℕ} (a : Ext X Y i) (b : Ext Y Z j)
    {n : ℕ} (h : i + j = n) :
    totalYoneda (DirectSum.of _ i a) (DirectSum.of _ j b) = DirectSum.of _ n (a.comp b h) := by
  subst n
  simp [totalYoneda]

theorem totalYoneda_assoc (a : TotalExt X Y) (b : TotalExt Y Z) (c : TotalExt Z W) :
    totalYoneda (totalYoneda a b) c = totalYoneda a (totalYoneda b c) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | of j y =>
      induction c using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | of l z =>
        rw [totalYoneda_of x y rfl, totalYoneda_of y z rfl,
          totalYoneda_of _ z rfl, totalYoneda_of x _ (Nat.add_assoc i j l).symm,
          Ext.comp_assoc x y z rfl rfl rfl]

theorem totalYoneda_mul (a b : TotalExt X X) : totalYoneda a b = a*b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_mul]
  | of i x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb, mul_add]
    | of j y => exact (totalYoneda_of x y rfl).trans (DirectSum.of_mul_of x y).symm

theorem totalYoneda_one (a : TotalExt X Y) :
    totalYoneda a (1 : TotalExt Y Y) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of i x =>
    rw [DirectSum.one_def, Ext.gOne_eq, totalYoneda_of x _ (add_zero i), Ext.comp_mk₀_id]

/-- A commutative coefficient ring acts on the target of extensions by postcomposition. -/
abbrev yonedaTargetModule (C : Type*) [CommRing C] (X Y : ModuleCat.{u} A)
    [Algebra C (TotalExt Y Y)] : Module C (TotalExt X Y) where
  smul c x := totalYoneda x (algebraMap C _ c)
  one_smul x := by
    change totalYoneda x (algebraMap C _ 1) = x
    rw [map_one, totalYoneda_one]
  mul_smul a b x := by
    change totalYoneda x (algebraMap C _ (a*b)) =
      totalYoneda (totalYoneda x (algebraMap C _ b)) (algebraMap C _ a)
    rw [mul_comm a b, map_mul, ← totalYoneda_mul, totalYoneda_assoc]
  smul_zero c := by change totalYoneda 0 (algebraMap C _ c) = 0; simp
  smul_add c x y := by change totalYoneda (x+y) _ = _; rw [map_add]; rfl
  add_smul c d x := by change totalYoneda x (algebraMap C _ (c+d)) = _; rw [map_add, map_add]; rfl
  zero_smul x := by change totalYoneda x (algebraMap C _ 0) = 0; rw [map_zero, map_zero]

/-- Precomposition is linear for the action on the target. -/
def totalYonedaPre (C : Type*) [CommRing C] [Algebra C (TotalExt Z Z)] (a : TotalExt X Y) :
    letI := yonedaTargetModule C X Z
    letI := yonedaTargetModule C Y Z
    TotalExt Y Z →ₗ[C] TotalExt X Z := by
  letI := yonedaTargetModule C X Z
  letI := yonedaTargetModule C Y Z
  exact { totalYoneda a with map_smul' := fun c b => (totalYoneda_assoc a b (algebraMap C _ c)).symm }

/-- Composition with a degree-zero morphism can be read component by component. -/
theorem totalYoneda_zero_apply (f : X ⟶ Y) (b : TotalExt Y Z) (n : ℕ) :
    totalYoneda (DirectSum.of _ 0 (Ext.mk₀ f)) b n = (Ext.mk₀ f).comp (b n) (zero_add _) := by
  have H : totalYoneda (DirectSum.of _ 0 (Ext.mk₀ f)) =
      DirectSum.map (fun m => (Ext.mk₀ f).precomp Z (zero_add m)) := by
    apply DirectSum.addHom_ext
    intro j y
    rw [DirectSum.map_of]
    exact totalYoneda_of _ y (zero_add j)
  rw [H]
  rfl

/-- Exactness after passing from the contravariant long exact sequence to direct sums.
The zero-degree endpoint uses surjectivity of the arrow onto the quotient. -/
theorem totalYoneda_exact {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) (Z : ModuleCat.{u} A) (x : TotalExt S.X₃ Z) :
    totalYoneda (DirectSum.of _ 0 (Ext.mk₀ S.g)) x = 0 ↔
    ∃ y : TotalExt S.X₁ Z, totalYoneda (DirectSum.of _ 1 hS.extClass) y = x := by
  classical
  have : Epi S.g := hS.epi_g
  constructor
  · intro hx
    have hz (n : ℕ) : (Ext.mk₀ S.g).comp (x n) (zero_add n) = 0 := by
      rw [← totalYoneda_zero_apply, hx]
      rfl
    have hcomp (n : ℕ) : ∃ y : TotalExt S.X₁ Z,
        totalYoneda (DirectSum.of _ 1 hS.extClass) y = DirectSum.of _ n (x n) := by
      cases n with
      | zero =>
        have : x 0 = 0 := Ext.precomp_mk₀_injective_of_epi Z S.g
          (show (Ext.mk₀ S.g).precomp Z _ (x 0) = (Ext.mk₀ S.g).precomp Z _ 0 from
            (hz 0).trans (map_zero _).symm)
        exact ⟨0, by rw [this, map_zero, map_zero]⟩
      | succ n =>
        obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₃ hS Z _ (hz (n+1)) (Nat.add_comm 1 n)
        exact ⟨DirectSum.of _ n b, by rw [totalYoneda_of _ b (Nat.add_comm 1 n), hb]⟩
    choose y hy using hcomp
    exact ⟨∑ n ∈ x.support, y n, by simp only [map_sum, hy, DirectSum.sum_support_of]⟩
  · rintro ⟨y, rfl⟩
    rw [← totalYoneda_assoc, totalYoneda_of _ _ (zero_add 1), hS.comp_extClass, map_zero,
      map_zero, AddMonoidHom.zero_apply]

end
end OMA.EV

/- Coefficient actions on total extensions -/

noncomputable section

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u v

variable {A : Type u} [Ring A] {B : Type v} [Ring B]
variable {X Y : ModuleCat.{u} A} {U V : ModuleCat.{v} B}

/-- Compatibility with postcomposition can be checked on pairs of homogeneous classes. -/
theorem totalShapiro_postcomp (e : ∀ n, Ext X Y n ≃+ Ext U V n)
    (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (x : TotalExt X Y) (z : TotalExt Y Y) :
    DirectSum.congrAddEquiv e (totalYoneda x z) =
      totalYoneda (DirectSum.congrAddEquiv e x) (DirectSum.map r z) := by
  change DirectSum.map (fun n => (e n).toAddMonoidHom) (totalYoneda x z) =
    totalYoneda (DirectSum.map (fun n => (e n).toAddMonoidHom) x) (DirectSum.map r z)
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add, AddMonoidHom.add_apply] using congrArg₂ (· + ·) hx hy
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z t hz ht => simpa only [map_add] using congrArg₂ (· + ·) hz ht
    | of j b => simp only [totalYoneda_of a b rfl, DirectSum.map_of,
        AddEquiv.coe_toAddMonoidHom, totalYoneda_of (e i a) (r j b) rfl, he]

/-- Totalize a degreewise Shapiro equivalence. The scalars on the two sides are required
to correspond under restriction; the coefficient ring itself need not be concentrated in one
cohomological degree. -/
def totalShapiroLinearEquiv (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext U V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) :
    letI := yonedaTargetModule C X Y
    letI := yonedaTargetModule C U V
    TotalExt X Y ≃ₗ[C] TotalExt U V := by
  letI := yonedaTargetModule C X Y
  letI := yonedaTargetModule C U V
  exact {
    toAddEquiv := DirectSum.congrAddEquiv e
    map_smul' c x := (totalShapiro_postcomp e r he x (algebraMap C _ c)).trans
      (congrArg (totalYoneda (DirectSum.congrAddEquiv e x)) (hc c)) }

/-- On the endomorphism algebra, postcomposition by central scalars agrees with the original
algebra's scalar action. -/
theorem yonedaTargetModule_self_eq (C : Type*) [CommRing C] (V : ModuleCat.{v} B)
    [Algebra C (TotalExt V V)] :
    yonedaTargetModule C V V = (inferInstance : Module C (TotalExt V V)) := by
  apply Module.ext'
  intro c x
  exact (totalYoneda_mul x (algebraMap C _ c)).trans
    ((Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm)

/-- Transfer Noetherianity from the subgroup cohomology algebra to the extension module
over the larger group. -/
theorem totalShapiro_isNoetherian (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext V V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) [hn : IsNoetherian C (TotalExt V V)] :
    letI := yonedaTargetModule C X Y
    IsNoetherian C (TotalExt X Y) := by
  let := yonedaTargetModule C X Y
  let E := totalShapiroLinearEquiv C e r he hc
  have h : @IsNoetherian C (TotalExt V V) _ _ (yonedaTargetModule C V V) := by
    rw [yonedaTargetModule_self_eq]
    exact hn
  let := yonedaTargetModule C V V
  exact isNoetherian_of_linearEquiv E.symm

/-- Identify restriction on a total Ext group from its values on homogeneous inputs.
This converts compatibility with a bundled restriction homomorphism into the scalar condition
of `totalShapiroLinearEquiv`. -/
theorem map_eq_of_homogeneous_restriction (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (ρ : TotalExt Y Y →+ TotalExt V V)
    (hρ : ∀ n (z : Ext Y Y n), ρ (DirectSum.of _ n z) = DirectSum.of _ n (r n z)) :
    DirectSum.map r = ρ := by
  apply DirectSum.addHom_ext
  intro i x
  exact (DirectSum.map_of r i x).trans (hρ i x).symm

/-- Finite generation can be transported along total Shapiro without a Noetherian hypothesis. -/
theorem totalShapiro_moduleFinite (C : Type*) [CommRing C]
    [Algebra C (TotalExt Y Y)] [Algebra C (TotalExt V V)]
    (e : ∀ n, Ext X Y n ≃+ Ext V V n) (r : ∀ n, Ext Y Y n →+ Ext V V n)
    (he : ∀ i j (a : Ext X Y i) (b : Ext Y Y j),
      e (i + j) (a.comp b rfl) = (e i a).comp (r j b) rfl)
    (hc : ∀ c : C, DirectSum.map r (algebraMap C (TotalExt Y Y) c) =
      algebraMap C (TotalExt V V) c) [hf : Module.Finite C (TotalExt V V)] :
    letI := yonedaTargetModule C X Y
    Module.Finite C (TotalExt X Y) := by
  let := yonedaTargetModule C X Y
  let E := totalShapiroLinearEquiv C e r he hc
  have h : @Module.Finite C (TotalExt V V) _ _ (yonedaTargetModule C V V) := by
    rw [yonedaTargetModule_self_eq]
    exact hf
  let := yonedaTargetModule C V V
  exact Module.Finite.equiv E.symm

end OMA.EV

end

/- Lifting generators from the quotient by a positive-degree class -/

namespace OMA.EV

open scoped DirectSum
noncomputable section

variable {k : Type*} [Field k] {D : ℕ → Type*} [∀ i, AddCommGroup (D i)]
    [DirectSum.GRing D] [∀ i, Module k (D i)] [DirectSum.GAlgebra k D]

abbrev piece (n : ℕ) : (⨁ i, D i) →ₗ[k] (⨁ i, D i) :=
  (DirectSum.lof k _ D n).comp (DirectSum.component k _ D n)

omit [DirectSum.GRing D] [DirectSum.GAlgebra k D] in
theorem piece_self (n : ℕ) (x : D n) :
    piece (k := k) n (DirectSum.of D n x) = DirectSum.of D n x :=
  congrArg (DirectSum.of D n) (DirectSum.of_eq_same n x)

theorem piece_of_mem (S : Subalgebra k (⨁ i, D i)) {j : ℕ} {a : D j}
    (ha : DirectSum.of D j a ∈ S) (n : ℕ) : piece (k := k) n (DirectSum.of D j a) ∈ S := by
  obtain rfl | hj := eq_or_ne j n
  · rwa [piece_self]
  · change DirectSum.of D n (DirectSum.of D j a n) ∈ S
    rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
    exact S.zero_mem

/-- Elements whose homogeneous components all belong to a specified subalgebra. -/
def componentSubalgebra (S : Subalgebra k (⨁ i, D i)) : Subalgebra k (⨁ i, D i) where
  carrier := {x | ∀ n, piece (k := k) n x ∈ S}
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, DirectSum.one_def,
      ← DirectSum.lof_eq_of k, ← map_smul, DirectSum.lof_eq_of]
    apply piece_of_mem
    rw [← DirectSum.lof_eq_of k, map_smul, DirectSum.lof_eq_of, ← DirectSum.one_def]
    exact S.smul_mem S.one_mem c
  zero_mem' n := by simp
  one_mem' := by rw [DirectSum.one_def]; exact piece_of_mem S (by rw [← DirectSum.one_def]; exact S.one_mem)
  add_mem' hx hy n := by rw [map_add]; exact S.add_mem (hx n) (hy n)
  mul_mem' {x y} hx hy n := by
    classical
    rw [DirectSum.mul_eq_sum_support_ghas_mul, map_sum]
    apply S.sum_mem
    intro ij _
    apply piece_of_mem
    rw [← DirectSum.of_mul_of]
    exact S.mul_mem (hx ij.1) (hy ij.2)

/-- Finite-cokernel criterion for a graded algebra. The ring C of scalars may be inhomogeneous.
A finite list spanning the quotient by multiplication by v supplies the additional generators. -/
theorem finiteType_of_finite_period_quotient
    (C : Type*) [CommRing C] [Algebra k C] [Algebra C (⨁ n, D n)]
    [IsScalarTower k C (⨁ n, D n)] [Algebra.FiniteType k C]
    {d : ℕ} (hd : 0 < d) (v : D d)
    (hq : Module.Finite C ((⨁ n, D n) ⧸ LinearMap.range
      (LinearMap.mulLeft C (DirectSum.of D d v)))) : Algebra.FiniteType k (⨁ n, D n) := by
  classical
  let R := ⨁ n, D n
  let w : R := DirectSum.of D d v
  let L : Submodule C R := LinearMap.range (LinearMap.mulLeft C w)
  obtain ⟨a, ha⟩ := (inferInstance : Algebra.FiniteType k C).out
  obtain ⟨m, basisQ, hspan⟩ := @Module.Finite.exists_fin C (R ⧸ L) _ _ _ hq
  choose lifts hlifts using fun i => L.mkQ_surjective (basisQ i)
  let s := (insert w (a.image (algebraMap C R))) ∪ Finset.univ.image lifts
  let t := s.biUnion fun z => z.support.image fun n => DirectSum.of D n (z n)
  let S := Algebra.adjoin k (t : Set R)
  let U := componentSubalgebra S
  have hs {z : R} (hz : z ∈ s) : z ∈ U := by
    intro n
    by_cases hn : n ∈ z.support
    · exact Algebra.subset_adjoin (Finset.mem_biUnion.mpr
        ⟨z, hz, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩)
    · change DirectSum.of D n (z n) ∈ S
      rw [DFinsupp.notMem_support_iff.mp hn, map_zero]
      exact S.zero_mem
  have hcoeff (c : C) : algebraMap C R c ∈ U := by
    let f := IsScalarTower.toAlgHom k C R
    have hle : Algebra.adjoin k (a : Set C) ≤ U.comap f := by
      apply Algebra.adjoin_le
      intro b hb
      exact hs (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))
    exact hle (ha ▸ Algebra.mem_top)
  let V : Submodule C R :=
    { carrier := U
      zero_mem' := U.zero_mem
      add_mem' := U.add_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]; exact U.mul_mem (hcoeff c) hz }
  have htop : V.map L.mkQ = ⊤ := by
    apply top_unique
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨lifts i, hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      hlifts i⟩
  have hw : w ∈ S := by
    have := hs (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) d
    simpa only [w, piece_self] using this
  have hall (n : ℕ) (x : D n) : DirectSum.of D n x ∈ S := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let b := DirectSum.of D n x
      obtain ⟨u, hu, he⟩ := (show L.mkQ b ∈ V.map L.mkQ from htop ▸ Submodule.mem_top)
      obtain ⟨z, hz⟩ : b - u ∈ L := (Submodule.Quotient.eq L).mp he.symm
      have hdecomp : b = u + w * z := by
        change w * z = b - u at hz
        rw [hz, add_sub_cancel]
      have hadd : piece (k := k) n (w*z) ∈ S := by
        clear hdecomp hz
        induction z using DirectSum.induction_on with
        | zero => simp
        | add a b ha hb => rw [mul_add, map_add]; exact S.add_mem ha hb
        | of j y =>
          change piece (k := k) n (DirectSum.of D d v * DirectSum.of D j y) ∈ S
          by_cases hj : d + j = n
          · rw [DirectSum.of_mul_of]
            apply piece_of_mem
            rw [← DirectSum.of_mul_of]
            exact S.mul_mem hw (ih j (by omega) y)
          · rw [DirectSum.of_mul_of]
            change DirectSum.of D n (DirectSum.of D (d+j) _ n) ∈ S
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj), map_zero]
            exact S.zero_mem
      have hb : piece (k := k) n b ∈ S := hdecomp ▸ (by rw [map_add]; exact S.add_mem (hu n) hadd)
      simpa only [b, piece_self] using hb
  refine ⟨t, top_unique fun z hz => ?_⟩
  clear hz
  induction z using DirectSum.induction_on with
  | zero => exact S.zero_mem
  | of n x => exact hall n x
  | add x y hx hy => exact S.add_mem hx hy

end
end OMA.EV

/- Sylow restriction and induction on the order of a p-group -/

namespace OMA.EV

open Bialgebra

universe u

local instance restrictionHasExt (k' G' : Type u) [Field k'] [Group G'] :
    CategoryTheory.HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

/-- Restriction of the Yoneda algebra of the counit module to a subgroup. -/
noncomputable def cohomologyRestriction (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) :
    cohomologyRing k (MonoidAlgebra k G) →ₐ[k] cohomologyRing k (MonoidAlgebra k H) :=
  ((groupAlgebraCohomologyEquivRep k H).symm.toAlgHom.comp (repCohomologyRes H)).comp
    (groupAlgebraCohomologyEquivRep k G).toAlgHom

theorem cohomologyRestriction_injective (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (hi : (H.index : k) ≠ 0) :
    Function.Injective (cohomologyRestriction k H) :=
  (groupAlgebraCohomologyEquivRep k H).symm.injective.comp
    ((repCohomologyRes_injective H hi).comp (groupAlgebraCohomologyEquivRep k G).injective)

/-- Sylow descent only needs finiteness over central elements in the image of restriction. -/
theorem finiteType_of_sylow (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {G : Type u} [Group G] [Finite G] (P : Sylow p G)
    (hP : Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)))
    (hres : FiniteOverCentralImage (cohomologyRestriction k P.toSubgroup)) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) :=
  finiteType_of_finiteOverCentralImage _ (cohomologyRestriction_injective k P.toSubgroup
    (fun h => P.not_dvd_index ((CharP.cast_eq_zero_iff k p _).mp h))) hP hres

/-- A finite noncyclic p-group has a strictly smaller normal subgroup of index p. -/
theorem normal_step_subgroup {p : ℕ} [hp : Fact p.Prime]
    (P : Type u) [Group P] [Finite P] (hP : IsPGroup p P) (hn : ¬ IsCyclic P) :
    ∃ M : Subgroup P, M.Normal ∧ M.index = p ∧ Nat.card M < Nat.card P := by
  obtain ⟨n, hcard⟩ := hP.exists_card_eq
  cases n with
  | zero =>
    have ht : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    exact (hn (by infer_instance)).elim
  | succ n =>
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := P) p
      (show p ^ n ∣ Nat.card P by rw [hcard, pow_succ]; exact dvd_mul_right _ _)
    have hindex : M.index = p := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.out.pos (n := n))
      simpa only [hM, hcard, pow_succ'] using M.index_mul_card
    have hlarge : 1 < Nat.card P := by rw [hcard]; exact Nat.one_lt_pow (by omega) hp.out.one_lt
    have hmin := Nat.minFac_prime hlarge.ne'
    have hd := (Nat.minFac_dvd (Nat.card P)).trans (dvd_of_eq hcard)
    have hmin' : (Nat.card P).minFac = p := (Nat.prime_dvd_prime_iff_eq hmin hp.out).mp
      (hmin.dvd_of_dvd_pow hd)
    refine ⟨M, M.normal_of_index_eq_minFac_card (hindex.trans hmin'.symm), hindex, ?_⟩
    rw [hM, hcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)

/-- The modular induction step left to prove, stated only for a noncyclic p-group and a normal
subgroup with cyclic quotient of order p. -/
def PrimeIndexStep.{v} : Prop :=
  ∀ (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : Type v) [Group P] [Finite P], IsPGroup p P → ¬ IsCyclic P →
    ∀ (M : Subgroup P), M.Normal → M.index = p →
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k M)) →
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P))

/-- In the non-p-group case it suffices to find central coefficients in the Sylow restriction
image over which the cohomology of the Sylow subgroup is finite. -/
def SylowCentralFiniteness.{v} : Prop :=
  ∀ (k : Type v) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Type v) [Group G] [Finite G], p ∣ Nat.card G → ¬ IsPGroup p G →
    ∀ (P : Sylow p G), Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)) →
      FiniteOverCentralImage (cohomologyRestriction k P.toSubgroup)

theorem finiteType_pGroup (step : PrimeIndexStep.{u})
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : Type u) [Group P] [Finite P] (hP : IsPGroup p P) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k P)) := by
  by_cases hcyc : IsCyclic P
  · exact finiteType_of_isCyclic k P
  · obtain ⟨M, hN, hi, hlt⟩ := normal_step_subgroup P hP hcyc
    exact step k p P hP hcyc M hN hi (finiteType_pGroup step k p M (hP.to_subgroup M))
termination_by Nat.card P

/-- Conditional form of the requested theorem, with the Maschke, cyclic, induction and
injectivity arguments discharged. -/
theorem solution_of_primeIndex_and_sylow (step : PrimeIndexStep.{u})
    (central : SylowCentralFiniteness.{u}) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  intro k _ G _ _
  by_cases hz : (Nat.card G : k) = 0
  · let p := ringChar k
    have hd : p ∣ Nat.card G := (ringChar.spec k _).mp hz
    have hp : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right
      (fun he => Nat.card_pos.ne' (by simpa [he] using hd))⟩
    by_cases hG : IsPGroup p G
    · exact finiteType_pGroup step k p G hG
    · let P : Sylow p G := Classical.arbitrary _
      have hP := finiteType_pGroup step k p P P.isPGroup'
      exact finiteType_of_sylow k P hP (central k p G hd hG P hP)
  · exact finiteType_of_card_ne_zero k G hz

end OMA.EV

/- Common central coefficients for restriction -/

namespace OMA.EV

open scoped DirectSum
open Polynomial

section Parameters

variable {k : Type*} [Field k] (P H : ℕ → Type*) [∀ n, AddCommGroup (P n)]
  [∀ n, AddCommGroup (H n)] [DirectSum.GRing P] [DirectSum.GRing H]
  [∀ n, Module k (P n)] [∀ n, Module k (H n)] [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k H]
  (f : (⨁ n, P n) →ₐ[k] (⨁ n, H n))

/-- A degree-preserving map restricts to the subalgebras generated by even components. -/
def mapEvenSubalgebra (hf : ∀ n (x : P n), ∃ y : H n,
    f (DirectSum.of P n x) = DirectSum.of H n y) :
    evenSubalgebra (k := k) P →ₐ[k] evenSubalgebra (k := k) H :=
  (f.comp (evenSubalgebra (k := k) P).val).codRestrict _ fun x => by
    have h : evenSubalgebra (k := k) P ≤ (evenSubalgebra (k := k) H).comap f := by
      apply Algebra.adjoin_le
      rintro a ⟨n, hn, z, rfl⟩
      obtain ⟨y, hy⟩ := hf n z
      exact Algebra.subset_adjoin ⟨n, hn, y, hy⟩
    exact h x.property

/-- Scalar action on an associative ring furnished by a map into its center. -/
abbrev algebraOfCenterMap {C B : Type*} [CommRing C] [Ring B] [Algebra k C] [Algebra k B]
    (j : C →ₐ[k] Subalgebra.center k B) : Algebra C B :=
  ((Subalgebra.center k B).val.comp j).toRingHom.toAlgebra' fun c b =>
    ((Subalgebra.mem_center_iff.mp (j c).property) b).symm

/-- A finite set of norm-polynomial coefficients in the parent even ring gives a single
finite-type commutative parameter algebra. Its two central actions agree under restriction,
and the subgroup ring is finite over this algebra. -/
theorem exists_even_parameters [Algebra.FiniteType k (⨁ n, H n)]
    (hP : EvenClassesCommute P) (hH : EvenClassesCommute H)
    (hf : ∀ n (x : P n), ∃ y : H n, f (DirectSum.of P n x) = DirectSum.of H n y)
    (hnorm : ∀ b : evenSubalgebra (k := k) H,
      (∃ n, Even n ∧ ∃ x : H n, b.val = DirectSum.of H n x) →
      ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
        X + C b ∣ F.map (mapEvenSubalgebra P H f hf).toRingHom) :
    let := evenSubalgebraCommRing (k := k) P hP
    ∃ T : Subalgebra k (evenSubalgebra (k := k) P), Algebra.FiniteType k T ∧
      ∃ p : T →ₐ[k] Subalgebra.center k (⨁ n, P n),
      ∃ q : T →ₐ[k] Subalgebra.center k (⨁ n, H n),
        (∀ t : T, (p t).val = t.val.val) ∧
        (∀ t : T, (q t).val = f (p t).val) ∧
        (∀ t : T, (q t).val ∈ evenSubalgebra (k := k) H) ∧
        (letI := algebraOfCenterMap q
         Module.Finite T (⨁ n, H n)) := by
  let EP := evenSubalgebra (k := k) P
  let EH := evenSubalgebra (k := k) H
  let : CommRing EP := evenSubalgebraCommRing P hP
  let : CommRing EH := evenSubalgebraCommRing H hH
  let g := mapEvenSubalgebra P H f hf
  obtain ⟨s, hs, hgen⟩ := exists_even_homogeneous_generators (k := k) H hH
  obtain ⟨T, hT, hE⟩ := exists_finite_restriction_of_fixedCoset_factors g s hgen
    (fun b hb => hnorm b (hs b hb))
  let jP := Subalgebra.inclusion (evenSubalgebra_le_center (k := k) P hP)
  let jH := Subalgebra.inclusion (evenSubalgebra_le_center (k := k) H hH)
  let p := jP.comp T.val
  let r := g.comp T.val
  let q := jH.comp r
  refine ⟨T, hT, p, q, fun _ => rfl, fun _ => rfl, fun t => (r t).property, ?_⟩
  let : Algebra T EH := r.toRingHom.toAlgebra
  have : Module.Finite T EH := RingHom.finite_algebraMap.mp hE
  let : Algebra EH (⨁ n, H n) := algebraOfCenterMap jH
  let : Algebra T (⨁ n, H n) := algebraOfCenterMap q
  have ht : IsScalarTower T EH (⨁ n, H n) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite EH (⨁ n, H n) := (evenSubalgebra_finiteType_and_moduleFinite H hH).2
  exact @Module.Finite.trans T EH _ _ _ _ _ _ _ ht ‹_› ‹_›

end Parameters

section GroupRestriction

open CategoryTheory Abelian Bialgebra
universe u

local instance groupRestrictionHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

theorem groupAlgebraCohomologyEquivRep_of (k G : Type u) [Field k] [Group G]
    (n : ℕ) (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n) :
    groupAlgebraCohomologyEquivRep k G (DirectSum.of _ n x) =
      DirectSum.of _ n (groupAlgebraExtEquivRepExt k G n x) :=
  DirectSum.toAddMonoid_of (fun i => ((DirectSum.lof k ℕ _ i).comp
    (groupAlgebraExtEquivRepExt k G i).toLinearMap).toAddMonoidHom) n x

/-- Restrict a homogeneous extension via the equivalence between representations
and modules over the group algebra. -/
noncomputable def restrictionDegree (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ) :
    Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n →ₗ[k]
      Ext (trivialModuleCat k (MonoidAlgebra k S)) (trivialModuleCat k (MonoidAlgebra k S)) n :=
  (groupAlgebraExtEquivRepExt k S n).symm.toLinearMap.comp <|
    ((Rep.resFunctor (k := k) S.subtype).mapExtLinearMap k
      (Rep.trivial k G k) (Rep.trivial k G k) n).comp (groupAlgebraExtEquivRepExt k G n).toLinearMap

/-- On a homogeneous element, restriction of the ring is precisely restriction of the extension. -/
theorem cohomologyRestriction_of (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ)
    (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n) :
    cohomologyRestriction k S (DirectSum.of _ n x) = DirectSum.of _ n (restrictionDegree k S n x) := by
  let r (j : ℕ) : Ext (Rep.trivial k G k) (Rep.trivial k G k) j →ₗ[k]
      Ext (Rep.trivial k S k) (Rep.trivial k S k) j := (Rep.resFunctor (k := k) S.subtype).mapExtLinearMap k
    (Rep.trivial k G k) (Rep.trivial k G k) j
  let z := groupAlgebraExtEquivRepExt k G n x
  change _ = DirectSum.of _ n ((groupAlgebraExtEquivRepExt k S n).symm (r n z))
  apply (groupAlgebraCohomologyEquivRep k S).injective
  change (groupAlgebraCohomologyEquivRep k S) ((groupAlgebraCohomologyEquivRep k S).symm
    ((repCohomologyRes S) ((groupAlgebraCohomologyEquivRep k G) (DirectSum.of _ n x)))) = _
  rw [AlgEquiv.apply_symm_apply, groupAlgebraCohomologyEquivRep_of, groupAlgebraCohomologyEquivRep_of,
    LinearEquiv.apply_symm_apply]
  exact repCohomologyResHom_of (k := k) S.subtype n z

/-- Restriction of the group-algebra cohomology ring preserves homogeneous degrees. -/
theorem cohomologyRestriction_degree (k : Type u) [Field k] {G : Type u} [Group G]
    (S : Subgroup G) (n : ℕ)
    (x : Ext (trivialModuleCat k (MonoidAlgebra k G)) (trivialModuleCat k (MonoidAlgebra k G)) n) :
    ∃ y : Ext (trivialModuleCat k (MonoidAlgebra k S)) (trivialModuleCat k (MonoidAlgebra k S)) n,
      cohomologyRestriction k S (DirectSum.of _ n x) = DirectSum.of _ n y :=
  ⟨restrictionDegree k S n x, cohomologyRestriction_of k S n x⟩

end GroupRestriction

end OMA.EV

/- Shapiro for the inflated regular module -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped MonoidAlgebra

section ModuleShapiro

universe u

local instance moduleShapiroHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

local instance moduleShapiroAdditive (k' G' : Type u) [Field k'] [Group G'] :
    (Rep.ofModuleMonoidAlgebra.{u} (k := k') (G := G')).Additive :=
  moduleRepAdditive k' G'

local instance moduleShapiroLinear (k' G' : Type u) [Field k'] [Group G'] :
    (Rep.ofModuleMonoidAlgebra.{u} (k := k') (G := G')).Linear k' :=
  moduleRepLinear k' G'
variable {k G : Type u} [Field k] [Group G] (S : Subgroup G) [S.Normal] [S.FiniteIndex]

noncomputable abbrev quotientMiddle := inflatedRegular k (QuotientGroup.mk' S)

noncomputable def quotientExtToRep (n : ℕ) :
    Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) n ≃ₗ[k]
      Ext (Rep.ind S.subtype (Rep.trivial k S k)) (Rep.trivial k G k) n :=
  (moduleRepExtEquiv k G _ _ n).trans
    (extCongr k (quotientIndTrivialIso (k := k) S) (trivialRepIso k G) n)

/-- Compute extensions out of the inflated quotient regular module by restriction to the subgroup. -/
noncomputable def quotientModuleShapiro (n : ℕ) :
    Ext (inflatedRegular k (QuotientGroup.mk' S)) (trivialModuleCat k k[G]) n ≃ₗ[k]
      Ext (trivialModuleCat k k[S]) (trivialModuleCat k k[S]) n :=
  (quotientExtToRep S n).trans
    ((indShapiroEquiv S (Rep.trivial k S k) (Rep.trivial k G k) n).trans
      (groupAlgebraExtEquivRepExt k S n).symm)

theorem quotientExtToRep_comp {i j : ℕ}
    (x : Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) i)
    (z : Ext (trivialModuleCat k k[G]) (trivialModuleCat k k[G]) j) :
    quotientExtToRep S (i+j) (x.comp z rfl) =
      (quotientExtToRep S i x).comp (groupAlgebraExtEquivRepExt k G j z) rfl := by
  change extCongr k _ _ _ ((x.comp z rfl).mapExactFunctor _) = _
  rw [Ext.mapExactFunctor_comp, extCongr_comp _ _ (trivialRepIso k G) _]
  rfl

/-- The degreewise Shapiro isomorphism intertwines the right Yoneda action with restriction. -/
theorem quotientModuleShapiro_comp {i j : ℕ}
    (x : Ext (inflatedRegular k (QuotientGroup.mk' S)) (trivialModuleCat k k[G]) i)
    (z : Ext (trivialModuleCat k k[G]) (trivialModuleCat k k[G]) j) :
    quotientModuleShapiro S (i+j) (x.comp z rfl) =
      (quotientModuleShapiro S i x).comp (restrictionDegree k S j z) rfl := by
  apply (groupAlgebraExtEquivRepExt k S (i+j)).injective
  have hq (n : ℕ) (a : Ext (quotientMiddle (k := k) S) (trivialModuleCat k k[G]) n) :
      groupAlgebraExtEquivRepExt k S n (quotientModuleShapiro S n a) =
        indShapiroEquiv S (Rep.trivial k S k) (Rep.trivial k G k) n (quotientExtToRep S n a) :=
    (groupAlgebraExtEquivRepExt k S n).apply_symm_apply _
  have hr : groupAlgebraExtEquivRepExt k S j (restrictionDegree k S j z) =
      (groupAlgebraExtEquivRepExt k G j z).mapExactFunctor (Rep.resFunctor S.subtype) :=
    (groupAlgebraExtEquivRepExt k S j).apply_symm_apply _
  rw [hq, groupAlgebraExtEquivRepExt_comp, hq, hr, quotientExtToRep_comp]
  exact indShapiroEquiv_comp S _ _

end ModuleShapiro

end OMA.EV

/- Noetherianity of the permutation-module extensions -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra
open scoped DirectSum

universe u

/-- Postcomposition by the coefficient ring makes the Ext of the quotient permutation module
Noetherian whenever the subgroup cohomology is Noetherian for the restricted scalars. -/
theorem permutationExt_isNoetherian (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)
    [H.Normal] [H.FiniteIndex] (C : Type*) [CommRing C]
    [Algebra C (cohomologyRing k (MonoidAlgebra k G))]
    [Algebra C (cohomologyRing k (MonoidAlgebra k H))]
    [IsNoetherian C (cohomologyRing k (MonoidAlgebra k H))]
    (hc : ∀ c : C, cohomologyRestriction k H (algebraMap C _ c) = algebraMap C _ c) :
    letI := yonedaTargetModule C (inflatedRegular k (QuotientGroup.mk' H))
      (trivialModuleCat k (MonoidAlgebra k G))
    IsNoetherian C (TotalExt (inflatedRegular k (QuotientGroup.mk' H))
      (trivialModuleCat k (MonoidAlgebra k G))) := by
  let e := fun n => (quotientModuleShapiro (k := k) H n).toAddEquiv
  let r := fun n => (restrictionDegree k H n).toAddMonoidHom
  have hres : DirectSum.map r = (cohomologyRestriction k H).toRingHom.toAddMonoidHom :=
    map_eq_of_homogeneous_restriction r _ fun i z => cohomologyRestriction_of k H i z
  apply totalShapiro_isNoetherian C e r
  · exact fun _ _ a b => quotientModuleShapiro_comp H a b
  · intro c
    rw [hres]
    exact hc c

end OMA.EV

/- Finite generation from the two connecting maps -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u

theorem twoStep_exact_second {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (Z : ModuleCat.{u} A) (x : TotalExt P.I Z) :
    (∃ y : TotalExt X Z, totalYoneda (DirectSum.of _ 1 P.second.extClass) y = x) ↔
      totalYoneda (DirectSum.of _ 0 (Ext.mk₀ P.d)) x = 0 :=
  (totalYoneda_exact (A := A) (S := ShortComplex.mk P.j P.d P.jd) P.second Z x).symm

theorem twoStep_exact_first {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (Z : ModuleCat.{u} A) (x : TotalExt X Z) :
    (∃ y : TotalExt P.I Z, totalYoneda (DirectSum.of _ 1 P.first.extClass) y = x) ↔
      totalYoneda (DirectSum.of _ 0 (Ext.mk₀ P.ε)) x = 0 :=
  (totalYoneda_exact (A := A) (S := ShortComplex.mk P.i P.ε P.iε) P.first Z x).symm

theorem finite_twoStep_cokernel {A : Type u} [Ring A] {X T : ModuleCat.{u} A}
    (P : TwoStepExtension X T) (C : Type*) [CommRing C] [Algebra C (TotalExt X X)]
    (hT : letI := yonedaTargetModule C T X
          IsNoetherian C (TotalExt T X)) :
    Module.Finite C ((TotalExt X X) ⧸ (LinearMap.mulLeft C
      (DirectSum.of _ 2 P.period : TotalExt X X)).range) := by
  let R := TotalExt X X
  let s : TotalExt P.I X := DirectSum.of _ 1 P.second.extClass
  let t : TotalExt X P.I := DirectSum.of _ 1 P.first.extClass
  let u : TotalExt T P.I := DirectSum.of _ 0 (Ext.mk₀ P.d)
  let v : TotalExt T X := DirectSum.of _ 0 (Ext.mk₀ P.ε)
  let w : TotalExt X X := DirectSum.of _ 2 P.period
  let leftMul : R →ₗ[C] R := LinearMap.mulLeft C w
  change Module.Finite C (R ⧸ leftMul.range)
  let : Module C (TotalExt P.I X) := yonedaTargetModule C P.I X
  let : Module C (TotalExt T X) := yonedaTargetModule C T X
  have hN : IsNoetherian C (TotalExt T X) := hT
  have hscalar (c : C) (x : R) : c • x = totalYoneda x (algebraMap C R c) := by
    rw [totalYoneda_mul, Algebra.smul_def, Algebra.commutes]
  let f : R →ₗ[C] TotalExt P.I X :=
    { totalYoneda s with
      map_smul' := fun c x => by
        exact (congrArg (totalYoneda s) (hscalar c x)).trans
          (totalYoneda_assoc s x (algebraMap C R c)).symm }
  let g : TotalExt P.I X →ₗ[C] R :=
    { totalYoneda t with
      map_smul' := fun c x => by
        exact (totalYoneda_assoc t x (algebraMap C R c)).symm.trans
          (hscalar c (totalYoneda t x)).symm }
  let e : R →ₗ[C] TotalExt T X :=
    { totalYoneda v with
      map_smul' := fun c x => by
        exact (congrArg (totalYoneda v) (hscalar c x)).trans
          (totalYoneda_assoc v x (algebraMap C R c)).symm }
  let l : TotalExt P.I X →ₗ[C] TotalExt T X := totalYonedaPre C u
  have hf : f.range = l.ker := by
    apply SetLike.ext
    intro x
    change (∃ y : R, totalYoneda s y = x) ↔ totalYoneda u x = 0
    exact twoStep_exact_second P X x
  have hg : g.range = e.ker := by
    apply SetLike.ext
    intro x
    change (∃ y : TotalExt P.I X, totalYoneda t y = x) ↔ totalYoneda v x = 0
    exact twoStep_exact_first P X x
  have hprod : g.comp f = leftMul := by
    apply LinearMap.ext
    intro x
    change totalYoneda t (totalYoneda s x) = w * x
    rw [← totalYoneda_assoc]
    have ht : totalYoneda t s = w := totalYoneda_of P.first.extClass P.second.extClass rfl
    rw [ht, totalYoneda_mul]
  rw [← hprod]
  exact finite_cokernel_of_two_obstructions f g l e hf hg

set_option maxHeartbeats 650000 in
/-- The extension by the cyclic quotient gives finite generation once Ext out of the
permutation module is Noetherian over a finite-type coefficient ring. -/
theorem finiteType_of_twoStep_noetherian {k A : Type u} [Field k] [Ring A] [Bialgebra k A]
    {T : ModuleCat.{u} A} (P : TwoStepExtension (Bialgebra.trivialModuleCat k A) T)
    (C : Type*) [CommRing C] [Algebra k C] [Algebra C (Bialgebra.cohomologyRing k A)]
    [IsScalarTower k C (Bialgebra.cohomologyRing k A)] [Algebra.FiniteType k C]
    (hT : letI := yonedaTargetModule C T (Bialgebra.trivialModuleCat k A)
          IsNoetherian C (TotalExt T (Bialgebra.trivialModuleCat k A))) :
    Algebra.FiniteType k (Bialgebra.cohomologyRing k A) := by
  apply finiteType_of_finite_period_quotient C (d := 2) (by decide) P.period
  exact finite_twoStep_cokernel P C hT

end OMA.EV

/- Reduction to even centrality and the norm polynomial -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra Polynomial
open scoped DirectSum

universe u

/-- Compatible central parameters in a parent and subgroup, as required for both the
prime-index and the Sylow arguments. -/
def HasRestrictionParameters (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C), Algebra.FiniteType k C ∧
    ∃ p : C →ₐ[k] Subalgebra.center k (cohomologyRing k (MonoidAlgebra k G)),
    ∃ q : C →ₐ[k] Subalgebra.center k (cohomologyRing k (MonoidAlgebra k H)),
      (∀ c : C, (q c).val = cohomologyRestriction k H (p c).val) ∧
      (letI := algebraOfCenterMap q
       Module.Finite C (cohomologyRing k (MonoidAlgebra k H)))

theorem finiteOverCentralImage_of_centralScalars
    {k A B C : Type*} [Field k] [Ring A] [Ring B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B)
    (q : C →ₐ[k] Subalgebra.center k B) (hq : ∀ c, (q c).val ∈ f.range)
    (hfin : letI := algebraOfCenterMap q; Module.Finite C B) : FiniteOverCentralImage f := by
  let Z := centralImage f
  let j : C →ₐ[k] Z := q.codRestrict Z hq
  let cz : Algebra C Z := j.toRingHom.toAlgebra
  let zb : Algebra Z B := algebraOfCenterMap (k := k) (C := Z) (B := B) Z.val
  let cb : Algebra C B := algebraOfCenterMap q
  have tower := @IsScalarTower.of_algebraMap_eq C Z B _ _ _ cz zb cb (fun _ => rfl)
  exact @Module.Finite.of_restrictScalars_finite C Z B _ _ _ _ _ _ tower hfin

theorem finiteOverCentralImage_of_parameters
    (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)
    (par : HasRestrictionParameters k H) : FiniteOverCentralImage (cohomologyRestriction k H) := by
  obtain ⟨C, _, _, _, p, q, hcomm, hfin⟩ := par
  exact finiteOverCentralImage_of_centralScalars _ q (fun c => ⟨(p c).val, (hcomm c).symm⟩) hfin

/-- A finite cyclic quotient of prime order gives a two-step extension whose obstructions
land in the cohomology of the subgroup, with the same central coefficients. -/
theorem finiteType_of_primeIndex_parameters (k : Type u) [Field k] {G : Type u} [Group G]
    [Finite G] (H : Subgroup G) [H.Normal] (hi : H.index.Prime) (par : HasRestrictionParameters k H) :
    Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k G)) := by
  obtain ⟨C, _, _, hC, p, q, hcomm, hfin⟩ := par
  let R := cohomologyRing k (MonoidAlgebra k G)
  let B := cohomologyRing k (MonoidAlgebra k H)
  let : Algebra C R := algebraOfCenterMap p
  let : Algebra C B := algebraOfCenterMap q
  have ht : IsScalarTower k C R := IsScalarTower.of_algebraMap_eq fun c =>
    (((Subalgebra.center k R).val.comp p).commutes c).symm
  have hnoeth : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have hNB : IsNoetherian C B := @isNoetherian_of_isNoetherianRing_of_finite C B _ _ _ hnoeth hfin
  apply finiteType_of_twoStep_noetherian (primeIndexExtension k H hi) C
  exact permutationExt_isNoetherian k H C fun c => (hcomm c).symm

/-- A common sufficient input for the two group-theoretic reduction steps.
Only the normal prime-index and Sylow instances of the hypothesis are used. -/
theorem solution_of_restrictionParameters
    (par : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k H)) → HasRestrictionParameters k H) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  apply solution_of_primeIndex_and_sylow
  · intro k _ p hp _ G _ _ _ _ H hnormal hi hH
    exact finiteType_of_primeIndex_parameters k H (hi.symm ▸ hp.out) (par k p G H hH)
  · intro k _ p _ _ G _ _ _ _ P hP
    exact finiteOverCentralImage_of_parameters k P.toSubgroup (par k p G P.toSubgroup hP)

/-- Even-centrality is stated for the original ModuleCat Yoneda product. -/
abbrev GroupEvenCentral (k G : Type u) [Field k] [Group G] : Prop :=
  EvenClassesCommute (cohomologyDegree k (MonoidAlgebra k G))

/-- The polynomial property of the norm used in the proof. The norm contributes a monic
polynomial with even coefficients upstairs and the fixed coset contributes the displayed
linear factor after restriction. -/
def FixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G) : Prop :=
  let P := cohomologyDegree k (MonoidAlgebra k G)
  let D := cohomologyDegree k (MonoidAlgebra k H)
  ∀ b : evenSubalgebra (k := k) D,
    (∃ n, Even n ∧ ∃ x : D n, b.val = DirectSum.of D n x) →
    ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
      X + Polynomial.C b ∣ F.map (mapEvenSubalgebra P D (cohomologyRestriction k H)
        (cohomologyRestriction_degree k H)).toRingHom

theorem parameters_of_graded_factors
    (k : Type u) [Field k] (P D : ℕ → Type u) [∀ n, AddCommGroup (P n)]
    [∀ n, AddCommGroup (D n)] [DirectSum.GRing P] [DirectSum.GRing D]
    [∀ n, Module k (P n)] [∀ n, Module k (D n)] [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k D]
    (f : (⨁ n, P n) →ₐ[k] (⨁ n, D n)) (hg : EvenClassesCommute P) (hh : EvenClassesCommute D)
    (graded : ∀ n (x : P n), ∃ y : D n, f (DirectSum.of _ n x) = DirectSum.of _ n y)
    [Algebra.FiniteType k (⨁ n, D n)]
    (hnorm : ∀ b : evenSubalgebra (k := k) D, (∃ n, Even n ∧ ∃ x : D n, b.val = DirectSum.of D n x) →
      ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
        X + Polynomial.C b ∣ F.map (mapEvenSubalgebra P D f graded).toRingHom) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C), Algebra.FiniteType k C ∧
      ∃ p : C →ₐ[k] Subalgebra.center k (⨁ n, P n),
      ∃ q : C →ₐ[k] Subalgebra.center k (⨁ n, D n),
        (∀ c : C, (q c).val = f (p c).val) ∧
        (letI := algebraOfCenterMap q
         Module.Finite C (⨁ n, D n)) := by
  let := evenSubalgebraCommRing (k := k) P hg
  obtain ⟨T, hT, p, q, _, h, _, hf⟩ := exists_even_parameters P D f hg hh graded hnorm
  exact ⟨T, inferInstance, inferInstance, hT, p, q, h, hf⟩

set_option maxHeartbeats 800000 in
theorem parameters_of_fixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G]
    (H : Subgroup G) (hg : GroupEvenCentral k G) (hh : GroupEvenCentral k H)
    (hH : Algebra.FiniteType k (cohomologyRing k (MonoidAlgebra k H)))
    (hnorm : FixedCosetFactors k H) : HasRestrictionParameters k H :=
  @parameters_of_graded_factors k _ (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (cohomologyRestriction k H)
    hg hh (cohomologyRestriction_degree k H) hH hnorm

/-- Evens–Venkov follows from the homogeneous sign rule in even degrees and the fixed-coset
factor of the norm polynomial. Both hypotheses are needed only in modular characteristic.
The prime-index induction uses exact sequences and does not require a spectral sequence. -/
theorem solution_of_evenCentral_and_norm
    (evenCentral : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G], GroupEvenCentral k G)
    (norm : ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (G : Type u) [Group G] [Finite G] (H : Subgroup G), FixedCosetFactors k H) :
    (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Finite G], Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G))) := by
  apply solution_of_restrictionParameters
  intro k _ p _ _ G _ _ H hH
  exact parameters_of_fixedCosetFactors k H (evenCentral k p G) (evenCentral k p H) hH (norm k p G H)

end OMA.EV

/- Syzygy towers: Yoneda classes of cocycles of a resolution -/

namespace OMA.EV

open CategoryTheory Abelian Limits

universe w v u

/-- A resolution cut into its short exact sequences `Z (n + 1) ⟶ R n ⟶ Z n`. The object
`Z 0` is the resolved object and `Z (n + 1)` is the `n`-th syzygy. -/
structure SyzygyTower (C : Type u) [Category.{v} C] [Abelian C] where
  Z : ℕ → C
  R : ℕ → C
  i : ∀ n, Z (n + 1) ⟶ R n
  p : ∀ n, R n ⟶ Z n
  w : ∀ n, (i n ≫ p n) = 0
  exact : ∀ n, (ShortComplex.mk (i n) (p n) (w n)).ShortExact

namespace SyzygyTower

variable {C : Type u} [Category.{v} C] [Abelian C] (T : SyzygyTower C)

/-- The differential of the underlying complex. -/
def d (n : ℕ) : T.R (n + 1) ⟶ T.R n := T.p (n + 1) ≫ T.i n

instance epi_p (n : ℕ) : Epi (T.p n) := (T.exact n).epi_g

instance mono_i (n : ℕ) : Mono (T.i n) := (T.exact n).mono_f

theorem i_comp_of_d_comp (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.d n ≫ f) = 0) :
    (T.i n ≫ f) = 0 := by
  rw [← cancel_epi (T.p (n + 1)), comp_zero, ← Category.assoc]
  exact hf

/-- A cocycle factors through the syzygy. -/
noncomputable def desc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) : T.Z n ⟶ Y :=
  haveI : Epi (ShortComplex.mk (T.i n) (T.p n) (T.w n)).g := T.epi_p n
  (T.exact n).exact.desc f hf

theorem p_desc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    (T.p n ≫ T.desc n f hf) = f :=
  haveI : Epi (ShortComplex.mk (T.i n) (T.p n) (T.w n)).g := T.epi_p n
  (T.exact n).exact.g_desc f hf

theorem p_desc_assoc (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) {W : C}
    (h : Y ⟶ W) : (T.p n ≫ T.desc n f hf ≫ h) = (f ≫ h) := by
  rw [← Category.assoc, T.p_desc]

theorem desc_unique (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) (φ : T.Z n ⟶ Y)
    (h : (T.p n ≫ φ) = f) : T.desc n f hf = φ := by
  rw [← cancel_epi (T.p n), p_desc, h]

/-- Drop the first short exact sequence. -/
def tail : SyzygyTower C where
  Z n := T.Z (n + 1)
  R n := T.R (n + 1)
  i n := T.i (n + 1)
  p n := T.p (n + 1)
  w n := T.w (n + 1)
  exact n := T.exact (n + 1)

/-- Drop the first `a` short exact sequences. -/
def shift (a : ℕ) : SyzygyTower C where
  Z n := T.Z (a + n)
  R n := T.R (a + n)
  i n := T.i (a + n)
  p n := T.p (a + n)
  w n := T.w (a + n)
  exact n := T.exact (a + n)

/-- Image of a tower under an exact functor. -/
def map {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : SyzygyTower D where
  Z n := F.obj (T.Z n)
  R n := F.obj (T.R n)
  i n := F.map (T.i n)
  p n := F.map (T.p n)
  w n := by rw [← F.map_comp, T.w, F.map_zero]
  exact n := (T.exact n).map_of_exact F

variable [HasExt.{w} C]

/-- The Yoneda class of the resolution truncated at the `n`-th syzygy. -/
noncomputable def cls : ∀ n, Ext.{w} (T.Z 0) (T.Z n) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (cls n).comp (T.exact n).extClass rfl

theorem cls_succ (n : ℕ) :
    T.cls (n + 1) = (T.cls n).comp (T.exact n).extClass rfl := rfl

theorem cls_succ' (n : ℕ) :
    T.cls (n + 1) = (T.exact 0).extClass.comp (T.tail.cls n) (Nat.add_comm 1 n) := by
  induction n with
  | zero =>
    change (Ext.mk₀ (𝟙 _)).comp (T.exact 0).extClass rfl =
      (T.exact 0).extClass.comp (Ext.mk₀ (𝟙 _)) rfl
    rw [Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ n ih =>
    rw [cls_succ, ih]
    exact Ext.comp_assoc _ _ _ (Nat.add_comm 1 n) rfl (by omega)

theorem cls_add (a b : ℕ) :
    T.cls (a + b) = (T.cls a).comp ((T.shift a).cls b) rfl := by
  induction b with
  | zero => exact (Ext.comp_mk₀_id (T.cls a)).symm
  | succ b ih =>
    change (T.cls (a + b)).comp (T.exact (a + b)).extClass rfl = _
    rw [ih]
    exact Ext.comp_assoc _ _ _ rfl rfl rfl

/-- The class of a map out of a syzygy. -/
noncomputable def ofCycle (n : ℕ) {Y : C} (φ : T.Z n ⟶ Y) : Ext.{w} (T.Z 0) Y n :=
  (T.cls n).comp (Ext.mk₀ φ) (add_zero n)

/-- The class of a cocycle. -/
noncomputable def ofCocycle (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    Ext.{w} (T.Z 0) Y n :=
  T.ofCycle n (T.desc n f hf)

theorem ofCycle_add (n : ℕ) {Y : C} (φ ψ : T.Z n ⟶ Y) :
    T.ofCycle n (φ + ψ) = T.ofCycle n φ + T.ofCycle n ψ := by
  simp only [ofCycle, Ext.mk₀_add, Ext.comp_add]

theorem ofCocycle_add (n : ℕ) {Y : C} (f g : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0)
    (hg : (T.i n ≫ g) = 0) :
    T.ofCocycle n (f + g) (by rw [Preadditive.comp_add, hf, hg, add_zero]) =
      T.ofCocycle n f hf + T.ofCocycle n g hg := by
  rw [ofCocycle, ofCocycle, ofCocycle, ← ofCycle_add]
  congr 1
  apply desc_unique
  rw [Preadditive.comp_add, p_desc, p_desc]

theorem ofCocycle_eq (n : ℕ) {Y : C} (f g : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0)
    (hg : (T.i n ≫ g) = 0) (h : f = g) : T.ofCocycle n f hf = T.ofCocycle n g hg := by
  subst h
  rfl

/-- Coboundaries give the zero class. -/
theorem ofCocycle_coboundary (n : ℕ) {Y : C} (u : T.R n ⟶ Y) (h : (T.i (n + 1) ≫ T.d n ≫ u) = 0) :
    T.ofCocycle (n + 1) (T.d n ≫ u) h = 0 := by
  have hd : T.desc (n + 1) (T.d n ≫ u) h = (T.i n ≫ u) :=
    T.desc_unique _ _ _ _ (by rw [d, Category.assoc])
  rw [ofCocycle, hd, ofCycle, cls_succ, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero]
  have h0 : (T.exact n).extClass.comp ((Ext.mk₀ (T.i n)).comp (Ext.mk₀ u) (add_zero 0))
      (add_zero 1) = 0 := by
    rw [← Ext.comp_assoc_of_third_deg_zero]
    have := (T.exact n).extClass_comp
    change (T.exact n).extClass.comp (Ext.mk₀ (T.i n)) (add_zero 1) = 0 at this
    rw [this, Ext.zero_comp]
  rw [h0, Ext.comp_zero]

/-- Cocycles differing by a coboundary have the same class. -/
theorem ofCocycle_congr (n : ℕ) {Y : C} (f g : T.R (n + 1) ⟶ Y) (hf : (T.i (n + 1) ≫ f) = 0)
    (hg : (T.i (n + 1) ≫ g) = 0) (u : T.R n ⟶ Y) (h : f = g + (T.d n ≫ u)) :
    T.ofCocycle (n + 1) f hf = T.ofCocycle (n + 1) g hg := by
  subst h
  have hu : (T.i (n + 1) ≫ T.d n ≫ u) = 0 := by
    rw [Preadditive.comp_add, hg, zero_add] at hf
    exact hf
  rw [T.ofCocycle_add (n + 1) g (T.d n ≫ u) hg hu, T.ofCocycle_coboundary n u hu, add_zero]

theorem ofCocycle_congr_zero {Y : C} (f g : T.R 0 ⟶ Y) (hf : (T.i 0 ≫ f) = 0)
    (hg : (T.i 0 ≫ g) = 0) (h : f = g) : T.ofCocycle 0 f hf = T.ofCocycle 0 g hg := by
  subst h
  rfl

/-- The augmentation represents the identity. -/
theorem ofCocycle_p_zero : T.ofCocycle 0 (T.p 0) (T.w 0) = Ext.mk₀ (𝟙 (T.Z 0)) := by
  have hd : T.desc 0 (T.p 0) (T.w 0) = 𝟙 _ := T.desc_unique _ _ _ _ (Category.comp_id _)
  rw [ofCocycle, hd]
  change (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ (𝟙 _)) (add_zero 0) = _
  rw [Ext.mk₀_id_comp]

/-- With projective terms every class comes from a syzygy map. -/
theorem ofCycle_surjective (T : SyzygyTower C) (hT : ∀ n, Projective (T.R n)) (n : ℕ) {Y : C}
    (x : Ext.{w} (T.Z 0) Y n) : ∃ φ : T.Z n ⟶ Y, T.ofCycle n φ = x := by
  induction n generalizing T with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    exact ⟨φ, Ext.mk₀_id_comp _⟩
  | succ n ih =>
    have hproj : Projective (ShortComplex.mk (T.i 0) (T.p 0) (T.w 0)).X₂ := hT 0
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (T.exact 0) Y x
      (Ext.eq_zero_of_projective _) (Nat.add_comm 1 n)
    obtain ⟨φ, hφ⟩ := ih T.tail (fun m => hT (m + 1)) y
    refine ⟨φ, ?_⟩
    change (T.cls (n + 1)).comp (Ext.mk₀ φ) (add_zero _) = x
    rw [cls_succ', ← hy, ← hφ]
    exact Ext.comp_assoc _ _ _ (Nat.add_comm 1 n) (add_zero n) (by omega)

theorem ofCocycle_surjective (hT : ∀ n, Projective (T.R n)) (n : ℕ) {Y : C}
    (x : Ext.{w} (T.Z 0) Y n) :
    ∃ (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0), T.ofCocycle n f hf = x := by
  obtain ⟨φ, rfl⟩ := T.ofCycle_surjective hT n x
  refine ⟨T.p n ≫ φ, by rw [← Category.assoc, T.w, zero_comp], ?_⟩
  rw [ofCocycle]
  congr 1
  exact T.desc_unique _ _ _ _ rfl

/-- A morphism of towers. -/
structure Hom (T T' : SyzygyTower C) where
  z : ∀ n, T.Z n ⟶ T'.Z n
  r : ∀ n, T.R n ⟶ T'.R n
  comm_i : ∀ n, (T.i n ≫ r n) = (z (n + 1) ≫ T'.i n)
  comm_p : ∀ n, (T.p n ≫ z n) = (r n ≫ T'.p n)

theorem Hom.cls_comp {T T' : SyzygyTower C} (Φ : Hom T T') (n : ℕ) :
    (Ext.mk₀ (Φ.z 0)).comp (T'.cls n) (zero_add n) =
      (T.cls n).comp (Ext.mk₀ (Φ.z n)) (add_zero n) := by
  induction n with
  | zero =>
    change (Ext.mk₀ (Φ.z 0)).comp (Ext.mk₀ (𝟙 _)) _ = (Ext.mk₀ (𝟙 _)).comp (Ext.mk₀ (Φ.z 0)) _
    rw [Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  | succ n ih =>
    have hnat := ShortComplex.ShortExact.extClass_naturality (T.exact n) (T'.exact n)
      (ShortComplex.Hom.mk (Φ.z (n + 1)) (Φ.r n) (Φ.z n) (Φ.comm_i n).symm (Φ.comm_p n).symm)
    change (T.exact n).extClass.comp (Ext.mk₀ (Φ.z (n + 1))) (add_zero 1) =
      (Ext.mk₀ (Φ.z n)).comp (T'.exact n).extClass (zero_add 1) at hnat
    rw [cls_succ, cls_succ, ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega), ih,
      Ext.comp_assoc _ _ _ (add_zero n) (zero_add 1) (by omega), ← hnat]
    exact (Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega)).symm

theorem comp_aux {X A B Z' Y : C} {a b : ℕ} (κa : Ext.{w} X A a) (m0 : A ⟶ X)
    (κb : Ext.{w} X Z' b) (m2 : Z' ⟶ Y) (κab : Ext.{w} A B b) (m1 : B ⟶ Z')
    (hc : (Ext.mk₀ m0).comp κb (zero_add b) = κab.comp (Ext.mk₀ m1) (add_zero b)) :
    (κa.comp (Ext.mk₀ m0) (add_zero a)).comp (κb.comp (Ext.mk₀ m2) (add_zero b)) rfl =
      (κa.comp κab rfl).comp (Ext.mk₀ (m1 ≫ m2)) (add_zero (a + b)) := by
  rw [Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc (Ext.mk₀ m0) κb (Ext.mk₀ m2) (zero_add b) (add_zero b) (by omega), hc,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc κa κab (Ext.mk₀ (m1 ≫ m2)) rfl (add_zero b) (by omega)).symm

/-- A chain map lowering degrees by `a` descends to the syzygies. -/
noncomputable def homOfChain (a : ℕ) (r : ∀ n, T.R (a + n) ⟶ T.R n)
    (hr : ∀ n, (T.d (a + n) ≫ r n) = (r (n + 1) ≫ T.d n)) : Hom (T.shift a) T where
  z n := T.desc (a + n) (r n ≫ T.p n) (by
    cases n with
    | zero =>
      rw [← cancel_epi (T.p (a + 0 + 1)), comp_zero, ← Category.assoc, ← Category.assoc]
      have := hr 0
      rw [d] at this
      rw [this, Category.assoc, d, Category.assoc, T.w, comp_zero, comp_zero]
    | succ m =>
      rw [← cancel_epi (T.p (a + (m + 1) + 1)), comp_zero, ← Category.assoc, ← Category.assoc]
      have := hr (m + 1)
      rw [d] at this
      rw [this, Category.assoc, d, Category.assoc, T.w, comp_zero, comp_zero])
  r := r
  comm_i n := by
    change (T.i (a + n) ≫ r n) = (T.desc (a + (n + 1)) _ _ ≫ T.i n)
    rw [← cancel_epi (T.p (a + n + 1))]
    have := hr n
    rw [d, Category.assoc] at this
    rw [this]
    change _ = (T.p (a + (n + 1)) ≫ T.desc (a + (n + 1)) _ _ ≫ T.i n)
    rw [p_desc_assoc, d, Category.assoc]
  comm_p n := T.p_desc (a + n) _ _

/-- The Yoneda product of the class of a chain map with the class of a cocycle. -/
theorem ofCocycle_comp (a b : ℕ) (r : ∀ n, T.R (a + n) ⟶ T.R n)
    (hr : ∀ n, (T.d (a + n) ≫ r n) = (r (n + 1) ≫ T.d n)) {Y : C}
    (g : T.R b ⟶ Y) (hg : (T.i b ≫ g) = 0)
    (h₁ : (T.i a ≫ r 0 ≫ T.p 0) = 0) (h₂ : (T.i (a + b) ≫ r b ≫ g) = 0) :
    (T.ofCocycle a (r 0 ≫ T.p 0) h₁).comp (T.ofCocycle b g hg) rfl =
      T.ofCocycle (a + b) (r b ≫ g) h₂ := by
  let Φ := T.homOfChain a r hr
  obtain ⟨zb, hz⟩ : ∃ zb : T.Z (a + b) ⟶ T.Z b, zb = Φ.z b := ⟨_, rfl⟩
  have h : (T.p (a + b) ≫ zb) = (r b ≫ T.p b) := by
    rw [hz]
    exact Φ.comm_p b
  have hzb : T.desc (a + b) (r b ≫ g) h₂ = (zb ≫ T.desc b g hg) := by
    apply desc_unique
    rw [← Category.assoc, h, Category.assoc, p_desc]
  change ((T.cls a).comp (Ext.mk₀ (T.desc a (r 0 ≫ T.p 0) h₁)) (add_zero a)).comp
      ((T.cls b).comp (Ext.mk₀ (T.desc b g hg)) (add_zero b)) rfl =
    (T.cls (a + b)).comp (Ext.mk₀ (T.desc (a + b) (r b ≫ g) h₂)) (add_zero (a + b))
  rw [hzb, cls_add]
  subst hz
  exact comp_aux (T.cls a) (Φ.z 0) (T.cls b) (T.desc b g hg) ((T.shift a).cls b) (Φ.z b)
    (Φ.cls_comp b)

section Functor

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt.{w} C] [HasExt.{w} D] in
theorem map_d (n : ℕ) : (T.map F).d n = F.map (T.d n) := (F.map_comp _ _).symm

theorem map_cls (n : ℕ) : (T.cls n).mapExactFunctor F = (T.map F).cls n := by
  induction n with
  | zero =>
    change (Ext.mk₀ (𝟙 _)).mapExactFunctor F = Ext.mk₀ (𝟙 _)
    rw [Ext.mapExactFunctor_mk₀, F.map_id]
  | succ n ih =>
    rw [cls_succ, cls_succ, Ext.mapExactFunctor_comp, ih, Ext.mapExactFunctor_extClass]
    rfl

theorem map_ofCocycle (n : ℕ) {Y : C} (f : T.R n ⟶ Y) (hf : (T.i n ≫ f) = 0) :
    (T.ofCocycle n f hf).mapExactFunctor F =
      (T.map F).ofCocycle n (F.map f) (by
        change (F.map (T.i n) ≫ F.map f) = 0
        rw [← F.map_comp, hf, F.map_zero]) := by
  have hd : (T.map F).desc n (F.map f) (by
      change (F.map (T.i n) ≫ F.map f) = 0
      rw [← F.map_comp, hf, F.map_zero]) = F.map (T.desc n f hf) := by
    apply desc_unique
    change (F.map (T.p n) ≫ F.map (T.desc n f hf)) = F.map f
    rw [← F.map_comp, p_desc]
  change ((T.cls n).comp (Ext.mk₀ (T.desc n f hf)) (add_zero n)).mapExactFunctor F =
    ((T.map F).cls n).comp (Ext.mk₀ ((T.map F).desc n (F.map f) _)) (add_zero n)
  rw [hd, Ext.mapExactFunctor_comp, map_cls, Ext.mapExactFunctor_mk₀]
  rfl

end Functor

end SyzygyTower

/-- An exact complex with an augmentation onto the object it resolves. -/
structure ExactAug (C : Type u) [Category.{v} C] [Abelian C] where
  X : C
  R : ℕ → C
  d : ∀ n, R (n + 1) ⟶ R n
  ε : R 0 ⟶ X
  d_ε : (d 0 ≫ ε) = 0
  d_d : ∀ n, (d (n + 1) ≫ d n) = 0
  epi : Epi ε
  exact₀ : (ShortComplex.mk (d 0) ε d_ε).Exact
  exact : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (d_d n)).Exact

namespace ExactAug

variable {C : Type u} [Category.{v} C] [Abelian C] (A : ExactAug C)

/-- The target of the map whose kernel is the next syzygy. -/
def B : ℕ → C
  | 0 => A.X
  | n + 1 => A.R n

/-- The augmentation followed by the differentials. -/
def g : ∀ n, A.R n ⟶ A.B n
  | 0 => A.ε
  | n + 1 => A.d n

theorem d_g : ∀ n, (A.d n ≫ A.g n) = 0
  | 0 => A.d_ε
  | n + 1 => A.d_d n

/-- The syzygies. -/
noncomputable def Z : ℕ → C
  | 0 => A.X
  | n + 1 => kernel (A.g n)

/-- The corestrictions of the differentials to the syzygies. -/
noncomputable def p : ∀ n, A.R n ⟶ A.Z n
  | 0 => A.ε
  | n + 1 => kernel.lift (A.g n) (A.d n) (A.d_g n)

theorem epi_p : ∀ n, Epi (A.p n)
  | 0 => A.epi
  | 1 => A.exact₀.epi_kernelLift
  | n + 2 => (A.exact n).epi_kernelLift

theorem p_ι (n : ℕ) : (A.p (n + 1) ≫ kernel.ι (A.g n)) = A.d n := kernel.lift_ι _ _ _

theorem ι_p : ∀ n, (kernel.ι (A.g n) ≫ A.p n) = 0
  | 0 => kernel.condition A.ε
  | n + 1 => by
    change (kernel.ι (A.d n) ≫ kernel.lift (A.g n) (A.d n) (A.d_g n)) = 0
    rw [← cancel_mono (kernel.ι (A.g n)), Category.assoc, zero_comp, kernel.lift_ι]
    exact kernel.condition (A.d n)

theorem shortExact : ∀ n,
    (ShortComplex.mk (kernel.ι (A.g n)) (A.p n) (A.ι_p n)).ShortExact
  | 0 => by
    have := A.epi
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel A.ε) inferInstance A.epi
  | n + 1 => by
    have hepi := A.epi_p (n + 1)
    refine ShortComplex.ShortExact.mk' ?_ inferInstance hepi
    let S₁ := ShortComplex.mk (kernel.ι (A.g (n + 1))) (A.p (n + 1)) (A.ι_p (n + 1))
    let S₂ := ShortComplex.mk (kernel.ι (A.d n)) (A.d n) (kernel.condition (A.d n))
    let φ : S₁ ⟶ S₂ := ShortComplex.Hom.mk (𝟙 _) (𝟙 _) (kernel.ι (A.g n))
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (A.p_ι n).symm)
    have h1 : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have h2 : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have h3 : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (A.g n)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr (ShortComplex.exact_kernel (A.d n))

/-- The syzygy tower of an exact augmented complex. -/
noncomputable def tower : SyzygyTower C where
  Z := A.Z
  R := A.R
  i n := kernel.ι (A.g n)
  p := A.p
  w := A.ι_p
  exact := A.shortExact

theorem tower_d (n : ℕ) : A.tower.d n = A.d n := A.p_ι n

end ExactAug

end OMA.EV

/- Koszul signs for permuting tensor factors -/

namespace OMA.EV

open Finset

section Signs

/-- The sign character of `ZMod 2`. -/
def sg (k : Type*) [CommRing k] (a : ZMod 2) : k := if a = 0 then 1 else -1

variable {k : Type*} [CommRing k]

@[simp] theorem sg_zero : sg k 0 = 1 := if_pos rfl

theorem sg_one : sg k 1 = -1 := if_neg (by decide)

theorem sg_add (a b : ZMod 2) : sg k (a + b) = sg k a * sg k b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sg, h2]

theorem sg_mul_self (a : ZMod 2) : sg k a * sg k a = 1 := by
  rw [← sg_add, CharTwo.add_self_eq_zero, sg_zero]

theorem sg_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sg k (∑ i ∈ s, f i) = ∏ i ∈ s, sg k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Parity of the factors standing before position `j`. -/
def bef (j : ι) (o : ι → ZMod 2) : ZMod 2 := ∑ i, if i < j then o i else 0

/-- Parity of the number of inverted pairs of odd factors. -/
def kinv (σ : Equiv.Perm ι) (o : ι → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, if i < j ∧ σ j < σ i then o i * o j else 0

theorem kinv_one (o : ι → ZMod 2) : kinv 1 o = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro ⟨h₁, h₂⟩
  exact lt_asymm h₁ h₂

theorem kinv_zero (σ : Equiv.Perm ι) : kinv σ (0 : ι → ZMod 2) = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  simp

/-- Only pairs of distinct odd factors contribute. -/
theorem kinv_eq_zero_of_subsingleton (σ : Equiv.Perm ι) (o : ι → ZMod 2)
    (h : ∀ i j, o i ≠ 0 → o j ≠ 0 → i = j) : kinv σ o = 0 := by
  unfold kinv
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · by_contra hne
    have hi : o i ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    have hj : o j ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact hij.1.ne (h i j hi hj)
  · rfl

theorem kinv_comp (σ τ : Equiv.Perm ι) (o : ι → ZMod 2) :
    kinv σ (o ∘ τ.symm) =
      ∑ i, ∑ j, if τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0 := by
  unfold kinv
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp τ]
  simp

/-- The cocycle identity for the Koszul sign. -/
theorem kinv_mul (σ τ : Equiv.Perm ι) (o : ι → ZMod 2) :
    kinv (σ * τ) o = kinv τ o + kinv σ (o ∘ τ.symm) := by
  have h3 : (∑ i, ∑ j, if τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0 : ZMod 2) =
      (∑ i, ∑ j, if i < j ∧ τ i < τ j ∧ σ (τ j) < σ (τ i) then o i * o j else 0) +
      (∑ i, ∑ j, if i < j ∧ τ j < τ i ∧ σ (τ i) < σ (τ j) then o i * o j else 0) := by
    rw [sum_comm (f := fun i j =>
      if i < j ∧ τ j < τ i ∧ σ (τ i) < σ (τ j) then o i * o j else 0), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h
      simp
    · simp [h, not_lt.mpr h.le, mul_comm]
  rw [kinv_comp, h3]
  unfold kinv
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hτ : τ i ≠ τ j := fun h => hij.ne (τ.injective h)
    have hσ : σ (τ i) ≠ σ (τ j) := fun h => hτ (σ.injective h)
    rcases lt_or_gt_of_ne hτ with h1 | h1 <;> rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [hij, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le, Equiv.Perm.mul_apply,
        CharTwo.add_self_eq_zero]
  · simp [hij]

theorem bef_comp (σ : Equiv.Perm ι) (l : ι) (o : ι → ZMod 2) :
    bef (σ l) (o ∘ σ.symm) = ∑ i, if σ i < σ l then o i else 0 := by
  unfold bef
  rw [← Equiv.sum_comp σ]
  simp

/-- Changing the parity of one factor changes the sign by the factors it has to cross. -/
theorem kinv_update (σ : Equiv.Perm ι) (o : ι → ZMod 2) (l : ι) :
    kinv σ (Function.update o l (o l + 1)) = kinv σ o + bef l o + bef (σ l) (o ∘ σ.symm) := by
  have hu (i : ι) : Function.update o l (o l + 1) i = o i + if i = l then 1 else 0 := by
    by_cases h : i = l
    · subst h
      simp
    · simp [h]
  have key (i j : ι) : (if i < j ∧ σ j < σ i then
        (o i + if i = l then 1 else 0) * (o j + if j = l then 1 else 0) else 0 : ZMod 2) =
      (if i < j ∧ σ j < σ i then o i * o j else 0) +
        (if i = l then (if l < j ∧ σ j < σ l then o j else 0) else 0) +
        (if j = l then (if i < l ∧ σ l < σ i then o i else 0) else 0) := by
    by_cases hi : i = l <;> by_cases hj : j = l
    · subst hi
      subst hj
      simp
    · subst hi
      by_cases h : i < j ∧ σ j < σ i
      · simp [h, hj, add_mul]
      · simp [h, hj]
    · subst hj
      by_cases h : i < j ∧ σ j < σ i
      · simp [h, hi, mul_add]
      · simp [h, hi]
    · simp [hi, hj]
  unfold kinv
  simp_rw [hu, key, sum_add_distrib]
  have e1 : (∑ i, ∑ j, if i = l then (if l < j ∧ σ j < σ l then o j else 0) else 0 : ZMod 2) =
      ∑ j, if l < j ∧ σ j < σ l then o j else 0 := by
    rw [sum_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (mem_univ l) h
  have e2 : (∑ i, ∑ j, if j = l then (if i < l ∧ σ l < σ i then o i else 0) else 0 : ZMod 2) =
      ∑ i, if i < l ∧ σ l < σ i then o i else 0 := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (mem_univ l) h
  rw [e1, e2, bef_comp, add_assoc, add_assoc]
  congr 1
  unfold bef
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i l with h | h | h
  · have hσ : σ i ≠ σ l := fun e => h.ne (σ.injective e)
    rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [h, h2, not_lt.mpr h.le, not_lt.mpr h2.le, CharTwo.add_self_eq_zero]
  · subst h
    simp
  · have hσ : σ i ≠ σ l := fun e => h.ne' (σ.injective e)
    rcases lt_or_gt_of_ne hσ with h2 | h2 <;>
      simp [h, h2, not_lt.mpr h.le, not_lt.mpr h2.le]

end Signs

end OMA.EV

/- Signed tensor powers of a contractible differential module -/

namespace OMA.EV

open Function Finset

theorem sum_zmod_two {A : Type*} [AddCommMonoid A] (f : ZMod 2 → A) : ∑ a, f a = f 0 + f 1 := by
  have h : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, sum_pair (by decide)]

/-- The tensor power of a module over an index type. -/
abbrev TP (k : Type*) [CommRing k] (ι : Type*) (M : Type*) [AddCommGroup M] [Module k M] :=
  PiTensorProduct k fun _ : ι => M

/-- A module with a group action, a differential and a contraction onto a line. The contraction
is not required to be equivariant. -/
structure CTarget (k : Type*) [CommRing k] (Γ : Type*) [Monoid Γ] (T : Type*) [AddCommGroup T]
    [Module k T] where
  ρ : Γ →* Module.End k T
  D : Module.End k T
  s : Module.End k T
  ε : T →ₗ[k] k
  e : T
  D_ρ : ∀ g, D * ρ g = ρ g * D
  ε_ρ : ∀ g, ε ∘ₗ ρ g = ε
  htpy : D * s + s * D = 1 - LinearMap.smulRight ε e
  ε_e : ε e = 1
  ε_s : ε ∘ₗ s = 0
  D_e : D e = 0
  ε_D : ε ∘ₗ D = 0

/-- A `ZMod 2`-graded module with an odd differential, an augmentation and a contracting
homotopy. -/
structure ParCx (k : Type*) [CommRing k] (M : Type*) [AddCommGroup M] [Module k M] where
  P : ZMod 2 → Module.End k M
  d : Module.End k M
  s : Module.End k M
  ε : M →ₗ[k] k
  e : M
  P_add : P 0 + P 1 = 1
  P_P : ∀ a b, P a * P b = if a = b then P a else 0
  d_P : ∀ a, d * P a = P (a + 1) * d
  s_P : ∀ a, s * P a = P (a + 1) * s
  ε_P : ε ∘ₗ P 1 = 0
  P_e : P 0 e = e
  d_e : d e = 0
  ε_e : ε e = 1
  ε_d : ε ∘ₗ d = 0
  ε_s : ε ∘ₗ s = 0
  htpy : d * s + s * d = 1 - LinearMap.smulRight ε e

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)

/-- The sign involution. -/
def κ : Module.End k M := C.P 0 - C.P 1

/-- The projection onto the base point. -/
def ηε : Module.End k M := LinearMap.smulRight C.ε C.e

theorem ηε_apply (x : M) : C.ηε x = C.ε x • C.e := rfl

theorem ε_P0 : C.ε ∘ₗ C.P 0 = C.ε := by
  have h : C.ε ∘ₗ (C.P 0 + C.P 1) = C.ε := by
    rw [C.P_add]
    rfl
  rw [LinearMap.comp_add, C.ε_P, add_zero] at h
  exact h

theorem κ_P (a : ZMod 2) : C.κ * C.P a = sg k a • C.P a := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl
  · rw [κ, sub_mul, C.P_P, C.P_P, if_pos rfl, if_neg (by decide), sub_zero, sg_zero, one_smul]
  · rw [κ, sub_mul, C.P_P, C.P_P, if_neg (by decide), if_pos rfl, zero_sub, sg_one, neg_smul,
      one_smul]

theorem κ_apply {a : ZMod 2} {x : M} (h : C.P a x = x) : C.κ x = sg k a • x := by
  have := congrArg (fun f : Module.End k M => f x) (C.κ_P a)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, h] at this
  exact this

theorem ε_κ : C.ε ∘ₗ C.κ = C.ε := by
  rw [κ, LinearMap.comp_sub, C.ε_P0, C.ε_P, sub_zero]

theorem P1_e : C.P 1 C.e = 0 := by
  rw [← C.P_e]
  change (C.P 1 * C.P 0) C.e = 0
  rw [C.P_P, if_neg (by decide)]
  rfl

theorem κ_e : C.κ C.e = C.e := by
  rw [κ, LinearMap.sub_apply, C.P_e, C.P1_e, sub_zero]

theorem d_κ : C.d * C.κ = -(C.κ * C.d) := by
  have h0 := C.d_P 0
  have h1 := C.d_P 1
  rw [zero_add] at h0
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h1
  rw [κ, mul_sub, sub_mul, h0, h1, neg_sub]

theorem s_κ : C.s * C.κ = -(C.κ * C.s) := by
  have h0 := C.s_P 0
  have h1 := C.s_P 1
  rw [zero_add] at h0
  rw [show (1 + 1 : ZMod 2) = 0 by decide] at h1
  rw [κ, mul_sub, sub_mul, h0, h1, neg_sub]

theorem κ_ηε : C.κ * C.ηε = C.ηε := by
  ext x
  rw [Module.End.mul_apply, ηε_apply, map_smul, C.κ_e]

theorem ηε_κ : C.ηε * C.κ = C.ηε := by
  ext x
  rw [Module.End.mul_apply, ηε_apply, ηε_apply]
  congr 1
  exact congrArg (fun f : M →ₗ[k] k => f x) C.ε_κ

theorem d_ηε : C.d * C.ηε = 0 := by
  ext x
  rw [Module.End.mul_apply, ηε_apply, map_smul, C.d_e, smul_zero]
  rfl

theorem ηε_d : C.ηε * C.d = 0 := by
  ext x
  rw [Module.End.mul_apply, ηε_apply]
  have : C.ε (C.d x) = 0 := congrArg (fun f : M →ₗ[k] k => f x) C.ε_d
  rw [this, zero_smul]
  rfl

theorem ε_ηε : C.ε ∘ₗ C.ηε = C.ε := by
  ext x
  rw [LinearMap.comp_apply, ηε_apply, map_smul, C.ε_e, smul_eq_mul, mul_one]

theorem htpy' : C.d * C.s + C.s * C.d = 1 - C.ηε := C.htpy

section Tensor

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A family of homogeneous vectors with the given parities. -/
def IsHom (o : ι → ZMod 2) (x : ι → M) : Prop := ∀ i, C.P (o i) (x i) = x i

/-- The projection onto the tensors of a given parity pattern. -/
def proj (o : ι → ZMod 2) : Module.End k (TP k ι M) := PiTensorProduct.map fun i => C.P (o i)

omit [Fintype ι] [LinearOrder ι] in
theorem tmap_zero (F : ι → Module.End k M) (i : ι) (h : F i = 0) :
    PiTensorProduct.map F = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
  exact (PiTensorProduct.tprod k).map_coord_zero i (by rw [h]; rfl)

theorem sum_proj : ∑ o : ι → ZMod 2, C.proj (ι := ι) o = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, proj, PiTensorProduct.map_tprod,
    Module.End.one_apply]
  rw [← MultilinearMap.map_sum (PiTensorProduct.tprod k) (fun (i : ι) (a : ZMod 2) => C.P a (x i))]
  congr 1
  funext i
  rw [sum_zmod_two, ← LinearMap.add_apply, C.P_add]
  rfl

theorem ext_hom {N : Type*} [AddCommGroup N] [Module k N] (A B : (TP k ι M) →ₗ[k] N)
    (h : ∀ o x, C.IsHom o x → A (PiTensorProduct.tprod k x) = B (PiTensorProduct.tprod k x)) : A = B := by
  have key : ∀ o : ι → ZMod 2, A ∘ₗ C.proj o = B ∘ₗ C.proj o := by
    intro o
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, proj, PiTensorProduct.map_tprod]
    apply h o
    intro i
    change (C.P (o i) * C.P (o i)) (x i) = _
    rw [C.P_P, if_pos rfl]
  refine LinearMap.ext fun v => ?_
  have hv : v = ∑ o : ι → ZMod 2, C.proj o v := by
    rw [← LinearMap.sum_apply, C.sum_proj]
    rfl
  rw [hv, map_sum, map_sum]
  exact sum_congr rfl fun o _ => congrArg (fun f : (TP k ι M) →ₗ[k] N => f v) (key o)

omit [LinearOrder ι] in
theorem proj_tprod {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (o' : ι → ZMod 2) :
    C.proj o' (PiTensorProduct.tprod k x) = if o' = o then PiTensorProduct.tprod k x else 0 := by
  rw [proj, PiTensorProduct.map_tprod]
  split_ifs with h
  · subst h
    exact congrArg _ (funext hx)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply (PiTensorProduct.tprod k).map_coord_zero i
    rw [← hx i]
    change (C.P (o' i) * C.P (o i)) (x i) = 0
    rw [C.P_P, if_neg hi]
    rfl

/-- Multiply each parity pattern by a sign. -/
def signOp (φ : (ι → ZMod 2) → ZMod 2) : Module.End k (TP k ι M) :=
  ∑ o, sg k (φ o) • C.proj o

theorem signOp_tprod (φ : (ι → ZMod 2) → ZMod 2) {o : ι → ZMod 2} {x : ι → M}
    (hx : C.IsHom o x) : C.signOp φ (PiTensorProduct.tprod k x) = sg k (φ o) • PiTensorProduct.tprod k x := by
  rw [signOp, LinearMap.sum_apply, sum_eq_single o]
  · rw [LinearMap.smul_apply, C.proj_tprod hx, if_pos rfl]
  · intro o' _ ho'
    rw [LinearMap.smul_apply, C.proj_tprod hx, if_neg ho', smul_zero]
  · intro h
    exact absurd (mem_univ o) h

omit [Fintype ι] in
theorem isHom_update {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (A : Module.End k M)
    (c : ZMod 2) (hA : ∀ a, A * C.P a = C.P (a + c) * A) (l : ι) :
    C.IsHom (update o l (o l + c)) (update x l (A (x l))) := by
  intro i
  by_cases hi : i = l
  · subst hi
    rw [update_self, update_self]
    change (C.P (o i + c) * A) (x i) = _
    rw [← hA, Module.End.mul_apply, hx i]
  · rw [update_of_ne hi, update_of_ne hi]
    exact hx i

omit [Fintype ι] [LinearOrder ι] in
theorem isHom_comp {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) (σ : Equiv.Perm ι) :
    C.IsHom (o ∘ σ.symm) (x ∘ σ.symm) := fun i => hx (σ.symm i)

/-- The factors of the `l`-th summand of the differential. -/
def famD (l : ι) : ι → Module.End k M := update (fun i => if i < l then C.κ else 1) l C.d

/-- The differential of the tensor power. -/
def D : Module.End k (TP k ι M) := ∑ l, PiTensorProduct.map (C.famD l)

theorem D_tprod {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) :
    C.D (PiTensorProduct.tprod k x) = ∑ l, sg k (bef l o) • PiTensorProduct.tprod k (update x l (C.d (x l))) := by
  rw [D, LinearMap.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [PiTensorProduct.map_tprod]
  have h : (fun i => C.famD l i (x i)) =
      fun i => (if i < l then sg k (o i) else 1) • update x l (C.d (x l)) i := by
    funext i
    by_cases hi : i = l
    · subst hi
      simp [famD]
    · rw [famD, update_of_ne hi, update_of_ne hi]
      split_ifs with h
      · exact C.κ_apply (hx i)
      · rw [one_smul]
        rfl
  rw [h, MultilinearMap.map_smul_univ]
  congr 1
  rw [bef, sg_sum]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The signed permutation of the tensor factors. -/
def perm (σ : Equiv.Perm ι) : Module.End k (TP k ι M) :=
  (PiTensorProduct.reindex k (fun _ : ι => M) σ).toLinearMap ∘ₗ C.signOp (kinv σ)

theorem perm_tprod (σ : Equiv.Perm ι) {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x) :
    C.perm σ (PiTensorProduct.tprod k x) = sg k (kinv σ o) • PiTensorProduct.tprod k (x ∘ σ.symm) := by
  rw [perm, LinearMap.comp_apply, C.signOp_tprod _ hx, map_smul]
  congr 1
  exact PiTensorProduct.reindex_tprod σ x

theorem perm_one : C.perm (1 : Equiv.Perm ι) = 1 := by
  apply C.ext_hom
  intro o x hx
  rw [C.perm_tprod _ hx, kinv_one, sg_zero, one_smul]
  rfl

theorem perm_mul (σ τ : Equiv.Perm ι) : C.perm (σ * τ) = C.perm σ * C.perm τ := by
  apply C.ext_hom
  intro o x hx
  rw [Module.End.mul_apply, C.perm_tprod _ hx, C.perm_tprod _ hx, map_smul,
    C.perm_tprod _ (C.isHom_comp hx τ), smul_smul, kinv_mul, sg_add]
  rfl

theorem perm_D (σ : Equiv.Perm ι) : C.perm σ * C.D = C.D * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  rw [Module.End.mul_apply, Module.End.mul_apply, C.D_tprod hx, C.perm_tprod σ hx, map_sum,
    map_smul, C.D_tprod (C.isHom_comp hx σ), smul_sum,
    ← Equiv.sum_comp σ (fun l' => sg k (kinv σ o) • sg k (bef l' (o ∘ σ.symm)) •
      PiTensorProduct.tprod k (update (x ∘ σ.symm) l' (C.d ((x ∘ σ.symm) l'))))]
  refine sum_congr rfl fun l _ => ?_
  have hd : ∀ a, C.d * C.P a = C.P (a + 1) * C.d := C.d_P
  rw [map_smul, C.perm_tprod σ (C.isHom_update hx C.d 1 hd l), smul_smul, smul_smul, kinv_update,
    sg_add, sg_add]
  have hu : update (x ∘ σ.symm) (σ l) (C.d ((x ∘ σ.symm) (σ l))) =
      update x l (C.d (x l)) ∘ σ.symm := by
    rw [update_comp_equiv, Equiv.symm_symm, comp_apply, Equiv.symm_apply_apply]
  rw [hu]
  congr 1
  have h1 := sg_mul_self (k := k) (bef l o)
  linear_combination (sg k (kinv σ o) * sg k (bef (σ l) (o ∘ σ.symm))) * h1

/-- Apply the same endomorphism to every factor. -/
def dg (A : Module.End k M) : Module.End k (TP k ι M) := PiTensorProduct.map fun _ => A

omit [Fintype ι] [LinearOrder ι] in
theorem dg_one : dg (ι := ι) (1 : Module.End k M) = 1 := PiTensorProduct.map_one

omit [Fintype ι] [LinearOrder ι] in
theorem dg_mul (A B : Module.End k M) : dg (ι := ι) (A * B) = dg A * dg B :=
  PiTensorProduct.map_mul _ _

theorem κ_comm (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) : A * C.κ = C.κ * A := by
  rw [κ, mul_sub, sub_mul, hA, hA]

theorem perm_dg (σ : Equiv.Perm ι) (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) :
    C.perm σ * dg A = dg A * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  have hx' : C.IsHom o fun i => A (x i) := by
    intro i
    change (C.P (o i) * A) (x i) = _
    rw [← hA, Module.End.mul_apply, hx i]
  rw [Module.End.mul_apply, Module.End.mul_apply, dg, PiTensorProduct.map_tprod, C.perm_tprod σ hx',
    C.perm_tprod σ hx, map_smul, PiTensorProduct.map_tprod]
  rfl

theorem dg_D (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A)
    (hd : A * C.d = C.d * A) : dg A * C.D (ι := ι) = C.D * dg A := by
  rw [D, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [dg, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext i
  by_cases hi : i = l
  · subst hi
    simp only [famD, update_self]
    exact hd
  · simp only [famD, update_of_ne hi]
    split_ifs
    · exact C.κ_comm A hA
    · rw [mul_one, one_mul]

section Action

variable {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
  (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g)

/-- The action on the tensor power: permute the factors with the Koszul sign and act on each
of them. -/
def act (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) : Γ →* Module.End k (TP k ι M) where
  toFun g := C.perm (π g) * dg (ρ g)
  map_one' := by rw [map_one, map_one, C.perm_one, dg_one, one_mul]
  map_mul' g h := by
    rw [map_mul, map_mul, C.perm_mul, dg_mul, mul_assoc, ← mul_assoc (C.perm (π h)),
      C.perm_dg (π h) (ρ g) (hP g), mul_assoc, mul_assoc]

theorem act_apply (g : Γ) : C.act π ρ hP g = C.perm (π g) * dg (ρ g) := rfl

theorem D_act (hd : ∀ g, ρ g * C.d = C.d * ρ g) (g : Γ) :
    C.D * C.act π ρ hP g = C.act π ρ hP g * C.D := by
  rw [act_apply, ← mul_assoc, ← C.perm_D, mul_assoc, mul_assoc, C.dg_D (ρ g) (hP g) (hd g)]

end Action

end Tensor

end ParCx

end OMA.EV

/- Contraction, functionals and slot operators on signed tensor powers -/

namespace OMA.EV

open Function Finset

section Functionals

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]
variable {ι : Type*} [Fintype ι]

/-- The product of a family of linear functionals, as a functional on the tensor power. -/
def Phi (F : ι → M →ₗ[k] k) : TP k ι M →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k ι k).compLinearMap F)

theorem Phi_tprod (F : ι → M →ₗ[k] k) (x : ι → M) :
    Phi F (PiTensorProduct.tprod k x) = ∏ i, F i (x i) := by
  rw [Phi, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

theorem Phi_zero (F : ι → M →ₗ[k] k) (i : ι) (h : F i = 0) : Phi F = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Phi_tprod, LinearMap.zero_apply]
  exact prod_eq_zero (mem_univ i) (by rw [h]; rfl)

theorem Phi_tmap (F : ι → M →ₗ[k] k) (A : ι → Module.End k M) :
    Phi F ∘ₗ PiTensorProduct.map A = Phi fun i => F i ∘ₗ A i := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod, Phi_tprod]

end Functionals

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem tmap_update_sub (F : ι → Module.End k M) (i : ι) (u v : Module.End k M) :
    PiTensorProduct.map (update F i (u - v)) =
      PiTensorProduct.map (update F i u) - PiTensorProduct.map (update F i v) := by
  rw [eq_sub_iff_add_eq, ← PiTensorProduct.map_update_add, sub_add_cancel]

/-- Base points in the factors before `j`. -/
def baseS (j : ι) : ι → Module.End k M := fun i => if i < j then C.ηε else 1

/-- The factors of the `j`-th summand of the contraction. -/
def famS (j : ι) : ι → Module.End k M := update (C.baseS j) j C.s

/-- The contraction of the tensor power. -/
def sT : Module.End k (TP k ι M) := ∑ j, PiTensorProduct.map (C.famS j)

/-- The projection of the tensor power onto its base point. -/
def ET : Module.End k (TP k ι M) := PiTensorProduct.map fun _ => C.ηε

omit [Fintype ι] in
theorem cross (l j : ι) :
    PiTensorProduct.map (C.famD l) * PiTensorProduct.map (C.famS j) +
      PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l) =
    if l = j then PiTensorProduct.map (C.baseS j) -
      PiTensorProduct.map (update (C.baseS j) j C.ηε) else 0 := by
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  rcases lt_trichotomy l j with h | h | h
  · rw [if_neg h.ne, tmap_zero _ l ?_, tmap_zero _ l ?_, add_zero]
    · simp only [famS, famD, update_self, update_of_ne h.ne, baseS, if_pos h]
      exact C.ηε_d
    · simp only [famS, famD, update_self, update_of_ne h.ne, baseS, if_pos h]
      exact C.d_ηε
  · subst h
    rw [if_pos rfl]
    have h1 : (fun i => C.famD l i * C.famS l i) = update (C.baseS l) l (C.d * C.s) := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [famD, famS]
      · simp only [famD, famS, update_of_ne hi, baseS]
        split_ifs
        · exact C.κ_ηε
        · exact one_mul 1
    have h2 : (fun i => C.famS l i * C.famD l i) = update (C.baseS l) l (C.s * C.d) := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [famD, famS]
      · simp only [famD, famS, update_of_ne hi, baseS]
        split_ifs
        · exact C.ηε_κ
        · exact one_mul 1
    rw [h1, h2, ← PiTensorProduct.map_update_add, C.htpy', tmap_update_sub]
    congr 2
    refine update_eq_self_iff.mpr ?_
    simp [baseS]
  · rw [if_neg h.ne']
    have h2 : (fun i => C.famS j i * C.famD l i) =
        update (fun i => C.famD l i * C.famS j i) j (C.s * C.κ) := by
      funext i
      by_cases hi : i = j
      · subst hi
        rw [update_self]
        simp only [famS, famD, update_self, update_of_ne h.ne, if_pos h]
      · rw [update_of_ne hi]
        simp only [famS, update_of_ne hi, baseS]
        split_ifs with hij
        · have hil : i < l := hij.trans h
          simp only [famD, update_of_ne hil.ne, if_pos hil]
          rw [C.ηε_κ, C.κ_ηε]
        · rw [one_mul, mul_one]
    have h1 : (fun i => C.famD l i * C.famS j i) =
        update (fun i => C.famD l i * C.famS j i) j (C.κ * C.s) := by
      symm
      refine update_eq_self_iff.mpr ?_
      simp only [famS, famD, update_self, update_of_ne h.ne, if_pos h]
    rw [h2]
    nth_rewrite 1 [h1]
    rw [← PiTensorProduct.map_update_add, C.s_κ, add_neg_cancel]
    exact tmap_zero _ j (update_self _ _ _)

theorem telescope : ∑ j : ι, (PiTensorProduct.map (C.baseS j) -
    PiTensorProduct.map (update (C.baseS j) j C.ηε)) = 1 - C.ET := by
  let e := monoEquivOfFin ι rfl
  let V : ℕ → ι → Module.End k M := fun n i => if ((e.symm i : Fin _) : ℕ) < n then C.ηε else 1
  have h1 : ∀ j, C.baseS j = V (e.symm j) := by
    intro j
    funext i
    have : i < j ↔ ((e.symm i : Fin _) : ℕ) < (e.symm j : Fin _) := by
      rw [← Fin.lt_def, OrderIso.lt_iff_lt]
    simp only [baseS, V, this]
  have h2 : ∀ j, update (C.baseS j) j C.ηε = V ((e.symm j : Fin _) + 1) := by
    intro j
    funext i
    by_cases hi : i = j
    · subst hi
      simp [V]
    · rw [update_of_ne hi]
      have : i < j ↔ ((e.symm i : Fin _) : ℕ) < (e.symm j : Fin _) + 1 := by
        rw [Nat.lt_succ_iff, ← Fin.le_def, OrderIso.le_iff_le]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hi⟩
      simp only [baseS, V, this]
  simp_rw [h2, h1]
  rw [← Equiv.sum_comp e.toEquiv]
  simp only [RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => PiTensorProduct.map (V n) - PiTensorProduct.map (V (n + 1))) (Fintype.card ι),
    sum_range_sub']
  congr 1
  · have : V 0 = fun _ => 1 := by
      funext i
      simp [V]
    rw [this]
    exact PiTensorProduct.map_one
  · have : V (Fintype.card ι) = fun _ => C.ηε := by
      funext i
      simp [V]
    rw [this]
    rfl

/-- The contraction identity on the tensor power. -/
theorem D_sT : C.D * C.sT (ι := ι) + C.sT * C.D = 1 - C.ET := by
  have h : C.D * C.sT (ι := ι) + C.sT * C.D =
      ∑ l, ∑ j, (PiTensorProduct.map (C.famD l) * PiTensorProduct.map (C.famS j) +
        PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l)) := by
    rw [D, sT, sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ)
      (f := fun j l => PiTensorProduct.map (C.famS j) * PiTensorProduct.map (C.famD l))]
    simp_rw [← sum_add_distrib]
  rw [h]
  simp_rw [C.cross, sum_ite_eq, mem_univ, if_true]
  exact C.telescope

/-- The augmentation of the tensor power. -/
def εT : TP k ι M →ₗ[k] k := Phi fun _ => C.ε

/-- The base point of the tensor power. -/
def eT : TP k ι M := PiTensorProduct.tprod k fun _ => C.e

omit [LinearOrder ι] in
theorem ET_eq : C.ET (ι := ι) = LinearMap.smulRight C.εT C.eT := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, ET, PiTensorProduct.map_tprod,
    LinearMap.smulRight_apply, εT, Phi_tprod, eT]
  exact (PiTensorProduct.tprod k).map_smul_univ (fun i => C.ε (x i)) (fun _ => C.e)

theorem εT_sT : C.εT (ι := ι) ∘ₗ C.sT = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, sT, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun j _ => ?_
  change (C.εT ∘ₗ PiTensorProduct.map (C.famS j)) v = 0
  rw [εT, Phi_tmap, Phi_zero _ j]
  · rfl
  · simp only [famS, update_self]
    exact C.ε_s

theorem εT_D : C.εT (ι := ι) ∘ₗ C.D = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, D, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun l _ => ?_
  change (C.εT ∘ₗ PiTensorProduct.map (C.famD l)) v = 0
  rw [εT, Phi_tmap, Phi_zero _ l]
  · rfl
  · simp only [famD, update_self]
    exact C.ε_d

theorem D_eT : C.D (C.eT (ι := ι)) = 0 := by
  rw [D, LinearMap.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [eT, PiTensorProduct.map_tprod]
  apply (PiTensorProduct.tprod k).map_coord_zero l
  simp only [famD, update_self]
  exact C.d_e

omit [LinearOrder ι] in
theorem εT_eT : C.εT (C.eT (ι := ι)) = 1 := by
  rw [εT, eT, Phi_tprod]
  simp only [C.ε_e, prod_const_one]

/-- Functionals vanishing on odd vectors do not see the Koszul sign. -/
theorem Phi_perm (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.P 1 = 0) (σ : Equiv.Perm ι) :
    Phi F ∘ₗ C.perm σ = Phi fun i => F (σ i) := by
  apply C.ext_hom
  intro o x hx
  rw [LinearMap.comp_apply, C.perm_tprod σ hx, map_smul, Phi_tprod, Phi_tprod]
  have hprod : ∏ i, F i ((x ∘ σ.symm) i) = ∏ i, F (σ i) (x i) := by
    rw [← Equiv.prod_comp σ]
    simp
  rw [hprod]
  by_cases ho : o = 0
  · subst ho
    rw [kinv_zero, sg_zero, one_smul]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ho
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hi1 : o i = 1 := h2 _ hi
    have hz : F (σ i) (x i) = 0 := by
      rw [← hx i, hi1]
      exact congrArg (fun f : M →ₗ[k] k => f (x i)) (hF (σ i))
    rw [prod_eq_zero (mem_univ i) hz, smul_zero]

section Action

variable {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
  (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g)

theorem Phi_act (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.P 1 = 0) (g : Γ) :
    Phi F ∘ₗ C.act π ρ hP g = Phi fun i => F (π g i) ∘ₗ ρ g := by
  rw [act_apply]
  change (Phi F ∘ₗ C.perm (π g)) ∘ₗ dg (ρ g) = _
  rw [C.Phi_perm F hF, dg, Phi_tmap]

theorem εT_act (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) (g : Γ) :
    C.εT ∘ₗ C.act π ρ hP g = C.εT := by
  rw [εT, C.Phi_act π ρ hP _ (fun _ => C.ε_P)]
  simp only [hε]

/-- The signed tensor power as a contractible target. -/
def tensorTarget (hd : ∀ g, ρ g * C.d = C.d * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) :
    CTarget k Γ (TP k ι M) where
  ρ := C.act π ρ hP
  D := C.D
  s := C.sT
  ε := C.εT
  e := C.eT
  D_ρ := C.D_act π ρ hP hd
  ε_ρ := C.εT_act π ρ hP hε
  htpy := by rw [C.D_sT, C.ET_eq]
  ε_e := C.εT_eT
  ε_s := C.εT_sT
  D_e := C.D_eT
  ε_D := C.εT_D

omit [Fintype ι] [LinearOrder ι] in
/-- The module itself as a contractible target. -/
def baseTarget (hd : ∀ g, ρ g * C.d = C.d * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) :
    CTarget k Γ M where
  ρ := ρ
  D := C.d
  s := C.s
  ε := C.ε
  e := C.e
  D_ρ g := (hd g).symm
  ε_ρ := hε
  htpy := C.htpy
  ε_e := C.ε_e
  ε_s := C.ε_s
  D_e := C.d_e
  ε_D := C.ε_d

end Action

/-- An endomorphism applied to a single factor. -/
def slot (j : ι) (A : Module.End k M) : Module.End k (TP k ι M) :=
  PiTensorProduct.map (update (fun _ => 1) j A)

omit [Fintype ι] in
theorem slot_tprod (j : ι) (A : Module.End k M) (x : ι → M) :
    slot j A (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (update x j (A (x j))) := by
  rw [slot, PiTensorProduct.map_tprod]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp [update_of_ne hi]

/-- A slot operator commutes with the differential if it commutes with the differential of the
factor and with the sign involution, the latter being needed only if later factors exist. -/
theorem slot_D (j : ι) (A : Module.End k M) (hd : A * C.d = C.d * A)
    (hκ : (∃ l, j < l) → A * C.κ = C.κ * A) : slot j A * C.D = C.D * slot j A := by
  rw [D, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp only [update_self]
    by_cases hl : i = l
    · subst hl
      simp only [famD, update_self]
      exact hd
    · simp only [famD, update_of_ne hl]
      split_ifs with h
      · exact hκ ⟨l, h⟩
      · rw [mul_one, one_mul]
  · simp only [update_of_ne hi]
    rw [mul_one, one_mul]

omit [Fintype ι] in
theorem slot_comm (i j : ι) (hij : i ≠ j) (A B : Module.End k M) :
    slot i A * slot j B = slot j B * slot i A := by
  rw [slot, slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext m
  by_cases hi : m = i
  · subst hi
    simp [update_of_ne hij]
  · by_cases hj : m = j
    · subst hj
      simp [update_of_ne hi]
    · simp [update_of_ne hi, update_of_ne hj]

omit [Fintype ι] in
theorem isHom_update_even {o : ι → ZMod 2} {x : ι → M} (hx : C.IsHom o x)
    (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) (j : ι) :
    C.IsHom o (update x j (A (x j))) := by
  intro i
  by_cases hi : i = j
  · subst hi
    rw [update_self]
    change (C.P (o i) * A) (x i) = _
    rw [← hA, Module.End.mul_apply, hx i]
  · rw [update_of_ne hi]
    exact hx i

theorem perm_slot (σ : Equiv.Perm ι) (j : ι) (A : Module.End k M)
    (hA : ∀ a, A * C.P a = C.P a * A) : C.perm σ * slot j A = slot (σ j) A * C.perm σ := by
  apply C.ext_hom
  intro o x hx
  rw [Module.End.mul_apply, Module.End.mul_apply, slot_tprod,
    C.perm_tprod σ (C.isHom_update_even hx A hA j), C.perm_tprod σ hx, map_smul, slot_tprod]
  congr 2
  rw [update_comp_equiv, Equiv.symm_symm, comp_apply, Equiv.symm_apply_apply]

omit [Fintype ι] in
theorem dg_slot (j : ι) (A B : Module.End k M) (h : B * A = A * B) :
    dg B * slot j A = slot j A * dg B := by
  rw [dg, slot, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext m
  by_cases hm : m = j
  · subst hm
    simp only [update_self]
    exact h
  · simp only [update_of_ne hm]
    rw [mul_one, one_mul]

theorem act_slot {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
    (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) (g : Γ) (j : ι) (hj : π g j = j)
    (A : Module.End k M) (hA : ∀ a, A * C.P a = C.P a * A) (h : ρ g * A = A * ρ g) :
    C.act π ρ hP g * slot j A = slot j A * C.act π ρ hP g := by
  rw [act_apply, mul_assoc, dg_slot j A (ρ g) h, ← mul_assoc, C.perm_slot (π g) j A hA, hj,
    mul_assoc]

omit [LinearOrder ι] in
theorem Phi_slot [DecidableEq ι] (F : ι → M →ₗ[k] k) (j : ι) (A : Module.End k M) :
    Phi F ∘ₗ PiTensorProduct.map (update (fun _ => (1 : Module.End k M)) j A) =
      Phi (update F j (F j ∘ₗ A)) := by
  rw [Phi_tmap]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp
  · simp only [update_of_ne hi]
    rfl

/-- Evaluate the augmentation on all factors but one. -/
def prFun (j : ι) (x : ι → M) : M := (∏ i, if i = j then 1 else C.ε (x i)) • x j

theorem prFun_update (j i₀ : ι) (m : ι → M) (v : M) :
    C.prFun j (update m i₀ v) =
      if i₀ = j then (∏ i, if i = j then 1 else C.ε (m i)) • v
      else (C.ε v * ∏ i ∈ univ.erase i₀, if i = j then 1 else C.ε (m i)) • m j := by
  unfold prFun
  split_ifs with h
  · subst h
    rw [update_self]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [update_of_ne hi]
  · rw [update_of_ne (Ne.symm h), ← mul_prod_erase univ _ (mem_univ i₀), if_neg h, update_self]
    congr 2
    refine prod_congr rfl fun i hi => ?_
    rw [update_of_ne (ne_of_mem_erase hi)]

theorem prFun_add (j i₀ : ι) (m : ι → M) (a b : M) :
    C.prFun j (update m i₀ (a + b)) = C.prFun j (update m i₀ a) + C.prFun j (update m i₀ b) := by
  rw [prFun_update, prFun_update, prFun_update]
  split_ifs
  · rw [smul_add]
  · rw [map_add, add_mul, add_smul]

theorem prFun_smul (j i₀ : ι) (m : ι → M) (c : k) (a : M) :
    C.prFun j (update m i₀ (c • a)) = c • C.prFun j (update m i₀ a) := by
  rw [prFun_update, prFun_update]
  split_ifs
  · rw [smul_comm]
  · rw [map_smul, smul_eq_mul, mul_assoc, mul_smul]

/-- The multilinear map evaluating the augmentation on all factors but one. -/
def prM (j : ι) : MultilinearMap k (fun _ : ι => M) M where
  toFun := C.prFun j
  map_update_add' := by
    intro inst m i₀ a b
    convert C.prFun_add j i₀ m a b
  map_update_smul' := by
    intro inst m i₀ c a
    convert C.prFun_smul j i₀ m c a

/-- The projection of the tensor power onto one factor. -/
def pr (j : ι) : TP k ι M →ₗ[k] M := PiTensorProduct.lift (C.prM j)

theorem pr_tprod (j : ι) (x : ι → M) :
    C.pr j (PiTensorProduct.tprod k x) = (∏ i, if i = j then 1 else C.ε (x i)) • x j :=
  PiTensorProduct.lift.tprod _

theorem pr_D (j : ι) : C.d ∘ₗ C.pr j = C.pr j ∘ₗ C.D := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pr_tprod, map_smul]
  rw [D, LinearMap.sum_apply, map_sum, sum_eq_single j]
  · rw [PiTensorProduct.map_tprod, pr_tprod]
    simp only [famD, update_self]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [update_of_ne hi]
      split_ifs
      · exact (congrArg (fun f : M →ₗ[k] k => f (x i)) C.ε_κ).symm
      · rfl
  · intro l _ hl
    rw [PiTensorProduct.map_tprod, pr_tprod, prod_eq_zero (mem_univ l), zero_smul]
    rw [if_neg hl]
    simp only [famD, update_self]
    exact congrArg (fun f : M →ₗ[k] k => f (x l)) C.ε_d
  · intro h
    exact absurd (mem_univ j) h

/-- A functional on one factor, extended by the augmentation on the other factors. -/
theorem cochain_pr (j : ι) (c : M →ₗ[k] k) :
    c ∘ₗ C.pr j = Phi (update (fun _ => C.ε) j c) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, pr_tprod, map_smul,
    smul_eq_mul, Phi_tprod]
  rw [← mul_prod_erase univ (fun i => (update (fun _ => C.ε) j c i) (x i)) (mem_univ j),
    ← mul_prod_erase univ (fun i => if i = j then (1 : k) else C.ε (x i)) (mem_univ j),
    if_pos rfl, one_mul, update_self, mul_comm]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [if_neg (ne_of_mem_erase hi), update_of_ne (ne_of_mem_erase hi)]

theorem ε_pr (j : ι) : C.ε ∘ₗ C.pr j = C.εT := by
  rw [C.cochain_pr j C.ε, εT]
  congr 1
  exact update_eq_self_iff.mpr rfl

theorem pr_perm (j : ι) (σ : Equiv.Perm ι) (hσ : σ j = j) : C.pr j ∘ₗ C.perm σ = C.pr j := by
  apply C.ext_hom
  intro o x hx
  rw [LinearMap.comp_apply, C.perm_tprod σ hx, map_smul, pr_tprod, pr_tprod]
  have hj : σ.symm j = j := by rw [Equiv.symm_apply_eq, hσ]
  have hprod : (∏ i, if i = j then (1 : k) else C.ε ((x ∘ σ.symm) i)) =
      ∏ i, if i = j then 1 else C.ε (x i) := by
    rw [← Equiv.prod_comp σ]
    refine prod_congr rfl fun i _ => ?_
    have hiff : σ i = j ↔ i = j := by
      constructor
      · intro h
        exact σ.injective (h.trans hσ.symm)
      · intro h
        rw [h, hσ]
    simp only [comp_apply, Equiv.symm_apply_apply, hiff]
  rw [hprod, comp_apply, hj]
  by_cases h : ∀ i, i ≠ j → o i = 0
  · have hsub : ∀ a b, o a ≠ 0 → o b ≠ 0 → a = b := by
      intro a b ha hb
      have haj : a = j := by
        by_contra hne
        exact ha (h a hne)
      have hbj : b = j := by
        by_contra hne
        exact hb (h b hne)
      rw [haj, hbj]
    rw [kinv_eq_zero_of_subsingleton σ o hsub, sg_zero, one_smul]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hz : (∏ i, if i = j then (1 : k) else C.ε (x i)) = 0 := by
      refine prod_eq_zero (mem_univ i) ?_
      rw [if_neg hij, ← hx i, h2 _ hi]
      exact congrArg (fun f : M →ₗ[k] k => f (x i)) C.ε_P
    rw [hz, zero_smul, smul_zero]

theorem pr_dg (j : ι) (A : Module.End k M) (hA : C.ε ∘ₗ A = C.ε) :
    C.pr j ∘ₗ dg A = A ∘ₗ C.pr j := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, dg,
    PiTensorProduct.map_tprod, pr_tprod, map_smul]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact congrArg (fun f : M →ₗ[k] k => f (x i)) hA

theorem pr_act {Γ : Type*} [Group Γ] (π : Γ →* Equiv.Perm ι) (ρ : Γ →* Module.End k M)
    (hP : ∀ g a, ρ g * C.P a = C.P a * ρ g) (hε : ∀ g, C.ε ∘ₗ ρ g = C.ε) (g : Γ) (j : ι)
    (hj : π g j = j) : C.pr j ∘ₗ C.act π ρ hP g = ρ g ∘ₗ C.pr j := by
  rw [act_apply]
  change (C.pr j ∘ₗ C.perm (π g)) ∘ₗ dg (ρ g) = _
  rw [C.pr_perm j (π g) hj, C.pr_dg j (ρ g) (hε g)]

end ParCx

end OMA.EV

/- The standard resolution as an ungraded contractible differential module -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Std

variable (k G : Type u) [CommRing k] [Group G]

/-- The module of `n`-simplices of the standard resolution. -/
abbrev Nn (n : ℕ) : Type u := MonoidAlgebra k (Fin (n + 1) → G)

/-- All simplices of the standard resolution. The instances are fixed so that the module
structure does not depend on the path by which it is found. -/
def StdM : Type u := ⨁ n, Nn k G n

instance : AddCommGroup (StdM k G) :=
  letI : AddCommMonoid (StdM k G) :=
    DirectSum.instAddCommMonoid ℕ fun n => Nn k G n
  letI : Module k (StdM k G) := (DirectSum.instModule : Module k (⨁ n, Nn k G n))
  Module.addCommMonoidToAddCommGroup k

instance : Module k (StdM k G) := (DirectSum.instModule : Module k (⨁ n, Nn k G n))

/-- The inclusion of the `n`-simplices. -/
def lofN (n : ℕ) : Nn k G n →ₗ[k] StdM k G := DirectSum.lof k ℕ (fun n => Nn k G n) n

/-- The projection onto the `n`-simplices. -/
def compN (n : ℕ) : StdM k G →ₗ[k] Nn k G n := DirectSum.component k ℕ (fun n => Nn k G n) n

variable {k G} in
/-- The linear map out of all simplices with prescribed restrictions to each dimension. -/
def ofFam {N : Type*} [AddCommMonoid N] [Module k N] (φ : ∀ n, Nn k G n →ₗ[k] N) :
    StdM k G →ₗ[k] N :=
  DirectSum.toModule k ℕ N φ

omit [Group G] in
variable {k G} in
theorem ofFam_lof {N : Type*} [AddCommMonoid N] [Module k N] (φ : ∀ n, Nn k G n →ₗ[k] N)
    (n : ℕ) (x : Nn k G n) : ofFam φ (lofN k G n x) = φ n x := by
  have h := DirectSum.toModule_lof k (M := fun n => Nn k G n) (N := N) (φ := φ) n x
  exact h

omit [Group G] in
variable {k G} in
theorem stdM_ext {N : Type*} [AddCommMonoid N] [Module k N] {ψ ψ' : StdM k G →ₗ[k] N}
    (H : ∀ n, ψ ∘ₗ lofN k G n = ψ' ∘ₗ lofN k G n) : ψ = ψ' := by
  have h := DirectSum.linearMap_ext k (M := fun n => Nn k G n) (N := N) (ψ := ψ) (ψ' := ψ') H
  exact h

omit [Group G] in
variable {k G} in
theorem compN_lof_self (n : ℕ) (x : Nn k G n) : compN k G n (lofN k G n x) = x := by
  have h := DirectSum.component.lof_self k (M := fun n => Nn k G n) n x
  exact h

variable {k G} in
theorem compN_lof_ne (n m : ℕ) (h : m ≠ n) (x : Nn k G m) : compN k G n (lofN k G m x) = 0 := by
  have h1 := DirectSum.component.of k (M := fun n => Nn k G n) n m x
  rw [dif_neg h] at h1
  exact h1

omit [Group G] in
variable {k G} in
theorem lofN_injective (n : ℕ) : Function.Injective (lofN k G n) := by
  have h := DirectSum.of_injective (β := fun n => Nn k G n) n
  exact h

/-- The differential of the standard resolution. -/
def dN (n : ℕ) : Nn k G (n + 1) →ₗ[k] Nn k G n := Rep.standardComplex.d k G (n + 1)

/-- The cone construction `(g₀, …, gₙ) ↦ (1, g₀, …, gₙ)`. -/
def coneN (n : ℕ) : Nn k G n →ₗ[k] Nn k G (n + 1) :=
  MonoidAlgebra.mapDomainLinearMap k k fun c : Fin (n + 1) → G => (Fin.cons 1 c : Fin (n + 2) → G)

/-- The augmentation. -/
def ε₀ : Nn k G 0 →ₗ[k] k :=
  (Finsupp.linearCombination k fun _ => (1 : k)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The base vertex. -/
def e₀ : Nn k G 0 := MonoidAlgebra.single (fun _ => 1) 1

/-- The diagonal action on simplices. -/
def ρN (n : ℕ) : G →* Module.End k (Nn k G n) := Representation.ofMulAction k G (Fin (n + 1) → G)

variable {k G}

theorem ρN_single (n : ℕ) (g : G) (c : Fin (n + 1) → G) (r : k) :
    ρN k G n g (MonoidAlgebra.single c r) = MonoidAlgebra.single (g • c) r :=
  Representation.ofMulAction_single g c r

omit [Group G] in
theorem ε₀_single (c : Fin 1 → G) (r : k) : ε₀ k G (MonoidAlgebra.single c r) = r := by
  simp [ε₀]

theorem coneN_single (n : ℕ) (c : Fin (n + 1) → G) (r : k) :
    coneN k G n (MonoidAlgebra.single c r) = MonoidAlgebra.single (Fin.cons 1 c) r :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

omit [Group G] in
theorem dN_single (n : ℕ) (c : Fin (n + 2) → G) :
    dN k G n (MonoidAlgebra.single c 1) =
      ∑ p : Fin (n + 2), MonoidAlgebra.single (c ∘ p.succAbove) ((-1 : k) ^ p.val) :=
  Rep.standardComplex.d_of c

theorem dN_dN (n : ℕ) : dN k G n ∘ₗ dN k G (n + 1) = 0 := by
  have h := (Rep.standardComplex k G).d_comp_d (n + 2) (n + 1) n
  have h2 := congrArg (fun f => (Rep.Hom.hom f).toLinearMap) h
  simp only [Rep.hom_comp_toLinearMap, Rep.standardComplex.d_eq] at h2
  exact h2

theorem dN_ρN (n : ℕ) (g : G) : dN k G n ∘ₗ ρN k G (n + 1) g = ρN k G n g ∘ₗ dN k G n := by
  have h := ((Rep.standardComplex k G).d (n + 1) n).hom.isIntertwining' g
  rw [Rep.standardComplex.d_eq] at h
  exact h

theorem ε₀_ρN (g : G) : ε₀ k G ∘ₗ ρN k G 0 g = ε₀ k G := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [ρN_single, ε₀_single]

theorem ε₀_dN : ε₀ k G ∘ₗ dN k G 0 = 0 := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [dN_single, Fin.sum_univ_two, ε₀_single]

theorem ε₀_e₀ : ε₀ k G (e₀ k G) = 1 := ε₀_single _ _

theorem dN_single_zero (c : Fin 2 → G) :
    dN k G 0 (MonoidAlgebra.single c 1) =
      MonoidAlgebra.single (c ∘ (0 : Fin 2).succAbove) 1 -
        MonoidAlgebra.single (c ∘ (1 : Fin 2).succAbove) 1 :=
  (dN_single 0 c).trans (by simp [Fin.sum_univ_two, sub_eq_add_neg])

/-- The cone is a contraction in degree zero. -/
theorem dN_coneN_zero : dN k G 0 ∘ₗ coneN k G 0 = LinearMap.id - (ε₀ k G).smulRight (e₀ k G) := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, coneN_single, dN_single_zero,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, ε₀_single, one_smul, e₀]
  have h0 : (Fin.cons 1 c : Fin 2 → G) ∘ (0 : Fin 2).succAbove = c := by
    funext i
    simp
  have h1 : (Fin.cons 1 c : Fin 2 → G) ∘ (1 : Fin 2).succAbove = fun _ => 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  rw [h0, h1]

/-- The cone is a contraction in positive degrees. -/
theorem dN_coneN_succ (n : ℕ) :
    dN k G (n + 1) ∘ₗ coneN k G (n + 1) + coneN k G n ∘ₗ dN k G n = LinearMap.id := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply, coneN_single,
    dN_single, LinearMap.id_apply, map_sum]
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons 1 c : Fin (n + 3) → G) ∘ (0 : Fin (n + 3)).succAbove = c := by
    funext i
    simp
  have hs : ∀ q : Fin (n + 2), (Fin.cons 1 c : Fin (n + 3) → G) ∘ q.succ.succAbove =
      Fin.cons 1 (c ∘ q.succAbove) := by
    intro q
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [h0]
  simp only [hs, Fin.val_zero, pow_zero, Fin.val_succ]
  rw [add_assoc, ← sum_add_distrib]
  have hz : ∀ q : Fin (n + 2),
      MonoidAlgebra.single (Fin.cons 1 (c ∘ q.succAbove) : Fin (n + 2) → G) ((-1 : k) ^ (q.val + 1)) +
        MonoidAlgebra.single (Fin.cons 1 (c ∘ q.succAbove)) ((-1 : k) ^ q.val) = 0 := by
    intro q
    rw [← MonoidAlgebra.single_add, pow_succ, mul_neg_one, neg_add_cancel, MonoidAlgebra.single_zero]
  simp only [hz, sum_const_zero, add_zero]

variable (k G)

/-- The summands of the differential. -/
def dFam : ∀ n, Nn k G n →ₗ[k] StdM k G
  | 0 => 0
  | n + 1 => lofN k G n ∘ₗ dN k G n

/-- The summands of the augmentation. -/
def εFam : ∀ n, Nn k G n →ₗ[k] k
  | 0 => ε₀ k G
  | _ + 1 => 0

/-- The differential on all simplices. -/
def dM : Module.End k (StdM k G) := ofFam (dFam k G)

/-- The contraction on all simplices. -/
def sM : Module.End k (StdM k G) :=
  ofFam fun n => lofN k G (n + 1) ∘ₗ coneN k G n

/-- The augmentation on all simplices. -/
def εM : StdM k G →ₗ[k] k := ofFam (εFam k G)

/-- The projection onto the simplices of a given parity. -/
def PM (a : ZMod 2) : Module.End k (StdM k G) :=
  ofFam fun n => if (n : ZMod 2) = a then lofN k G n else 0

/-- The base vertex among all simplices. -/
def eM : StdM k G := lofN k G 0 (e₀ k G)

/-- The diagonal action on all simplices. -/
def ρM : G →* Module.End k (StdM k G) where
  toFun g := ofFam fun n => lofN k G n ∘ₗ ρN k G n g
  map_one' := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, ofFam_lof]
    simp
  map_mul' g h := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, ofFam_lof, map_mul]

variable {k G}

omit [Group G] in
@[simp] theorem dM_lof_zero (x : Nn k G 0) : dM k G (lofN k G 0 x) = 0 := by
  rw [dM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem dM_lof_succ (n : ℕ) (x : Nn k G (n + 1)) :
    dM k G (lofN k G (n + 1) x) = lofN k G n (dN k G n x) := by
  rw [dM, ofFam_lof]
  rfl

@[simp] theorem sM_lof (n : ℕ) (x : Nn k G n) :
    sM k G (lofN k G n x) = lofN k G (n + 1) (coneN k G n x) := by
  rw [sM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem εM_lof_zero (x : Nn k G 0) : εM k G (lofN k G 0 x) = ε₀ k G x := by
  rw [εM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem εM_lof_succ (n : ℕ) (x : Nn k G (n + 1)) : εM k G (lofN k G (n + 1) x) = 0 := by
  rw [εM, ofFam_lof]
  rfl

omit [Group G] in
theorem PM_lof (a : ZMod 2) (n : ℕ) (x : Nn k G n) :
    PM k G a (lofN k G n x) = if (n : ZMod 2) = a then lofN k G n x else 0 := by
  rw [PM, ofFam_lof]
  split_ifs <;> rfl

@[simp] theorem ρM_lof (g : G) (n : ℕ) (x : Nn k G n) :
    ρM k G g (lofN k G n x) = lofN k G n (ρN k G n g x) :=
  ofFam_lof _ n x

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem zmod_succ_eq (n : ℕ) (a : ZMod 2) : ((n + 1 : ℕ) : ZMod 2) = a ↔ (n : ZMod 2) = a + 1 := by
  rw [Nat.cast_succ]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  constructor
  · intro h
    rw [← h, add_assoc, h2, add_zero]
  · intro h
    rw [h, add_assoc, h2, add_zero]

variable (k G)

/-- The standard resolution as a graded contractible differential module. -/
def stdCx : ParCx k (StdM k G) where
  P := PM k G
  d := dM k G
  s := sM k G
  ε := εM k G
  e := eM k G
  P_add := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, PM_lof, Module.End.one_apply]
    rcases zmod_two_cases (n : ZMod 2) with h | h <;> simp [h]
  P_P a b := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, PM_lof]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, PM_lof]
      split_ifs with h
      · rw [PM_lof, if_pos h]
      · rw [map_zero]
    · rw [if_neg hab, LinearMap.zero_apply]
      split_ifs with h
      · rw [PM_lof, if_neg (fun h' => hab (h'.symm.trans h))]
      · rw [map_zero]
  d_P a := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, PM_lof]
    cases n with
    | zero =>
      split_ifs <;> simp
    | succ n =>
      rw [dM_lof_succ, PM_lof]
      by_cases h : ((n + 1 : ℕ) : ZMod 2) = a
      · rw [if_pos h, if_pos ((zmod_succ_eq n a).mp h), dM_lof_succ]
      · rw [if_neg h, if_neg (fun h' => h ((zmod_succ_eq n a).mpr h')), map_zero]
  s_P a := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, PM_lof, sM_lof]
    by_cases h : (n : ZMod 2) = a
    · have h' : ((n + 1 : ℕ) : ZMod 2) = a + 1 := by rw [Nat.cast_succ, h]
      rw [if_pos h, if_pos h', sM_lof]
    · have h' : ¬ ((n + 1 : ℕ) : ZMod 2) = a + 1 := by
        rw [Nat.cast_succ]
        exact fun e => h (add_right_cancel e)
      rw [if_neg h, if_neg h', map_zero]
  ε_P := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, PM_lof, LinearMap.zero_apply]
    cases n with
    | zero => simp
    | succ n => split_ifs <;> simp
  P_e := by
    rw [eM, PM_lof, if_pos (by simp)]
  d_e := dM_lof_zero _
  ε_e := by
    rw [eM, εM_lof_zero, ε₀_e₀]
  ε_d := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [dM_lof_succ]
      cases n with
      | zero =>
        rw [εM_lof_zero]
        exact congrArg (fun f : Nn k G 1 →ₗ[k] k => f x) ε₀_dN
      | succ n => simp
  ε_s := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp
  htpy := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.sub_apply, Module.End.one_apply, LinearMap.smulRight_apply, sM_lof,
      dM_lof_succ]
    cases n with
    | zero =>
      rw [dM_lof_zero, map_zero, add_zero, εM_lof_zero]
      have h := congrArg (fun f : Nn k G 0 →ₗ[k] Nn k G 0 => f x) dN_coneN_zero
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply] at h
      rw [h, map_sub, map_smul]
      rfl
    | succ n =>
      rw [dM_lof_succ, sM_lof, εM_lof_succ, zero_smul, sub_zero, ← map_add]
      have h := congrArg (fun f : Nn k G (n + 1) →ₗ[k] Nn k G (n + 1) => f x) (dN_coneN_succ n)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
      rw [h]

variable {k G}

theorem ρM_PM (g : G) (a : ZMod 2) : ρM k G g * PM k G a = PM k G a * ρM k G g := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, PM_lof, ρM_lof]
  split_ifs <;> simp

theorem ρM_dM (g : G) : ρM k G g * dM k G = dM k G * ρM k G g := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, ρM_lof]
  cases n with
  | zero => simp
  | succ n =>
    rw [dM_lof_succ, dM_lof_succ, ρM_lof]
    exact congrArg _ (congrArg (fun f : Nn k G (n + 1) →ₗ[k] Nn k G n => f x) (dN_ρN n g)).symm

theorem εM_ρM (g : G) : εM k G ∘ₗ ρM k G g = εM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρM_lof]
  cases n with
  | zero =>
    rw [εM_lof_zero, εM_lof_zero]
    exact congrArg (fun f : Nn k G 0 →ₗ[k] k => f x) (ε₀_ρN g)
  | succ n => simp

end Std

end OMA.EV

/- The comparison theorem for the standard resolution -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Engine

/-- A group acting on `G` by left translations through a homomorphism, together with an
equivariant retraction onto the group. It makes the simplices of `G` free over the group. -/
structure Triv (Γ : Type*) [Group Γ] (G : Type u) [Group G] where
  φ : Γ →* G
  τ : G → Γ
  τ_mul : ∀ γ g, τ (φ γ * g) = γ * τ g

/-- The group itself. -/
def Triv.self (G : Type u) [Group G] : Triv G G where
  φ := MonoidHom.id G
  τ := id
  τ_mul _ _ := rfl

/-- A subgroup, with the retraction given by a right transversal. -/
def Triv.ofSubgroup {G : Type u} [Group G] (H : Subgroup G) : Triv H G where
  φ := H.subtype
  τ g := ((Classical.choose_spec (H.exists_isComplement_right 1)).1.equiv g).fst
  τ_mul h g := congrArg Prod.fst
    ((Classical.choose_spec (H.exists_isComplement_right 1)).1.equiv_mul_left h g)

theorem CTarget.htpy_apply {k : Type*} [CommRing k] {Γ : Type*} [Monoid Γ] {T : Type*}
    [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T) (y : T) :
    𝒯.D (𝒯.s y) = y - 𝒯.ε y • 𝒯.e - 𝒯.s (𝒯.D y) := by
  have h := congrArg (fun F : Module.End k T => F y) 𝒯.htpy
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply,
    Module.End.one_apply, LinearMap.smulRight_apply] at h
  rw [← h, add_sub_cancel_right]

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

omit [Group G] in
theorem Nn_ext {n : ℕ} {T : Type*} [AddCommGroup T] [Module k T] {A B : Nn k G n →ₗ[k] T}
    (h : ∀ c, A (MonoidAlgebra.single c 1) = B (MonoidAlgebra.single c 1)) : A = B :=
  MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring (h c)

namespace Triv

/-- The action on the simplices of a fixed dimension. -/
def ρn (n : ℕ) : Γ →* Module.End k (Nn k G n) := (ρN k G n).comp t.φ

/-- The action on all simplices. -/
def ρm : Γ →* Module.End k (StdM k G) := (ρM k G).comp t.φ

theorem ρm_lof (γ : Γ) (n : ℕ) (x : Nn k G n) :
    t.ρm γ (lofN k G n x) = lofN k G n (t.ρn n γ x) := ρM_lof _ n x

theorem lof_ρn (γ : Γ) (n : ℕ) : lofN k G n ∘ₗ t.ρn n γ = t.ρm γ ∘ₗ lofN k G n :=
  LinearMap.ext fun x => (t.ρm_lof γ n x).symm

theorem dN_ρn (n : ℕ) (γ : Γ) : dN k G n ∘ₗ t.ρn (n + 1) γ = t.ρn n γ ∘ₗ dN k G n :=
  dN_ρN n (t.φ γ)

section Average

variable {T : Type*} [AddCommGroup T] [Module k T] (ρT : Γ →* Module.End k T)

/-- The equivariant map with prescribed values on the simplices starting at the base point of
their orbit. -/
def av (n : ℕ) (A : Nn k G n →ₗ[k] T) : Nn k G n →ₗ[k] T :=
  (MonoidAlgebra.basis (Fin (n + 1) → G) k).constr k fun c =>
    ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1))

theorem av_single (n : ℕ) (A : Nn k G n →ₗ[k] T) (c : Fin (n + 1) → G) :
    t.av ρT n A (MonoidAlgebra.single c 1) =
      ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1)) := by
  have h := (MonoidAlgebra.basis (Fin (n + 1) → G) k).constr_basis k (fun c =>
    ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1))) c
  rwa [MonoidAlgebra.basis_apply] at h

theorem av_equivariant (n : ℕ) (A : Nn k G n →ₗ[k] T) (γ : Γ) :
    t.av ρT n A ∘ₗ t.ρn n γ = ρT γ ∘ₗ t.av ρT n A := by
  apply Nn_ext
  intro c
  simp only [LinearMap.comp_apply, ρn, MonoidHom.comp_apply, ρN_single, t.av_single]
  have h0 : (t.φ γ • c) 0 = t.φ γ * c 0 := rfl
  rw [h0, t.τ_mul, map_mul, map_mul, mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

theorem av_of_equivariant (n : ℕ) (A : Nn k G n →ₗ[k] T)
    (hA : ∀ γ, A ∘ₗ t.ρn n γ = ρT γ ∘ₗ A) : t.av ρT n A = A := by
  apply Nn_ext
  intro c
  rw [t.av_single]
  have h := congrArg (fun f : Nn k G n →ₗ[k] T =>
    f (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1)) (hA (t.τ (c 0)))
  simp only [LinearMap.comp_apply, ρn, MonoidHom.comp_apply, ρN_single, smul_inv_smul] at h
  exact h.symm

theorem comp_av {T' : Type*} [AddCommGroup T'] [Module k T'] (ρT' : Γ →* Module.End k T')
    (n : ℕ) (A : Nn k G n →ₗ[k] T) (B : T →ₗ[k] T') (hB : ∀ γ, B ∘ₗ ρT γ = ρT' γ ∘ₗ B) :
    B ∘ₗ t.av ρT n A = t.av ρT' n (B ∘ₗ A) := by
  apply Nn_ext
  intro c
  rw [LinearMap.comp_apply, t.av_single, t.av_single, LinearMap.comp_apply]
  exact congrArg (fun f : T →ₗ[k] T' => f _) (hB _)

theorem av_zero (n : ℕ) : t.av ρT n (0 : Nn k G n →ₗ[k] T) = 0 := by
  apply Nn_ext
  intro c
  rw [t.av_single, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- A functional invariant under the group is unchanged by averaging. -/
theorem comp_av_invariant (n : ℕ) (A : Nn k G n →ₗ[k] T) (ψ : T →ₗ[k] k)
    (hψ : ∀ γ, ψ ∘ₗ ρT γ = ψ) (hA : ∀ γ, (ψ ∘ₗ A) ∘ₗ t.ρn n γ = ψ ∘ₗ A) :
    ψ ∘ₗ t.av ρT n A = ψ ∘ₗ A := by
  rw [t.comp_av ρT (1 : Γ →* Module.End k k) n A ψ (fun γ => by rw [hψ]; rfl)]
  exact t.av_of_equivariant _ n _ (fun γ => by rw [hA]; rfl)

end Average

section Lift

variable {T : Type*} [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T)
  (f : StdM k G →ₗ[k] k)

/-- The graded pieces of the lift of a cocycle to a contractible target. -/
def liftN : ∀ n, Nn k G n →ₗ[k] T
  | 0 => t.av 𝒯.ρ 0 ((f ∘ₗ lofN k G 0).smulRight 𝒯.e)
  | n + 1 => t.av 𝒯.ρ (n + 1)
      ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e + 𝒯.s ∘ₗ liftN n ∘ₗ dN k G n)

/-- The lift of a cocycle to a contractible target. -/
def lift : StdM k G →ₗ[k] T := ofFam (t.liftN 𝒯 f)

theorem lift_lof (n : ℕ) (x : Nn k G n) : t.lift 𝒯 f (lofN k G n x) = t.liftN 𝒯 f n x :=
  ofFam_lof _ n x

theorem liftN_equivariant (n : ℕ) (γ : Γ) :
    t.liftN 𝒯 f n ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ t.liftN 𝒯 f n := by
  cases n <;> exact t.av_equivariant 𝒯.ρ _ _ γ

theorem lift_equivariant (γ : Γ) : t.lift 𝒯 f ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ t.lift 𝒯 f := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρm_lof, lift_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] T => F x) (t.liftN_equivariant 𝒯 f n γ)

variable (hinv : ∀ γ, f ∘ₗ t.ρm γ = f) (hcoc : f ∘ₗ dM k G = 0)

include hinv in
theorem f_lof_invariant (n : ℕ) (γ : Γ) :
    (f ∘ₗ lofN k G n) ∘ₗ t.ρn n γ = f ∘ₗ lofN k G n := by
  rw [LinearMap.comp_assoc, t.lof_ρn, ← LinearMap.comp_assoc, hinv]

include hinv in
theorem ε_liftN (n : ℕ) : 𝒯.ε ∘ₗ t.liftN 𝒯 f n = f ∘ₗ lofN k G n := by
  have h0 : ∀ m, 𝒯.ε ∘ₗ (f ∘ₗ lofN k G m).smulRight 𝒯.e = f ∘ₗ lofN k G m := by
    intro m
    refine LinearMap.ext fun x => ?_
    simp [𝒯.ε_e]
  cases n with
  | zero =>
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ 0 _ = _
    rw [t.comp_av_invariant 𝒯.ρ 0 _ 𝒯.ε 𝒯.ε_ρ (by rw [h0]; exact t.f_lof_invariant f hinv 0), h0]
  | succ n =>
    have h1 : 𝒯.ε ∘ₗ ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e +
        𝒯.s ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n) = f ∘ₗ lofN k G (n + 1) := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp, add_zero]
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av_invariant 𝒯.ρ (n + 1) _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant f hinv (n + 1)), h1]

theorem D_liftN_zero : 𝒯.D ∘ₗ t.liftN 𝒯 f 0 = 0 := by
  change 𝒯.D ∘ₗ t.av 𝒯.ρ 0 _ = _
  rw [t.comp_av 𝒯.ρ 𝒯.ρ 0 _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
  have h : 𝒯.D ∘ₗ (f ∘ₗ lofN k G 0).smulRight 𝒯.e = 0 := by
    refine LinearMap.ext fun x => ?_
    simp [𝒯.D_e]
  rw [h, t.av_zero]

include hinv hcoc in
theorem D_liftN_succ (n : ℕ) :
    𝒯.D ∘ₗ t.liftN 𝒯 f (n + 1) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
  have key : ∀ n, 𝒯.D ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n = 0 →
      𝒯.D ∘ₗ t.liftN 𝒯 f (n + 1) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
    intro n h0
    change 𝒯.D ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av 𝒯.ρ 𝒯.ρ (n + 1) _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
    have hA : 𝒯.D ∘ₗ ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e +
        𝒯.s ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
      refine LinearMap.ext fun x => ?_
      have hD : 𝒯.D (t.liftN 𝒯 f n (dN k G n x)) = 0 :=
        congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) h0
      have hε : 𝒯.ε (t.liftN 𝒯 f n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : Nn k G n →ₗ[k] k => F (dN k G n x)) (t.ε_liftN 𝒯 f hinv n)
        have h2 := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hcoc
        simp only [LinearMap.comp_apply, dM_lof_succ, LinearMap.zero_apply] at h1 h2
        rw [h1, h2]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
        map_smul, 𝒯.D_e, smul_zero, zero_add]
      rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
    rw [hA]
    refine t.av_of_equivariant 𝒯.ρ (n + 1) _ (fun γ => ?_)
    rw [LinearMap.comp_assoc, t.dN_ρn, ← LinearMap.comp_assoc, t.liftN_equivariant,
      LinearMap.comp_assoc]
  induction n with
  | zero =>
    exact key 0 (by rw [← LinearMap.comp_assoc, t.D_liftN_zero, LinearMap.zero_comp])
  | succ n ih =>
    exact key (n + 1) (by
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, dN_dN, LinearMap.comp_zero])

include hinv hcoc in
theorem D_lift : 𝒯.D ∘ₗ t.lift 𝒯 f = t.lift 𝒯 f ∘ₗ dM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, lift_lof]
  cases n with
  | zero =>
    rw [dM_lof_zero, map_zero]
    exact congrArg (fun F : Nn k G 0 →ₗ[k] T => F x) (t.D_liftN_zero 𝒯 f)
  | succ n =>
    rw [dM_lof_succ, lift_lof]
    exact congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) (t.D_liftN_succ 𝒯 f hinv hcoc n)

include hinv in
theorem ε_lift : 𝒯.ε ∘ₗ t.lift 𝒯 f = f := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, lift_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] k => F x) (t.ε_liftN 𝒯 f hinv n)

end Lift

section Homotopy

variable {T : Type*} [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T)
  (C : StdM k G →ₗ[k] T) (u : StdM k G →ₗ[k] k)

/-- The graded pieces of a null-homotopy. -/
def htpyN : ∀ n, Nn k G n →ₗ[k] T
  | 0 => t.av 𝒯.ρ 0 (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e)
  | n + 1 => t.av 𝒯.ρ (n + 1)
      (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - htpyN n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e)

/-- The null-homotopy. -/
def htpy : StdM k G →ₗ[k] T := ofFam (t.htpyN 𝒯 C u)

theorem htpy_lof (n : ℕ) (x : Nn k G n) : t.htpy 𝒯 C u (lofN k G n x) = t.htpyN 𝒯 C u n x :=
  ofFam_lof _ n x

theorem htpyN_equivariant (n : ℕ) (γ : Γ) :
    t.htpyN 𝒯 C u n ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ t.htpyN 𝒯 C u n := by
  cases n <;> exact t.av_equivariant 𝒯.ρ _ _ γ

theorem htpy_equivariant (γ : Γ) : t.htpy 𝒯 C u ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ t.htpy 𝒯 C u := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρm_lof, htpy_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] T => F x) (t.htpyN_equivariant 𝒯 C u n γ)

variable (hCeq : ∀ γ, C ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ C) (hCD : 𝒯.D ∘ₗ C = C ∘ₗ dM k G)
  (huinv : ∀ γ, u ∘ₗ t.ρm γ = u) (hCu : 𝒯.ε ∘ₗ C = u ∘ₗ dM k G)

include hCeq in
theorem C_lof_equivariant (n : ℕ) (γ : Γ) :
    (C ∘ₗ lofN k G n) ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ C ∘ₗ lofN k G n := by
  rw [LinearMap.comp_assoc, t.lof_ρn, ← LinearMap.comp_assoc, hCeq, LinearMap.comp_assoc]

include huinv in
theorem ε_htpyN (n : ℕ) : 𝒯.ε ∘ₗ t.htpyN 𝒯 C u n = u ∘ₗ lofN k G n := by
  have h0 : ∀ m, 𝒯.ε ∘ₗ (u ∘ₗ lofN k G m).smulRight 𝒯.e = u ∘ₗ lofN k G m := by
    intro m
    refine LinearMap.ext fun x => ?_
    simp [𝒯.ε_e]
  cases n with
  | zero =>
    have h1 : 𝒯.ε ∘ₗ (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e) =
        u ∘ₗ lofN k G 0 := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp]
      exact zero_add _
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ 0 _ = _
    rw [t.comp_av_invariant 𝒯.ρ 0 _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant u huinv 0), h1]
  | succ n =>
    have h1 : 𝒯.ε ∘ₗ (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e) = u ∘ₗ lofN k G (n + 1) := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp, zero_add]
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av_invariant 𝒯.ρ (n + 1) _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant u huinv (n + 1)), h1]

include hCeq hCD hCu in
theorem D_htpyN_zero : 𝒯.D ∘ₗ t.htpyN 𝒯 C u 0 = C ∘ₗ lofN k G 0 := by
  change 𝒯.D ∘ₗ t.av 𝒯.ρ 0 _ = _
  rw [t.comp_av 𝒯.ρ 𝒯.ρ 0 _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
  have hA : 𝒯.D ∘ₗ (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e) =
      C ∘ₗ lofN k G 0 := by
    refine LinearMap.ext fun x => ?_
    have hD : 𝒯.D (C (lofN k G 0 x)) = 0 := by
      have h := congrArg (fun F : StdM k G →ₗ[k] T => F (lofN k G 0 x)) hCD
      simp only [LinearMap.comp_apply, dM_lof_zero, map_zero] at h
      exact h
    have hε : 𝒯.ε (C (lofN k G 0 x)) = 0 := by
      have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G 0 x)) hCu
      simp only [LinearMap.comp_apply, dM_lof_zero, map_zero] at h
      exact h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
      map_smul, 𝒯.D_e, smul_zero, add_zero]
    rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
  rw [hA]
  exact t.av_of_equivariant 𝒯.ρ 0 _ (t.C_lof_equivariant 𝒯 C hCeq 0)

include hCeq hCD huinv hCu in
theorem D_htpyN_succ (n : ℕ) : 𝒯.D ∘ₗ t.htpyN 𝒯 C u (n + 1) =
    C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
  have key : ∀ n, 𝒯.D ∘ₗ t.htpyN 𝒯 C u n ∘ₗ dN k G n = C ∘ₗ lofN k G n ∘ₗ dN k G n →
      𝒯.D ∘ₗ t.htpyN 𝒯 C u (n + 1) =
        C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
    intro n h0
    change 𝒯.D ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av 𝒯.ρ 𝒯.ρ (n + 1) _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
    have hA : 𝒯.D ∘ₗ (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e) =
        C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
      refine LinearMap.ext fun x => ?_
      have hD : 𝒯.D (C (lofN k G (n + 1) x) - t.htpyN 𝒯 C u n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : StdM k G →ₗ[k] T => F (lofN k G (n + 1) x)) hCD
        have h2 := congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) h0
        simp only [LinearMap.comp_apply, dM_lof_succ] at h1 h2
        rw [map_sub, h1, h2, sub_self]
      have hε : 𝒯.ε (C (lofN k G (n + 1) x) - t.htpyN 𝒯 C u n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hCu
        have h2 := congrArg (fun F : Nn k G n →ₗ[k] k => F (dN k G n x))
          (t.ε_htpyN 𝒯 C u huinv n)
        simp only [LinearMap.comp_apply, dM_lof_succ] at h1 h2
        rw [map_sub, h1, h2, sub_self]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
        map_smul, 𝒯.D_e, smul_zero, add_zero, LinearMap.sub_apply]
      rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
    rw [hA]
    refine t.av_of_equivariant 𝒯.ρ (n + 1) _ (fun γ => ?_)
    have e1 := t.C_lof_equivariant 𝒯 C hCeq (n + 1) γ
    have e2 : (t.htpyN 𝒯 C u n ∘ₗ dN k G n) ∘ₗ t.ρn (n + 1) γ =
        𝒯.ρ γ ∘ₗ t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
      rw [LinearMap.comp_assoc, t.dN_ρn, ← LinearMap.comp_assoc, t.htpyN_equivariant,
        LinearMap.comp_assoc]
    rw [LinearMap.sub_comp, LinearMap.comp_sub, e1, e2]
  induction n with
  | zero =>
    exact key 0 (by
      rw [← LinearMap.comp_assoc, t.D_htpyN_zero 𝒯 C u hCeq hCD hCu, LinearMap.comp_assoc])
  | succ n ih =>
    refine key (n + 1) ?_
    rw [← LinearMap.comp_assoc, ih, LinearMap.sub_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, dN_dN, LinearMap.comp_zero, sub_zero]

include hCeq hCD huinv hCu in
/-- A chain map into a contractible target which is zero on augmentations up to the coboundary
of `u` is null-homotopic. -/
theorem htpy_spec : C = 𝒯.D ∘ₗ t.htpy 𝒯 C u + t.htpy 𝒯 C u ∘ₗ dM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, htpy_lof]
  cases n with
  | zero =>
    rw [dM_lof_zero, map_zero, add_zero]
    exact (congrArg (fun F : Nn k G 0 →ₗ[k] T => F x)
      (t.D_htpyN_zero 𝒯 C u hCeq hCD hCu)).symm
  | succ n =>
    rw [dM_lof_succ, htpy_lof]
    have h := congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x)
      (t.D_htpyN_succ 𝒯 C u hCeq hCD huinv hCu n)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
    rw [h, sub_add_cancel]

include hCeq hCD huinv hCu in
/-- Cocycles of the target pull back along a null-homotopic map to coboundaries. -/
theorem exists_cobound (Ψ : T →ₗ[k] k) (hΨD : Ψ ∘ₗ 𝒯.D = 0) (hΨ : ∀ γ, Ψ ∘ₗ 𝒯.ρ γ = Ψ) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧ Ψ ∘ₗ C = w ∘ₗ dM k G := by
  refine ⟨Ψ ∘ₗ t.htpy 𝒯 C u, fun γ => ?_, ?_⟩
  · rw [LinearMap.comp_assoc, t.htpy_equivariant, ← LinearMap.comp_assoc, hΨ]
  · conv_lhs => rw [t.htpy_spec 𝒯 C u hCeq hCD huinv hCu]
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hΨD, LinearMap.zero_comp, zero_add,
      LinearMap.comp_assoc]

end Homotopy

end Triv

end Engine

end OMA.EV

/- Chain endomorphisms of the standard resolution lifting a homogeneous cocycle -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Degree

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

namespace Triv

/-- The standard resolution as a contractible target. -/
def base : CTarget k Γ (StdM k G) :=
  (stdCx k G).baseTarget t.ρm (fun γ => ρM_dM (t.φ γ)) (fun γ => εM_ρM (t.φ γ))

theorem av_lof (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n) :
    t.av t.ρm m (lofN k G n ∘ₗ A) = lofN k G n ∘ₗ t.av (t.ρn n) m A :=
  (t.comp_av (t.ρn n) t.ρm m A (lofN k G n) (fun γ => t.lof_ρn γ n)).symm

variable (f : StdM k G →ₗ[k] k)

/-- The chain endomorphism lifting a cocycle. -/
def lf : Module.End k (StdM k G) := t.lift t.base f

/-- The graded pieces of the chain endomorphism lifting a cocycle of degree `a`. -/
def rN (a : ℕ) : ∀ n, Nn k G (a + n) →ₗ[k] Nn k G n
  | 0 => t.av (t.ρn 0) a ((f ∘ₗ lofN k G a).smulRight (e₀ k G))
  | n + 1 => t.av (t.ρn (n + 1)) (a + n + 1) (coneN k G n ∘ₗ rN a n ∘ₗ dN k G (a + n))

theorem rN_equivariant (a n : ℕ) (γ : Γ) :
    t.rN f a n ∘ₗ t.ρn (a + n) γ = t.ρn n γ ∘ₗ t.rN f a n := by
  cases n <;> exact t.av_equivariant _ _ _ γ

theorem lf_equivariant (γ : Γ) : t.lf f * t.ρm γ = t.ρm γ * t.lf f :=
  t.lift_equivariant t.base f γ

variable (hinv : ∀ γ, f ∘ₗ t.ρm γ = f) (hcoc : f ∘ₗ dM k G = 0)

include hinv hcoc in
theorem dM_lf : dM k G * t.lf f = t.lf f * dM k G := t.D_lift t.base f hinv hcoc

include hinv in
theorem εM_lf : εM k G ∘ₗ t.lf f = f := t.ε_lift t.base f hinv

variable (a : ℕ) (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

omit [Group G] in
theorem zero_smulRight' {N : Type*} [AddCommGroup N] [Module k N] {M' : Type*}
    [AddCommGroup M'] [Module k M'] (x : M') : (0 : N →ₗ[k] k).smulRight x = 0 := by
  refine LinearMap.ext fun y => ?_
  simp

include hdeg in
theorem liftN_base_lt (m : ℕ) (hm : m < a) : t.liftN t.base f m = 0 := by
  induction m with
  | zero =>
    change t.av t.ρm 0 ((f ∘ₗ lofN k G 0).smulRight (eM k G)) = 0
    rw [hdeg 0 hm.ne, zero_smulRight', t.av_zero]
  | succ m ih =>
    change t.av t.ρm (m + 1) ((f ∘ₗ lofN k G (m + 1)).smulRight (eM k G) +
      sM k G ∘ₗ t.liftN t.base f m ∘ₗ dN k G m) = 0
    rw [hdeg (m + 1) hm.ne, zero_smulRight', ih (Nat.lt_of_succ_lt hm), LinearMap.zero_comp,
      LinearMap.comp_zero, add_zero, t.av_zero]

theorem smulRight_eM (m : ℕ) (g : Nn k G m →ₗ[k] k) :
    g.smulRight (eM k G) = lofN k G 0 ∘ₗ g.smulRight (e₀ k G) := by
  refine LinearMap.ext fun x => ?_
  simp [eM]

include hdeg in
theorem liftN_base_add (n : ℕ) : t.liftN t.base f (a + n) = lofN k G n ∘ₗ t.rN f a n := by
  induction n with
  | zero =>
    cases a with
    | zero =>
      change t.av t.ρm 0 ((f ∘ₗ lofN k G 0).smulRight (eM k G)) = _
      rw [smulRight_eM, t.av_lof]
      rfl
    | succ a' =>
      change t.av t.ρm (a' + 1) ((f ∘ₗ lofN k G (a' + 1)).smulRight (eM k G) +
        sM k G ∘ₗ t.liftN t.base f a' ∘ₗ dN k G a') = _
      rw [t.liftN_base_lt f (a' + 1) hdeg a' (Nat.lt_succ_self a'), LinearMap.zero_comp,
        LinearMap.comp_zero, add_zero, smulRight_eM, t.av_lof]
      rfl
  | succ n ih =>
    change t.av t.ρm (a + n + 1) ((f ∘ₗ lofN k G (a + n + 1)).smulRight (eM k G) +
      sM k G ∘ₗ t.liftN t.base f (a + n) ∘ₗ dN k G (a + n)) = _
    have hs : sM k G ∘ₗ (lofN k G n ∘ₗ t.rN f a n) ∘ₗ dN k G (a + n) =
        lofN k G (n + 1) ∘ₗ (coneN k G n ∘ₗ t.rN f a n ∘ₗ dN k G (a + n)) := by
      refine LinearMap.ext fun x => ?_
      simp
    rw [hdeg (a + n + 1) (by omega), zero_smulRight', zero_add, ih, hs, t.av_lof]
    rfl

include hdeg in
theorem lf_lof_lt (m : ℕ) (hm : m < a) (x : Nn k G m) : t.lf f (lofN k G m x) = 0 := by
  rw [lf, t.lift_lof, t.liftN_base_lt f a hdeg m hm]
  rfl

include hdeg in
theorem lf_lof_add (n : ℕ) (x : Nn k G (a + n)) :
    t.lf f (lofN k G (a + n) x) = lofN k G n (t.rN f a n x) := by
  rw [lf, t.lift_lof, t.liftN_base_add f a hdeg n]
  rfl

include hinv hcoc hdeg in
/-- The graded pieces form a chain map. -/
theorem rN_chain (n : ℕ) :
    dN k G n ∘ₗ t.rN f a (n + 1) = t.rN f a n ∘ₗ dN k G (a + n) := by
  refine LinearMap.ext fun x => lofN_injective n ?_
  have h := congrArg (fun F : Module.End k (StdM k G) => F (lofN k G (a + n + 1) x))
    (t.dM_lf f hinv hcoc)
  simp only [Module.End.mul_apply, dM_lof_succ] at h
  have h1 : t.lf f (lofN k G (a + n + 1) x) = lofN k G (n + 1) (t.rN f a (n + 1) x) :=
    t.lf_lof_add f a hdeg (n + 1) x
  rw [h1, dM_lof_succ, t.lf_lof_add f a hdeg n] at h
  exact h

include hinv hdeg in
theorem ε₀_rN_zero : ε₀ k G ∘ₗ t.rN f a 0 = f ∘ₗ lofN k G a := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G a x)) (t.εM_lf f hinv)
  simp only [LinearMap.comp_apply] at h
  have h1 : t.lf f (lofN k G a x) = lofN k G 0 (t.rN f a 0 x) := t.lf_lof_add f a hdeg 0 x
  rw [h1, εM_lof_zero] at h
  exact h

include hdeg in
/-- The lift of a cocycle of degree `a` shifts parities by `a`. -/
theorem lf_PM (c : ZMod 2) : t.lf f * PM k G c = PM k G (c + a) * t.lf f := by
  refine stdM_ext fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, PM_lof]
  by_cases hm : m < a
  · rw [t.lf_lof_lt f a hdeg m hm x, map_zero]
    split_ifs
    · exact t.lf_lof_lt f a hdeg m hm x
    · exact map_zero _
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hm)
    rw [t.lf_lof_add f a hdeg n x, PM_lof]
    have h2 : (a : ZMod 2) + a = 0 := CharTwo.add_self_eq_zero _
    have hiff : ((a + n : ℕ) : ZMod 2) = c ↔ (n : ZMod 2) = c + a := by
      rw [Nat.cast_add]
      constructor
      · intro h
        calc (n : ZMod 2) = (a + a) + n := by rw [h2, zero_add]
          _ = a + (a + n) := add_assoc _ _ _
          _ = a + c := by rw [h]
          _ = c + a := add_comm _ _
      · intro h
        rw [h, add_comm c, ← add_assoc, h2, zero_add]
    by_cases hc : ((a + n : ℕ) : ZMod 2) = c
    · rw [if_pos hc, if_pos (hiff.mp hc), t.lf_lof_add f a hdeg n x]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), map_zero]

end Triv

end Degree

end OMA.EV

/- Yoneda classes of invariant cocycles on the standard resolution -/

namespace OMA.EV

open CategoryTheory Abelian Limits
open scoped DirectSum

universe u

noncomputable section Bridge

local instance bridgeHasExt (k' G' : Type u) [Field k'] [Group G'] : HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

variable (k G : Type u) [Field k] [Group G]

/-- The differential of the standard resolution as a morphism of representations. -/
def dRep (n : ℕ) :
    Rep.ofMulAction k G (Fin (n + 2) → G) ⟶ Rep.ofMulAction k G (Fin (n + 1) → G) :=
  Rep.ofHom ⟨dN k G n, fun g => dN_ρN n g⟩

/-- The augmentation of the standard resolution as a morphism of representations. -/
def εRep : Rep.ofMulAction k G (Fin 1 → G) ⟶ Rep.trivial k G k :=
  Rep.ofHom ⟨ε₀ k G, fun g => (ε₀_ρN g).trans rfl⟩

theorem dRep_eq (n : ℕ) : (Rep.standardComplex k G).d (n + 1) n = dRep k G n :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (Rep.standardComplex.d_eq k G n))

theorem dRep_comp (n : ℕ) : (dRep k G (n + 1) ≫ dRep k G n) = 0 := by
  have h := (Rep.standardComplex k G).d_comp_d (n + 2) (n + 1) n
  rw [dRep_eq, dRep_eq] at h
  exact h

theorem dRep_ε : (dRep k G 0 ≫ εRep k G) = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact ε₀_dN

theorem εRep_eq : Rep.standardComplex.ε k G = εRep k G := rfl

theorem π_f_zero_eq' : (Rep.standardResolution k G).π.f 0 = Rep.standardComplex.ε k G :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem π_f_zero_eq : (Rep.standardResolution k G).π.f 0 = εRep k G :=
  (π_f_zero_eq' k G).trans (εRep_eq k G)

/-- The standard resolution as an exact augmented complex. -/
def stdAug : ExactAug (Rep.{u} k G) where
  X := Rep.trivial k G k
  R n := Rep.ofMulAction k G (Fin (n + 1) → G)
  d := dRep k G
  ε := εRep k G
  d_ε := dRep_ε k G
  d_d := dRep_comp k G
  epi := (Rep.epi_iff_surjective _).2 fun r =>
    ⟨MonoidAlgebra.single (fun _ => 1) r, ε₀_single _ _⟩
  exact₀ := by
    have h := (Rep.standardResolution k G).exact₀
    have e : ShortComplex.mk ((Rep.standardResolution k G).complex.d 1 0)
        ((Rep.standardResolution k G).π.f 0)
        (Rep.standardResolution k G).complex_d_comp_π_f_zero ≅
        ShortComplex.mk (dRep k G 0) (εRep k G) (dRep_ε k G) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (dRep k G 0)).trans
          ((dRep_eq k G 0).symm.trans (Category.comp_id _).symm))
        ((Category.id_comp (εRep k G)).trans
          ((π_f_zero_eq k G).symm.trans (Category.comp_id _).symm))
    exact ShortComplex.exact_of_iso e h
  exact n := by
    have h := (Rep.standardResolution k G).exact_succ n
    have e : ShortComplex.mk ((Rep.standardResolution k G).complex.d (n + 2) (n + 1))
        ((Rep.standardResolution k G).complex.d (n + 1) n)
        ((Rep.standardResolution k G).complex.d_comp_d (n + 2) (n + 1) n) ≅
        ShortComplex.mk (dRep k G (n + 1)) (dRep k G n) (dRep_comp k G n) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp (dRep k G (n + 1))).trans
          ((dRep_eq k G (n + 1)).symm.trans (Category.comp_id _).symm))
        ((Category.id_comp (dRep k G n)).trans
          ((dRep_eq k G n).symm.trans (Category.comp_id _).symm))
    exact ShortComplex.exact_of_iso e h

/-- The syzygy tower of the standard resolution. -/
def stdTower : SyzygyTower (Rep.{u} k G) := (stdAug k G).tower

section Classes

variable {k G : Type u} [Field k] [Group G] {Γ : Type u} [Group Γ] (t : Triv Γ G)

namespace Triv

/-- The syzygy tower of the standard resolution, restricted along the homomorphism. -/
def tower : SyzygyTower (Rep.{u} k Γ) := (stdTower k G).map (Rep.resFunctor t.φ)

/-- The morphism of representations given by an equivariant linear map of simplices. -/
def hom (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n) (hA : ∀ γ, A ∘ₗ t.ρn m γ = t.ρn n γ ∘ₗ A) :
    (t.tower (k := k)).R m ⟶ (t.tower (k := k)).R n :=
  Rep.ofHom (ρ := t.ρn m) (σ := t.ρn n) ⟨A, hA⟩

/-- The morphism to the trivial representation given by an invariant functional. -/
def homk (n : ℕ) (c : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c) :
    (t.tower (k := k)).R n ⟶ Rep.trivial k Γ k :=
  Rep.ofHom (ρ := t.ρn n) (σ := Representation.trivial k Γ k) ⟨c, fun γ => (hc γ).trans rfl⟩

theorem hom_homk (m n : ℕ) (A : Nn k G m →ₗ[k] Nn k G n)
    (hA : ∀ γ, A ∘ₗ t.ρn m γ = t.ρn n γ ∘ₗ A) (c : Nn k G n →ₗ[k] k)
    (hc : ∀ γ, c ∘ₗ t.ρn n γ = c) (hcA : ∀ γ, (c ∘ₗ A) ∘ₗ t.ρn m γ = c ∘ₗ A) :
    (t.hom m n A hA ≫ t.homk n c hc) = t.homk m (c ∘ₗ A) hcA := rfl

theorem homk_congr (n : ℕ) (c c' : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c)
    (hc' : ∀ γ, c' ∘ₗ t.ρn n γ = c') (h : c = c') : t.homk n c hc = t.homk n c' hc' := by
  subst h
  rfl

theorem tower_d (n : ℕ) : (t.tower (k := k)).d n = t.hom (n + 1) n (dN k G n) (t.dN_ρn n) := by
  have h : (t.tower (k := k)).d n = (Rep.resFunctor t.φ).map ((stdTower k G).d n) :=
    SyzygyTower.map_d (stdTower k G) (Rep.resFunctor t.φ) n
  rw [h, show (stdTower k G).d n = dRep k G n from (stdAug k G).tower_d n]
  rfl

theorem tower_p_zero :
    (t.tower (k := k)).p 0 = t.homk 0 (ε₀ k G) (fun γ => ε₀_ρN (t.φ γ)) := rfl

theorem d_homk (n : ℕ) (c : Nn k G n →ₗ[k] k) (hc : ∀ γ, c ∘ₗ t.ρn n γ = c)
    (h0 : c ∘ₗ dN k G n = 0) : ((t.tower (k := k)).d n ≫ t.homk n c hc) = 0 := by
  rw [t.tower_d]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  exact h0

omit [Group G] in
theorem c_lof_dN (c : StdM k G →ₗ[k] k) (hcoc : c ∘ₗ dM k G = 0) (n : ℕ) :
    (c ∘ₗ lofN k G n) ∘ₗ dN k G n = 0 := by
  refine LinearMap.ext fun x => ?_
  have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hcoc
  simpa using h

/-- The Yoneda class in degree `n` of an invariant cocycle of the standard resolution. -/
def cls (n : ℕ) (c : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) n :=
  (t.tower (k := k)).ofCocycle n (t.homk n (c ∘ₗ lofN k G n) (t.f_lof_invariant c hinv n))
    ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c hcoc n)))

theorem cls_add (n : ℕ) (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (hinv'' : ∀ γ, (c + c') ∘ₗ t.ρm γ = c + c') (hcoc'' : (c + c') ∘ₗ dM k G = 0) :
    t.cls n (c + c') hinv'' hcoc'' = t.cls n c hinv hcoc + t.cls n c' hinv' hcoc' := by
  exact (SyzygyTower.ofCocycle_eq _ n _ _ _ _ rfl).trans
    (SyzygyTower.ofCocycle_add (t.tower (k := k)) n _ _
      ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c hcoc n)))
      ((t.tower (k := k)).i_comp_of_d_comp n _ (t.d_homk n _ _ (c_lof_dN c' hcoc' n))))

theorem cls_eq (n : ℕ) (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (h : c = c') : t.cls n c hinv hcoc = t.cls n c' hinv' hcoc' := by
  subst h
  rfl

theorem cls_zero (n : ℕ) (hinv : ∀ γ, (0 : StdM k G →ₗ[k] k) ∘ₗ t.ρm γ = 0)
    (hcoc : (0 : StdM k G →ₗ[k] k) ∘ₗ dM k G = 0) : t.cls n 0 hinv hcoc = 0 := by
  have h := t.cls_add n 0 0 hinv hcoc hinv hcoc (by rw [add_zero]; exact hinv)
    (by rw [add_zero]; exact hcoc)
  have h2 : t.cls n (0 + 0) (by rw [add_zero]; exact hinv) (by rw [add_zero]; exact hcoc) =
      t.cls n 0 hinv hcoc := t.cls_eq n _ _ _ _ _ _ (add_zero 0)
  rw [h2] at h
  exact left_eq_add.mp h

/-- Cocycles differing by the coboundary of an invariant cochain have the same class. -/
theorem cls_congr (n : ℕ) (c c' w : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (hw : ∀ γ, w ∘ₗ t.ρm γ = w) (h : c = c' + w ∘ₗ dM k G) :
    t.cls n c hinv hcoc = t.cls n c' hinv' hcoc' := by
  unfold cls
  cases n with
  | zero =>
    refine SyzygyTower.ofCocycle_eq _ 0 _ _ _ _ (t.homk_congr 0 _ _ _ _ ?_)
    refine LinearMap.ext fun x => ?_
    simp [h]
  | succ n =>
    refine SyzygyTower.ofCocycle_congr _ n _ _ _ _
      (t.homk n (w ∘ₗ lofN k G n) (t.f_lof_invariant w hw n)) ?_
    rw [t.tower_d]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun (x : Nn k G (n + 1)) => ?_))
    have hx := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) h
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hx
    rw [dM_lof_succ] at hx
    exact hx

theorem cls_unit :
    t.cls 0 (εM k G) (fun γ => εM_ρM (t.φ γ)) (stdCx k G).ε_d = Ext.mk₀ (𝟙 _) := by
  have e : t.homk 0 (εM k G ∘ₗ lofN k G 0)
      (t.f_lof_invariant (εM k G) (fun γ => εM_ρM (t.φ γ)) 0) =
      t.homk 0 (ε₀ k G) (fun γ => ε₀_ρN (t.φ γ)) :=
    t.homk_congr 0 _ _ _ _ (LinearMap.ext fun x => εM_lof_zero x)
  exact (SyzygyTower.ofCocycle_eq _ 0 _ _ _ ((t.tower (k := k)).w 0)
    (e.trans t.tower_p_zero.symm)).trans (SyzygyTower.ofCocycle_p_zero (t.tower (k := k)))

/-- Every class is represented by an invariant cocycle concentrated in its degree. -/
theorem cls_surjective (hproj : ∀ n, Projective ((t.tower (k := k)).R n)) (n : ℕ)
    (x : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) n) :
    ∃ (c : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0),
      (∀ m, m ≠ n → c ∘ₗ lofN k G m = 0) ∧ t.cls n c hinv hcoc = x := by
  obtain ⟨f, hf, rfl⟩ := (t.tower (k := k)).ofCocycle_surjective hproj n x
  let fl : Nn k G n →ₗ[k] k := f.hom.toLinearMap
  let c : StdM k G →ₗ[k] k := fl ∘ₗ compN k G n
  have hself : c ∘ₗ lofN k G n = fl := by
    refine LinearMap.ext fun y => ?_
    simp only [c, LinearMap.comp_apply]
    rw [compN_lof_self]
  have hne : ∀ m, m ≠ n → c ∘ₗ lofN k G m = 0 := by
    intro m hm
    refine LinearMap.ext fun y => ?_
    simp only [c, LinearMap.comp_apply, LinearMap.zero_apply]
    rw [compN_lof_ne n m hm, map_zero]
  have hfl : ∀ γ, fl ∘ₗ t.ρn n γ = fl := fun γ => f.hom.isIntertwining' γ
  have hd : fl ∘ₗ dN k G n = 0 := by
    have h1 : ((t.tower (k := k)).d n ≫ f) = 0 := by
      rw [SyzygyTower.d, Category.assoc, hf, comp_zero]
    rw [t.tower_d] at h1
    exact congrArg (fun F => (Rep.Hom.hom F).toLinearMap) h1
  have hinv : ∀ γ, c ∘ₗ t.ρm γ = c := by
    intro γ
    refine stdM_ext fun m => ?_
    rw [LinearMap.comp_assoc, ← t.lof_ρn, ← LinearMap.comp_assoc]
    by_cases hm : m = n
    · subst hm
      rw [hself, hfl]
    · rw [hne m hm, LinearMap.zero_comp]
  have hcoc : c ∘ₗ dM k G = 0 := by
    refine stdM_ext fun m => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases m with
    | zero => simp
    | succ m =>
      rw [dM_lof_succ]
      by_cases hm : m = n
      · subst hm
        have h1 := congrArg (fun F : Nn k G m →ₗ[k] k => F (dN k G m y)) hself
        have h2 := congrArg (fun F : Nn k G (m + 1) →ₗ[k] k => F y) hd
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
        rw [h1, h2]
      · exact congrArg (fun F : Nn k G m →ₗ[k] k => F (dN k G m y)) (hne m hm)
  refine ⟨c, hinv, hcoc, hne, ?_⟩
  unfold cls
  refine SyzygyTower.ofCocycle_eq _ n _ _ _ _ ?_
  exact Rep.hom_ext (Representation.IntertwiningMap.ext hself)

/-- The Yoneda product of the class of a homogeneous cocycle with another class is computed by
the chain endomorphism lifting the cocycle. -/
theorem cls_comp (a b n : ℕ) (h : a + b = n) (c c' : StdM k G →ₗ[k] k)
    (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c')
    (hcoc' : c' ∘ₗ dM k G = 0) (hdeg : ∀ m, m ≠ a → c ∘ₗ lofN k G m = 0)
    (hinv'' : ∀ γ, (c' ∘ₗ t.lf c) ∘ₗ t.ρm γ = c' ∘ₗ t.lf c)
    (hcoc'' : (c' ∘ₗ t.lf c) ∘ₗ dM k G = 0) :
    (t.cls a c hinv hcoc).comp (t.cls b c' hinv' hcoc') h =
      t.cls n (c' ∘ₗ t.lf c) hinv'' hcoc'' := by
  subst h
  let r : ∀ m, (t.tower (k := k)).R (a + m) ⟶ (t.tower (k := k)).R m := fun m =>
    t.hom (a + m) m (t.rN c a m) (t.rN_equivariant c a m)
  have hr : ∀ m, ((t.tower (k := k)).d (a + m) ≫ r m) = (r (m + 1) ≫ (t.tower (k := k)).d m) := by
    intro m
    rw [t.tower_d, t.tower_d]
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (t.rN_chain c hinv hcoc a hdeg m).symm)
  have e0 : (r 0 ≫ (t.tower (k := k)).p 0) =
      t.homk a (c ∘ₗ lofN k G a) (t.f_lof_invariant c hinv a) := by
    rw [t.tower_p_zero]
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (t.ε₀_rN_zero c hinv a hdeg))
  have eb : (r b ≫ t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) =
      t.homk (a + b) ((c' ∘ₗ t.lf c) ∘ₗ lofN k G (a + b))
        (t.f_lof_invariant _ hinv'' (a + b)) := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    change c' (lofN k G b (t.rN c a b x)) = c' (t.lf c (lofN k G (a + b) x))
    rw [t.lf_lof_add c a hdeg b x]
  have h₁ : ((t.tower (k := k)).i a ≫ r 0 ≫ (t.tower (k := k)).p 0) = 0 := by
    rw [e0]
    exact (t.tower (k := k)).i_comp_of_d_comp a _ (t.d_homk a _ _ (c_lof_dN c hcoc a))
  have h₂ : ((t.tower (k := k)).i (a + b) ≫ r b ≫
      t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) = 0 := by
    rw [eb]
    exact (t.tower (k := k)).i_comp_of_d_comp (a + b) _
      (t.d_homk (a + b) _ _ (c_lof_dN _ hcoc'' (a + b)))
  have key := (t.tower (k := k)).ofCocycle_comp a b r hr
    (t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b))
    ((t.tower (k := k)).i_comp_of_d_comp b _ (t.d_homk b _ _ (c_lof_dN c' hcoc' b))) h₁ h₂
  have e1 : t.cls a c hinv hcoc =
      (t.tower (k := k)).ofCocycle a (r 0 ≫ (t.tower (k := k)).p 0) h₁ :=
    SyzygyTower.ofCocycle_eq _ a _ _ _ _ e0.symm
  have e2 : t.cls (a + b) (c' ∘ₗ t.lf c) hinv'' hcoc'' =
      (t.tower (k := k)).ofCocycle (a + b)
        (r b ≫ t.homk b (c' ∘ₗ lofN k G b) (t.f_lof_invariant c' hinv' b)) h₂ :=
    SyzygyTower.ofCocycle_eq _ (a + b) _ _ _ _ eb.symm
  rw [e1, e2]
  exact key

end Triv

/-- Restriction of the class of a cocycle to a subgroup is the class of the same cocycle. -/
theorem res_cls (H : Subgroup G) (n : ℕ) (c : StdM k G →ₗ[k] k)
    (hinv : ∀ g, c ∘ₗ (Triv.self G).ρm g = c) (hcoc : c ∘ₗ dM k G = 0) :
    ((Triv.self G).cls n c hinv hcoc).mapExactFunctor (Rep.resFunctor H.subtype) =
      (Triv.ofSubgroup H).cls n c (fun h => hinv (h : G)) hcoc :=
  SyzygyTower.map_ofCocycle _ (Rep.resFunctor H.subtype) n _ _

theorem projective_tower_self (n : ℕ) :
    Projective (((Triv.self G).tower (k := k)).R n) :=
  inferInstanceAs (Projective (Rep.diagonal k G (n + 1)))

theorem projective_tower_subgroup (H : Subgroup G) (n : ℕ) :
    Projective (((Triv.ofSubgroup H).tower (k := k)).R n) :=
  Functor.PreservesProjectiveObjects.projective_obj (F := Rep.resFunctor H.subtype)
    (inferInstanceAs (Projective (Rep.diagonal k G (n + 1))))

end Classes

end Bridge

end OMA.EV

/- Slot operators on tensor powers of the standard resolution -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Slot

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (π : Γ →* Equiv.Perm ι)

namespace Triv

/-- The signed tensor power of the standard resolution as a contractible target. -/
def tgt : CTarget k Γ (TP k ι (StdM k G)) :=
  (stdCx k G).tensorTarget π t.ρm (fun γ a => ρM_PM (t.φ γ) a) (fun γ => ρM_dM (t.φ γ))
    (fun γ => εM_ρM (t.φ γ))

/-- The comparison map from the standard resolution to its tensor power. -/
def Δ : StdM k G →ₗ[k] TP k ι (StdM k G) := t.lift (k := k) (t.tgt (k := k) π) (εM k G)

theorem Δ_equivariant (γ : Γ) :
    t.Δ (k := k) π ∘ₗ t.ρm γ = (t.tgt π).ρ γ ∘ₗ t.Δ π :=
  t.lift_equivariant (t.tgt π) (εM k G) γ

theorem D_Δ : (stdCx k G).D ∘ₗ t.Δ π = t.Δ π ∘ₗ dM k G :=
  t.D_lift (t.tgt π) (εM k G) (fun γ => εM_ρM (t.φ γ)) (stdCx k G).ε_d

theorem ε_Δ : (stdCx k G).εT ∘ₗ t.Δ π = εM k G :=
  t.ε_lift (t.tgt π) (εM k G) (fun γ => εM_ρM (t.φ γ))

/-- A cocycle of the tensor power pulls back to an invariant cocycle. -/
theorem cocycle_Δ (Ψ : TP k ι (StdM k G) →ₗ[k] k) (hΨD : Ψ ∘ₗ (stdCx k G).D = 0)
    (hΨ : ∀ γ, Ψ ∘ₗ (t.tgt π).ρ γ = Ψ) :
    (∀ γ, (Ψ ∘ₗ t.Δ π) ∘ₗ t.ρm γ = Ψ ∘ₗ t.Δ π) ∧ (Ψ ∘ₗ t.Δ π) ∘ₗ dM k G = 0 := by
  constructor
  · intro γ
    rw [LinearMap.comp_assoc, t.Δ_equivariant, ← LinearMap.comp_assoc, hΨ]
  · rw [LinearMap.comp_assoc, ← t.D_Δ, ← LinearMap.comp_assoc, hΨD, LinearMap.zero_comp]

/-- Applying the chain endomorphism lifting a cocycle to one fixed slot of the comparison map
agrees, on cocycles and up to coboundaries, with applying it before the comparison map. -/
theorem slot_cobound (Δ' : StdM k G →ₗ[k] TP k ι (StdM k G))
    (hΔ'eq : ∀ γ, Δ' ∘ₗ t.ρm γ = (t.tgt π).ρ γ ∘ₗ Δ')
    (hΔ'D : (stdCx k G).D ∘ₗ Δ' = Δ' ∘ₗ dM k G) (hΔ'ε : (stdCx k G).εT ∘ₗ Δ' = εM k G)
    (j : ι) (hj : ∀ γ, π γ j = j) (c : StdM k G →ₗ[k] k)
    (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0)
    (hD : ParCx.slot j (t.lf c) * (stdCx k G).D = (stdCx k G).D * ParCx.slot j (t.lf c))
    (heq : ∀ γ, (t.tgt π).ρ γ * ParCx.slot j (t.lf c) = ParCx.slot j (t.lf c) * (t.tgt π).ρ γ)
    (Ψ : TP k ι (StdM k G) →ₗ[k] k) (hΨD : Ψ ∘ₗ (stdCx k G).D = 0)
    (hΨ : ∀ γ, Ψ ∘ₗ (t.tgt π).ρ γ = Ψ) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧
      Ψ ∘ₗ ParCx.slot j (t.lf c) ∘ₗ Δ' = Ψ ∘ₗ Δ' ∘ₗ t.lf c + w ∘ₗ dM k G := by
  have hΔeq : ∀ γ x, Δ' (t.ρm γ x) = (t.tgt π).ρ γ (Δ' x) := fun γ x =>
    congrArg (fun F : StdM k G →ₗ[k] TP k ι (StdM k G) => F x) (hΔ'eq γ)
  have hΔD : ∀ x, (stdCx k G).D (Δ' x) = Δ' (dM k G x) := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] TP k ι (StdM k G) => F x) hΔ'D
  have hΔε : ∀ x, (stdCx k G).εT (Δ' x) = εM k G x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) hΔ'ε
  have hLeq : ∀ γ x, t.lf c (t.ρm γ x) = t.ρm γ (t.lf c x) := fun γ x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.lf_equivariant c γ)
  have hLd : ∀ x, dM k G (t.lf c x) = t.lf c (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c hinv hcoc)
  have hLε : ∀ x, εM k G (t.lf c x) = c x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c hinv)
  have hD' : ∀ v, ParCx.slot j (t.lf c) ((stdCx k G).D v) =
      (stdCx k G).D (ParCx.slot j (t.lf c) v) := fun v =>
    congrArg (fun F : Module.End k (TP k ι (StdM k G)) => F v) hD
  have heq' : ∀ γ v, (t.tgt π).ρ γ (ParCx.slot j (t.lf c) v) =
      ParCx.slot j (t.lf c) ((t.tgt π).ρ γ v) := fun γ v =>
    congrArg (fun F : Module.End k (TP k ι (StdM k G)) => F v) (heq γ)
  have hpract : ∀ γ v, (stdCx k G).pr j ((t.tgt π).ρ γ v) = t.ρm γ ((stdCx k G).pr j v) :=
    fun γ v => congrArg (fun F : TP k ι (StdM k G) →ₗ[k] StdM k G => F v)
      ((stdCx k G).pr_act π t.ρm (fun γ a => ρM_PM (t.φ γ) a) (fun γ => εM_ρM (t.φ γ)) γ j
        (hj γ))
  have hprD : ∀ v, dM k G ((stdCx k G).pr j v) = (stdCx k G).pr j ((stdCx k G).D v) := fun v =>
    congrArg (fun F : TP k ι (StdM k G) →ₗ[k] StdM k G => F v) ((stdCx k G).pr_D j)
  have hεpr : ∀ v, εM k G ((stdCx k G).pr j v) = (stdCx k G).εT v := fun v =>
    congrArg (fun F : TP k ι (StdM k G) →ₗ[k] k => F v) ((stdCx k G).ε_pr j)
  have hεS : ∀ v, (stdCx k G).εT (ParCx.slot j (t.lf c) v) = c ((stdCx k G).pr j v) := by
    have h : (stdCx k G).εT ∘ₗ ParCx.slot j (t.lf c) = c ∘ₗ (stdCx k G).pr j := by
      rw [(stdCx k G).cochain_pr j c, ParCx.εT, ParCx.slot, ParCx.Phi_slot]
      congr 2
      exact t.εM_lf c hinv
    exact fun v => congrArg (fun F : TP k ι (StdM k G) →ₗ[k] k => F v) h
  -- the projection onto the slot composed with the comparison map is homotopic to the identity
  obtain ⟨u, hu, hcu⟩ := t.exists_cobound t.base ((stdCx k G).pr j ∘ₗ Δ' - LinearMap.id) 0
    (fun γ => LinearMap.ext fun x => by
      change (stdCx k G).pr j (Δ' (t.ρm γ x)) - t.ρm γ x =
        t.ρm γ ((stdCx k G).pr j (Δ' x) - x)
      rw [hΔeq, hpract, map_sub])
    (LinearMap.ext fun x => by
      change dM k G ((stdCx k G).pr j (Δ' x) - x) =
        (stdCx k G).pr j (Δ' (dM k G x)) - dM k G x
      rw [map_sub, hprD, hΔD])
    (fun γ => LinearMap.zero_comp _)
    (LinearMap.ext fun x => by
      change εM k G ((stdCx k G).pr j (Δ' x) - x) = 0
      rw [map_sub, hεpr, hΔε, sub_self])
    c hcoc hinv
  have hcu' : ∀ x, c ((stdCx k G).pr j (Δ' x)) - c x = u (dM k G x) := fun x => by
    have h := congrArg (fun F : StdM k G →ₗ[k] k => F x) hcu
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at h
    exact h
  obtain ⟨w, hw, hcw⟩ := t.exists_cobound (t.tgt π)
    (ParCx.slot j (t.lf c) ∘ₗ Δ' - Δ' ∘ₗ t.lf c) u
    (fun γ => LinearMap.ext fun x => by
      change ParCx.slot j (t.lf c) (Δ' (t.ρm γ x)) - Δ' (t.lf c (t.ρm γ x)) =
        (t.tgt π).ρ γ (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x))
      rw [hΔeq, ← heq', hLeq, hΔeq, map_sub])
    (LinearMap.ext fun x => by
      change (stdCx k G).D (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x)) =
        ParCx.slot j (t.lf c) (Δ' (dM k G x)) - Δ' (t.lf c (dM k G x))
      rw [map_sub, ← hD', hΔD, hΔD, hLd])
    hu
    (LinearMap.ext fun x => by
      change (stdCx k G).εT (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x)) =
        u (dM k G x)
      rw [map_sub, hεS, hΔε, hLε, hcu'])
    Ψ hΨD hΨ
  refine ⟨w, hw, ?_⟩
  rw [← hcw, LinearMap.comp_sub, add_sub_cancel]

end Triv

end Slot

end OMA.EV

/- Even classes are central: the Eckmann–Hilton argument on the square of the resolution -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u

noncomputable section Central

local instance centralHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

namespace Triv

section Chain

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

theorem lf_comp_inv (c c' : StdM k G →ₗ[k] k) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (γ : Γ) :
    (c' ∘ₗ t.lf c) ∘ₗ t.ρm γ = c' ∘ₗ t.lf c := by
  have h : t.lf c ∘ₗ t.ρm γ = t.ρm γ ∘ₗ t.lf c := t.lf_equivariant c γ
  rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hinv']

theorem lf_comp_coc (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hcoc' : c' ∘ₗ dM k G = 0) :
    (c' ∘ₗ t.lf c) ∘ₗ dM k G = 0 := by
  have h : dM k G ∘ₗ t.lf c = t.lf c ∘ₗ dM k G := t.dM_lf c hinv hcoc
  rw [LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc, hcoc', LinearMap.zero_comp]

/-- The chain level form of the centrality of even classes. -/
theorem chain_comm (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (a : ℕ) (ha : Even a) (hdeg : ∀ m, m ≠ a → c ∘ₗ lofN k G m = 0) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧
      c' ∘ₗ t.lf c = c ∘ₗ t.lf c' + w ∘ₗ dM k G := by
  let π : Γ →* Equiv.Perm (Fin 2) := 1
  have ha0 : ((a : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr ha
  have hLP : ∀ a', t.lf c * (stdCx k G).P a' = (stdCx k G).P a' * t.lf c := fun a' => by
    have h := t.lf_PM c a hdeg a'
    rw [ha0, add_zero] at h
    exact h
  have hLd : t.lf c * (stdCx k G).d = (stdCx k G).d * t.lf c := (t.dM_lf c hinv hcoc).symm
  have hLd' : t.lf c' * (stdCx k G).d = (stdCx k G).d * t.lf c' :=
    (t.dM_lf c' hinv' hcoc').symm
  have hD0 : ParCx.slot (0 : Fin 2) (t.lf c) * (stdCx k G).D =
      (stdCx k G).D * ParCx.slot (0 : Fin 2) (t.lf c) :=
    (stdCx k G).slot_D 0 (t.lf c) hLd (fun _ => (stdCx k G).κ_comm (t.lf c) hLP)
  have hD1 : ParCx.slot (1 : Fin 2) (t.lf c') * (stdCx k G).D =
      (stdCx k G).D * ParCx.slot (1 : Fin 2) (t.lf c') :=
    (stdCx k G).slot_D 1 (t.lf c') hLd' (fun ⟨l, hl⟩ => by
      exfalso
      have h1 := l.isLt
      have h2 : (1 : ℕ) < l.val := hl
      omega)
  have hact : ∀ γ, (t.tgt π).ρ γ = ParCx.dg (t.ρm γ) := fun γ => by
    change (stdCx k G).perm (π γ) * ParCx.dg (t.ρm γ) = _
    rw [show π γ = 1 from rfl, (stdCx k G).perm_one, one_mul]
  have heq0 : ∀ γ, (t.tgt π).ρ γ * ParCx.slot (0 : Fin 2) (t.lf c) =
      ParCx.slot (0 : Fin 2) (t.lf c) * (t.tgt π).ρ γ := fun γ => by
    rw [hact]
    exact ParCx.dg_slot 0 (t.lf c) (t.ρm γ) (t.lf_equivariant c γ).symm
  have heq1 : ∀ γ, (t.tgt π).ρ γ * ParCx.slot (1 : Fin 2) (t.lf c') =
      ParCx.slot (1 : Fin 2) (t.lf c') * (t.tgt π).ρ γ := fun γ => by
    rw [hact]
    exact ParCx.dg_slot 1 (t.lf c') (t.ρm γ) (t.lf_equivariant c' γ).symm
  have hεD : (stdCx k G).εT ∘ₗ (stdCx k G).D (ι := Fin 2) = 0 := (stdCx k G).εT_D
  have hερ : ∀ γ, (stdCx k G).εT ∘ₗ (t.tgt π).ρ γ = (stdCx k G).εT := (t.tgt π).ε_ρ
  have hcoc1 : ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) ∘ₗ (stdCx k G).D = 0 := by
    have h : ParCx.slot (1 : Fin 2) (t.lf c') ∘ₗ (stdCx k G).D =
        (stdCx k G).D ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := hD1
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hεD, LinearMap.zero_comp]
  have hinv1 : ∀ γ, ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) ∘ₗ (t.tgt π).ρ γ =
      (stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := fun γ => by
    have h : ParCx.slot (1 : Fin 2) (t.lf c') ∘ₗ (t.tgt π).ρ γ =
        (t.tgt π).ρ γ ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := (heq1 γ).symm
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hερ]
  have hcoc0 : ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) ∘ₗ (stdCx k G).D = 0 := by
    have h : ParCx.slot (0 : Fin 2) (t.lf c) ∘ₗ (stdCx k G).D =
        (stdCx k G).D ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := hD0
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hεD, LinearMap.zero_comp]
  have hinv0 : ∀ γ, ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) ∘ₗ (t.tgt π).ρ γ =
      (stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := fun γ => by
    have h : ParCx.slot (0 : Fin 2) (t.lf c) ∘ₗ (t.tgt π).ρ γ =
        (t.tgt π).ρ γ ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := (heq0 γ).symm
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hερ]
  obtain ⟨w₁, hw₁, e₁⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 0 (fun _ => rfl) c hinv hcoc hD0 heq0
    ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) hcoc1 hinv1
  obtain ⟨w₂, hw₂, e₂⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 1 (fun _ => rfl) c' hinv' hcoc' hD1 heq1
    (stdCx k G).εT hεD hερ
  obtain ⟨w₃, hw₃, e₃⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 1 (fun _ => rfl) c' hinv' hcoc' hD1 heq1
    ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) hcoc0 hinv0
  obtain ⟨w₄, hw₄, e₄⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 0 (fun _ => rfl) c hinv hcoc hD0 heq0
    (stdCx k G).εT hεD hερ
  have hΔε : ∀ x, (stdCx k G).εT (t.Δ π x) = εM k G x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.ε_Δ π)
  have hLε : ∀ x, εM k G (t.lf c x) = c x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c hinv)
  have hLε' : ∀ x, εM k G (t.lf c' x) = c' x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c' hinv')
  have hdL : ∀ x, dM k G (t.lf c x) = t.lf c (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c hinv hcoc)
  have hdL' : ∀ x, dM k G (t.lf c' x) = t.lf c' (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c' hinv' hcoc')
  have hcomm : ∀ v : TP k (Fin 2) (StdM k G),
      ParCx.slot (1 : Fin 2) (t.lf c') (ParCx.slot (0 : Fin 2) (t.lf c) v) =
        ParCx.slot (0 : Fin 2) (t.lf c) (ParCx.slot (1 : Fin 2) (t.lf c') v) := fun v =>
    congrArg (fun F : Module.End k (TP k (Fin 2) (StdM k G)) => F v)
      (ParCx.slot_comm (1 : Fin 2) 0 (by decide) (t.lf c') (t.lf c))
  refine ⟨w₄ ∘ₗ t.lf c' + w₃ - w₂ ∘ₗ t.lf c - w₁, fun γ => ?_, LinearMap.ext fun x => ?_⟩
  · rw [LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.add_comp, t.lf_comp_inv c' w₄ hw₄,
      t.lf_comp_inv c w₂ hw₂, hw₃, hw₁]
  · have p₁ := congrArg (fun F : StdM k G →ₗ[k] k => F x) e₁
    have p₂ := congrArg (fun F : StdM k G →ₗ[k] k => F (t.lf c x)) e₂
    have p₃ := congrArg (fun F : StdM k G →ₗ[k] k => F x) e₃
    have p₄ := congrArg (fun F : StdM k G →ₗ[k] k => F (t.lf c' x)) e₄
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at p₁ p₂ p₃ p₄
    rw [hΔε, hLε', hdL] at p₂
    rw [hΔε, hLε, hdL'] at p₄
    rw [hcomm, p₃, p₄, p₂] at p₁
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
    linear_combination -p₁

end Chain

section Classes

variable {k G : Type u} [Field k] [Group G] {Γ : Type u} [Group Γ] (t : Triv Γ G)

/-- Classes of even degree commute with all classes. -/
theorem even_comm (hproj : ∀ n, Projective ((t.tower (k := k)).R n)) (a b : ℕ) (ha : Even a)
    (x : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) a)
    (y : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) b) :
    x.comp y rfl = y.comp x (Nat.add_comm b a) := by
  obtain ⟨c, hinv, hcoc, hdeg, rfl⟩ := t.cls_surjective hproj a x
  obtain ⟨c', hinv', hcoc', hdeg', rfl⟩ := t.cls_surjective hproj b y
  obtain ⟨w, hw, hcw⟩ := t.chain_comm c c' hinv hcoc hinv' hcoc' a ha hdeg
  rw [t.cls_comp a b (a + b) rfl c c' hinv hcoc hinv' hcoc' hdeg (t.lf_comp_inv c c' hinv')
      (t.lf_comp_coc c c' hinv hcoc hcoc'),
    t.cls_comp b a (a + b) (Nat.add_comm b a) c' c hinv' hcoc' hinv hcoc hdeg'
      (t.lf_comp_inv c' c hinv) (t.lf_comp_coc c' c hinv' hcoc' hcoc)]
  exact t.cls_congr (a + b) _ _ w _ _ _ _ hw hcw

end Classes

end Triv

end Central

end OMA.EV

/- The norm cocycles on the tensor power indexed by the cosets of a subgroup -/

namespace OMA.EV

open Function Finset

universe u

noncomputable section NormA

theorem lsum_comp {k : Type*} [CommRing k] {M N P : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] {ι' : Type*} (s : Finset ι')
    (F : ι' → N →ₗ[k] P) (A : M →ₗ[k] N) : (∑ i ∈ s, F i) ∘ₗ A = ∑ i ∈ s, F i ∘ₗ A := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

namespace ParCx

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (C : ParCx k M)
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- A product of cocycles is a cocycle of the tensor power. -/
theorem Phi_D (F : ι → M →ₗ[k] k) (hF : ∀ i, F i ∘ₗ C.d = 0) : Phi F ∘ₗ C.D = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply, D, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun l _ => ?_
  change (Phi F ∘ₗ PiTensorProduct.map (C.famD l)) v = 0
  rw [Phi_tmap, Phi_zero _ l]
  · rfl
  · simp only [famD, update_self]
    exact hF l

end ParCx

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)

/-- The conjugates of an invariant cochain of the subgroup, indexed by the cosets. -/
def conjF : G ⧸ H → (StdM k G →ₗ[k] k) :=
  Quotient.lift (fun t : G => f ∘ₗ ρM k G t⁻¹) (by
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h1 := hf ⟨(a⁻¹ * b)⁻¹, H.inv_mem hmem⟩
    have h2 : (b⁻¹ : G) = (a⁻¹ * b)⁻¹ * a⁻¹ := by group
    change f ∘ₗ ρM k G a⁻¹ = f ∘ₗ ρM k G b⁻¹
    rw [h2, map_mul]
    change _ = (f ∘ₗ ρM k G ((a⁻¹ * b)⁻¹)) ∘ₗ ρM k G a⁻¹
    rw [h1])

theorem conjF_mk (t : G) : conjF H f hf (t : G ⧸ H) = f ∘ₗ ρM k G t⁻¹ := rfl

theorem conjF_smul (g : G) (q : G ⧸ H) :
    conjF H f hf (g • q) ∘ₗ ρM k G g = conjF H f hf q := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G (g * t)⁻¹) ∘ₗ ρM k G g = f ∘ₗ ρM k G t⁻¹
    rw [LinearMap.comp_assoc]
    congr 1
    change ρM k G (g * t)⁻¹ * ρM k G g = _
    rw [← map_mul]
    congr 1
    group

theorem conjF_one : conjF H f hf ((1 : G) : G ⧸ H) = f := by
  change f ∘ₗ ρM k G (1 : G)⁻¹ = f
  rw [_root_.inv_one, map_one]
  rfl

theorem conjF_d (hcoc : f ∘ₗ dM k G = 0) (q : G ⧸ H) : conjF H f hf q ∘ₗ dM k G = 0 := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G t⁻¹) ∘ₗ dM k G = 0
    have h : ρM k G t⁻¹ ∘ₗ dM k G = dM k G ∘ₗ ρM k G t⁻¹ := ρM_dM t⁻¹
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hcoc, LinearMap.zero_comp]

theorem conjF_P (hodd : f ∘ₗ PM k G 1 = 0) (q : G ⧸ H) : conjF H f hf q ∘ₗ PM k G 1 = 0 := by
  induction q using QuotientGroup.induction_on with
  | H t =>
    change (f ∘ₗ ρM k G t⁻¹) ∘ₗ PM k G 1 = 0
    have h : ρM k G t⁻¹ ∘ₗ PM k G 1 = PM k G 1 ∘ₗ ρM k G t⁻¹ := ρM_PM t⁻¹ 1
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hodd, LinearMap.zero_comp]

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]

/-- The conjugate cocycle on the slots in `S` and the augmentation on the other slots. -/
def famN (S : Finset (G ⧸ H)) : G ⧸ H → (StdM k G →ₗ[k] k) :=
  fun q => if q ∈ S then conjF H f hf q else εM k G

/-- The product cocycle attached to a set of cosets. -/
def PhiS (S : Finset (G ⧸ H)) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k := Phi (famN H f hf S)

/-- The `r`-th norm cocycle: the sum over all sets of `r` cosets. -/
def Phir (r : ℕ) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k :=
  ∑ S : Finset (G ⧸ H), if S.card = r then PhiS H f hf S else 0

/-- The part of the norm cocycle avoiding the coset of the subgroup itself. -/
def Psir (r : ℕ) : TP k (G ⧸ H) (StdM k G) →ₗ[k] k :=
  ∑ S : Finset (G ⧸ H), if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then PhiS H f hf S else 0

omit [Fintype (G ⧸ H)] in
theorem famN_d (hcoc : f ∘ₗ dM k G = 0) (S : Finset (G ⧸ H)) (q : G ⧸ H) :
    famN H f hf S q ∘ₗ (stdCx k G).d = 0 := by
  unfold famN
  split_ifs
  · exact conjF_d H f hf hcoc q
  · exact (stdCx k G).ε_d

omit [Fintype (G ⧸ H)] in
theorem famN_P (hodd : f ∘ₗ PM k G 1 = 0) (S : Finset (G ⧸ H)) (q : G ⧸ H) :
    famN H f hf S q ∘ₗ (stdCx k G).P 1 = 0 := by
  unfold famN
  split_ifs
  · exact conjF_P H f hf hodd q
  · exact (stdCx k G).ε_P

theorem PhiS_D (hcoc : f ∘ₗ dM k G = 0) (S : Finset (G ⧸ H)) :
    PhiS H f hf S ∘ₗ (stdCx k G).D = 0 :=
  (stdCx k G).Phi_D _ (famN_d H f hf hcoc S)

theorem Phir_D (hcoc : f ∘ₗ dM k G = 0) (r : ℕ) : Phir H f hf r ∘ₗ (stdCx k G).D = 0 := by
  rw [Phir, lsum_comp]
  refine sum_eq_zero fun S _ => ?_
  split_ifs
  · exact PhiS_D H f hf hcoc S
  · exact LinearMap.zero_comp _

theorem Psir_D (hcoc : f ∘ₗ dM k G = 0) (r : ℕ) : Psir H f hf r ∘ₗ (stdCx k G).D = 0 := by
  rw [Psir, lsum_comp]
  refine sum_eq_zero fun S _ => ?_
  split_ifs
  · exact PhiS_D H f hf hcoc S
  · exact LinearMap.zero_comp _

section Action

variable {Γ : Type*} [Group Γ] (t : Triv Γ G)

/-- The permutation action on the cosets of a group mapping to `G`. -/
def cosetPerm : Γ →* Equiv.Perm (G ⧸ H) := (MulAction.toPermHom G (G ⧸ H)).comp t.φ

omit [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)] in
theorem cosetPerm_apply (γ : Γ) (q : G ⧸ H) : cosetPerm H t γ q = t.φ γ • q := rfl

theorem PhiS_act (hodd : f ∘ₗ PM k G 1 = 0) (γ : Γ) (S : Finset (G ⧸ H)) :
    PhiS H f hf S ∘ₗ (t.tgt (cosetPerm H t)).ρ γ =
      PhiS H f hf (S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding) := by
  have h := (stdCx k G).Phi_act (cosetPerm H t) t.ρm (fun γ a => ρM_PM (t.φ γ) a)
    (famN H f hf S) (famN_P H f hf hodd S) γ
  refine h.trans ?_
  unfold PhiS
  congr 1
  funext q
  have hmem : q ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding ↔ t.φ γ • q ∈ S := by
    rw [mem_map_equiv, MulAction.toPerm_symm_apply, inv_inv]
  by_cases hq : t.φ γ • q ∈ S
  · have hq' : q ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding := hmem.mpr hq
    simp only [famN, cosetPerm_apply, hq, hq', ↓reduceIte]
    exact conjF_smul H f hf (t.φ γ) q
  · have hq' : q ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding := fun h => hq (hmem.mp h)
    simp only [famN, cosetPerm_apply, hq, hq', ↓reduceIte]
    exact εM_ρM (t.φ γ)

theorem Phir_act (hodd : f ∘ₗ PM k G 1 = 0) (r : ℕ) (γ : Γ) :
    Phir H f hf r ∘ₗ (t.tgt (cosetPerm H t)).ρ γ = Phir H f hf r := by
  rw [Phir, lsum_comp]
  rw [← Equiv.sum_comp (Equiv.finsetCongr (MulAction.toPerm (t.φ γ)⁻¹))
    (fun S => if S.card = r then PhiS H f hf S else 0)]
  refine sum_congr rfl fun S _ => ?_
  rw [Equiv.finsetCongr_apply, card_map]
  split_ifs
  · exact PhiS_act H f hf t hodd γ S
  · exact LinearMap.zero_comp _

theorem Psir_act (hodd : f ∘ₗ PM k G 1 = 0)
    (hfix : ∀ γ, t.φ γ • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)) (r : ℕ) (γ : Γ) :
    Psir H f hf r ∘ₗ (t.tgt (cosetPerm H t)).ρ γ = Psir H f hf r := by
  rw [Psir, lsum_comp]
  rw [← Equiv.sum_comp (Equiv.finsetCongr (MulAction.toPerm (t.φ γ)⁻¹))
    (fun S => if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then PhiS H f hf S else 0)]
  refine sum_congr rfl fun S _ => ?_
  have hmem : ((1 : G) : G ⧸ H) ∈ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding ↔
      ((1 : G) : G ⧸ H) ∈ S := by
    rw [mem_map_equiv, MulAction.toPerm_symm_apply, inv_inv, hfix γ]
  rw [Equiv.finsetCongr_apply, card_map]
  by_cases hc : S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S
  · have hc' : S.card = r ∧
        ((1 : G) : G ⧸ H) ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding :=
      ⟨hc.1, fun h => hc.2 (hmem.mp h)⟩
    rw [if_pos hc, if_pos hc']
    exact PhiS_act H f hf t hodd γ S
  · have hc' : ¬ (S.card = r ∧
        ((1 : G) : G ⧸ H) ∉ S.map (MulAction.toPerm (t.φ γ)⁻¹).toEmbedding) :=
      fun h => hc ⟨h.1, fun h' => h.2 (hmem.mpr h')⟩
    rw [if_neg hc, if_neg hc']
    exact LinearMap.zero_comp _

end Action

theorem Phir_zero : Phir H f hf 0 = (stdCx k G).εT := by
  rw [Phir, sum_eq_single ∅]
  · rw [if_pos card_empty]
    rfl
  · intro S _ hS
    rw [if_neg]
    rwa [card_eq_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem Psir_zero : Psir H f hf 0 = (stdCx k G).εT := by
  rw [Psir, sum_eq_single ∅]
  · rw [if_pos ⟨card_empty, notMem_empty _⟩]
    rfl
  · intro S _ hS
    rw [if_neg]
    rintro ⟨h0, -⟩
    exact hS (card_eq_zero.mp h0)
  · intro h
    exact absurd (mem_univ _) h

theorem Psir_card : Psir H f hf (Fintype.card (G ⧸ H)) = 0 := by
  rw [Psir]
  refine sum_eq_zero fun S _ => ?_
  rw [if_neg]
  rintro ⟨hc, hq⟩
  have hS : S = univ := (card_eq_iff_eq_univ S).mp hc
  exact hq (hS ▸ mem_univ _)

theorem PhiS_insert (L : Module.End k (StdM k G)) (hL : εM k G ∘ₗ L = f)
    (S : Finset (G ⧸ H)) (hq : ((1 : G) : G ⧸ H) ∉ S) :
    PhiS H f hf (insert ((1 : G) : G ⧸ H) S) =
      PhiS H f hf S ∘ₗ ParCx.slot ((1 : G) : G ⧸ H) L := by
  unfold PhiS
  rw [ParCx.slot, ParCx.Phi_slot]
  congr 1
  funext q
  by_cases hqq : q = ((1 : G) : G ⧸ H)
  · subst hqq
    rw [update_self]
    simp only [famN, mem_insert_self, if_true, if_neg hq]
    rw [conjF_one, hL]
  · rw [update_of_ne hqq]
    simp only [famN, mem_insert, hqq, false_or]

/-- Splitting off the slot of the subgroup itself. -/
theorem Phir_succ (L : Module.End k (StdM k G)) (hL : εM k G ∘ₗ L = f) (r : ℕ) :
    Phir H f hf (r + 1) =
      Psir H f hf (r + 1) + Psir H f hf r ∘ₗ ParCx.slot ((1 : G) : G ⧸ H) L := by
  have hsplit : Phir H f hf (r + 1) = Psir H f hf (r + 1) +
      ∑ S : Finset (G ⧸ H),
        if S.card = r + 1 ∧ ((1 : G) : G ⧸ H) ∈ S then PhiS H f hf S else 0 := by
    rw [Phir, Psir, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hc : S.card = r + 1 <;> by_cases hq : ((1 : G) : G ⧸ H) ∈ S <;> simp [hc, hq]
  have hre : (∑ S : Finset (G ⧸ H),
        if S.card = r + 1 ∧ ((1 : G) : G ⧸ H) ∈ S then PhiS H f hf S else 0) =
      ∑ S : Finset (G ⧸ H), if S.card = r ∧ ((1 : G) : G ⧸ H) ∉ S then
        PhiS H f hf (insert ((1 : G) : G ⧸ H) S) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_nbij' (fun S => S.erase ((1 : G) : G ⧸ H))
      (fun S => insert ((1 : G) : G ⧸ H) S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hc, hq⟩ := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [card_erase_of_mem hq, hc]; rfl,
        notMem_erase _ _⟩
    · intro S hS
      obtain ⟨hc, hq⟩ := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [card_insert_of_notMem hq, hc],
        mem_insert_self _ _⟩
    · intro S hS
      exact insert_erase (mem_filter.mp hS).2.2
    · intro S hS
      exact erase_insert (mem_filter.mp hS).2.2
    · intro S hS
      rw [insert_erase (mem_filter.mp hS).2.2]
  rw [hsplit, hre]
  congr 1
  rw [Psir, lsum_comp]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · exact PhiS_insert H f hf L hL S h.2
  · exact (LinearMap.zero_comp _).symm

end NormA

end OMA.EV

/- The classes of the norm cocycles and their restriction to the subgroup -/

namespace OMA.EV

open CategoryTheory Abelian Function Finset

universe u

noncomputable section NormB

local instance normHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

variable {k G : Type u} [Field k] [Group G] (H : Subgroup G)

theorem coset_one_fixed (h : H) :
    (Triv.ofSubgroup H).φ h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  change (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
  rw [QuotientGroup.eq, mul_one, mul_one]
  exact H.inv_mem h.property

omit [Group G] in
/-- A cochain concentrated in an even degree vanishes on odd simplices. -/
theorem odd_of_degree (f : StdM k G →ₗ[k] k) (a : ℕ) (ha : Even a)
    (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0) : f ∘ₗ PM k G 1 = 0 := by
  refine stdM_ext fun m => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, PM_lof]
  split_ifs with hm
  · have hne : m ≠ a := by
      rintro rfl
      rw [(ZMod.natCast_eq_zero_iff_even).mpr ha] at hm
      exact zero_ne_one hm
    exact congrArg (fun F : Nn k G m →ₗ[k] k => F x) (hdeg m hne)
  · exact map_zero _

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)
  (hcoc : f ∘ₗ dM k G = 0) (a : ℕ) (ha : Even a)
  (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

/-- The comparison map from the standard resolution of the group to the tensor power indexed by
the cosets. -/
def normΔ : StdM k G →ₗ[k] TP k (G ⧸ H) (StdM k G) :=
  (Triv.self G).Δ (cosetPerm H (Triv.self G))

theorem normΔ_H (h : H) : normΔ (k := k) H ∘ₗ (Triv.ofSubgroup H).ρm h =
    ((Triv.ofSubgroup H).tgt (cosetPerm H (Triv.ofSubgroup H))).ρ h ∘ₗ normΔ H :=
  (Triv.self G).Δ_equivariant (cosetPerm H (Triv.self G)) (h : G)

theorem normΔ_D : (stdCx k G).D ∘ₗ normΔ (k := k) H = normΔ H ∘ₗ dM k G :=
  (Triv.self G).D_Δ (cosetPerm H (Triv.self G))

theorem normΔ_ε : (stdCx k G).εT ∘ₗ normΔ (k := k) H = εM k G :=
  (Triv.self G).ε_Δ (cosetPerm H (Triv.self G))

include hcoc ha hdeg in
theorem Phir_cocycle (r : ℕ) :
    (∀ g : G, (Phir H f hf r ∘ₗ normΔ H) ∘ₗ (Triv.self G).ρm g = Phir H f hf r ∘ₗ normΔ H) ∧
      (Phir H f hf r ∘ₗ normΔ H) ∘ₗ dM k G = 0 :=
  (Triv.self G).cocycle_Δ (cosetPerm H (Triv.self G)) (Phir H f hf r) (Phir_D H f hf hcoc r)
    (Phir_act H f hf (Triv.self G) (odd_of_degree f a ha hdeg) r)

include hcoc ha hdeg in
theorem Psir_cocycle (r : ℕ) :
    (∀ h : H, (Psir H f hf r ∘ₗ normΔ H) ∘ₗ (Triv.ofSubgroup H).ρm h =
      Psir H f hf r ∘ₗ normΔ H) ∧ (Psir H f hf r ∘ₗ normΔ H) ∘ₗ dM k G = 0 := by
  constructor
  · intro h
    rw [LinearMap.comp_assoc, normΔ_H, ← LinearMap.comp_assoc,
      Psir_act H f hf (Triv.ofSubgroup H) (odd_of_degree f a ha hdeg) (coset_one_fixed H) r h]
  · rw [LinearMap.comp_assoc, ← normΔ_D, ← LinearMap.comp_assoc, Psir_D H f hf hcoc r,
      LinearMap.zero_comp]

/-- The class of the `r`-th norm cocycle in a given degree. -/
def normClass (r n : ℕ) : Ext (Rep.trivial k G k) (Rep.trivial k G k) n :=
  (Triv.self G).cls n (Phir H f hf r ∘ₗ normΔ H) (Phir_cocycle H f hf hcoc a ha hdeg r).1
    (Phir_cocycle H f hf hcoc a ha hdeg r).2

/-- The class of the part of the `r`-th norm cocycle avoiding the subgroup's own coset. -/
def quotClass (r n : ℕ) : Ext (Rep.trivial k H k) (Rep.trivial k H k) n :=
  (Triv.ofSubgroup H).cls n (Psir H f hf r ∘ₗ normΔ H) (Psir_cocycle H f hf hcoc a ha hdeg r).1
    (Psir_cocycle H f hf hcoc a ha hdeg r).2

theorem normClass_zero :
    normClass H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 (Rep.trivial k G k)) := by
  have h : Phir H f hf 0 ∘ₗ normΔ H = εM k G := by
    rw [Phir_zero, normΔ_ε]
  exact ((Triv.self G).cls_eq 0 _ _ _ _ _ _ h).trans (Triv.self G).cls_unit

theorem quotClass_zero :
    quotClass H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 (Rep.trivial k H k)) := by
  have h : Psir H f hf 0 ∘ₗ normΔ H = εM k G := by
    rw [Psir_zero, normΔ_ε]
  exact ((Triv.ofSubgroup H).cls_eq 0 _ _ _ _ _ _ h).trans (Triv.ofSubgroup H).cls_unit

theorem quotClass_card (n : ℕ) :
    quotClass H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) n = 0 := by
  have h : Psir H f hf (Fintype.card (G ⧸ H)) ∘ₗ normΔ H = 0 := by
    rw [Psir_card, LinearMap.zero_comp]
  exact ((Triv.ofSubgroup H).cls_eq n _ _ _ _ (fun γ => LinearMap.zero_comp _)
    (LinearMap.zero_comp _) h).trans ((Triv.ofSubgroup H).cls_zero n _ _)

/-- The restriction of a norm class splits off the factor contributed by the subgroup's own
coset. -/
theorem res_normClass (r n m : ℕ) (hn : a + m = n) :
    (normClass H f hf hcoc a ha hdeg (r + 1) n).mapExactFunctor (Rep.resFunctor H.subtype) =
      quotClass H f hf hcoc a ha hdeg (r + 1) n +
        ((Triv.ofSubgroup H).cls a f hf hcoc).comp (quotClass H f hf hcoc a ha hdeg r m) hn := by
  let tH := Triv.ofSubgroup H
  let πH := cosetPerm H tH
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hodd := odd_of_degree f a ha hdeg
  have ha0 : ((a : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr ha
  have hLP : ∀ a', tH.lf f * (stdCx k G).P a' = (stdCx k G).P a' * tH.lf f := fun a' => by
    have h := tH.lf_PM f a hdeg a'
    rw [ha0, add_zero] at h
    exact h
  have hLd : tH.lf f * (stdCx k G).d = (stdCx k G).d * tH.lf f := (tH.dM_lf f hf hcoc).symm
  have hLε : εM k G ∘ₗ tH.lf f = f := tH.εM_lf f hf
  have hD : ParCx.slot q₀ (tH.lf f) * (stdCx k G).D = (stdCx k G).D * ParCx.slot q₀ (tH.lf f) :=
    (stdCx k G).slot_D q₀ (tH.lf f) hLd (fun _ => (stdCx k G).κ_comm (tH.lf f) hLP)
  have heq : ∀ h, (tH.tgt πH).ρ h * ParCx.slot q₀ (tH.lf f) =
      ParCx.slot q₀ (tH.lf f) * (tH.tgt πH).ρ h := fun h =>
    (stdCx k G).act_slot πH tH.ρm (fun γ a => ρM_PM (tH.φ γ) a) h q₀ (coset_one_fixed H h)
      (tH.lf f) hLP (tH.lf_equivariant f h).symm
  obtain ⟨w, hw, hcw⟩ := tH.slot_cobound πH (normΔ H) (normΔ_H H) (normΔ_D H) (normΔ_ε H) q₀
    (coset_one_fixed H) f hf hcoc hD heq (Psir H f hf r) (Psir_D H f hf hcoc r)
    (Psir_act H f hf tH hodd (coset_one_fixed H) r)
  have hsplit : Phir H f hf (r + 1) ∘ₗ normΔ H =
      (Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) +
        w ∘ₗ dM k G := by
    rw [Phir_succ H f hf (tH.lf f) hLε r, LinearMap.add_comp, LinearMap.comp_assoc, hcw,
      LinearMap.comp_assoc, add_assoc]
  have hP := Psir_cocycle H f hf hcoc a ha hdeg
  have hinv2 : ∀ h : H, ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ tH.ρm h =
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f := tH.lf_comp_inv f _ (hP r).1
  have hcoc2 : ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ dM k G = 0 :=
    tH.lf_comp_coc f _ hf hcoc (hP r).2
  have hinv3 : ∀ h : H, (Psir H f hf (r + 1) ∘ₗ normΔ H +
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ tH.ρm h =
      Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f := fun h => by
    rw [LinearMap.add_comp, (hP (r + 1)).1 h, hinv2 h]
  have hcoc3 : (Psir H f hf (r + 1) ∘ₗ normΔ H +
      (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) ∘ₗ dM k G = 0 := by
    rw [LinearMap.add_comp, (hP (r + 1)).2, hcoc2, add_zero]
  have hG := Phir_cocycle H f hf hcoc a ha hdeg (r + 1)
  have step1 : (normClass H f hf hcoc a ha hdeg (r + 1) n).mapExactFunctor
      (Rep.resFunctor H.subtype) =
      tH.cls n (Phir H f hf (r + 1) ∘ₗ normΔ H) (fun h => hG.1 (h : G)) hG.2 :=
    res_cls H n _ hG.1 hG.2
  have step2 : tH.cls n (Phir H f hf (r + 1) ∘ₗ normΔ H) (fun h => hG.1 (h : G)) hG.2 =
      tH.cls n (Psir H f hf (r + 1) ∘ₗ normΔ H + (Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f)
        hinv3 hcoc3 :=
    tH.cls_congr n _ _ w _ _ hinv3 hcoc3 hw hsplit
  have step3 := tH.cls_add n (Psir H f hf (r + 1) ∘ₗ normΔ H)
    ((Psir H f hf r ∘ₗ normΔ H) ∘ₗ tH.lf f) (hP (r + 1)).1 (hP (r + 1)).2 hinv2 hcoc2
    hinv3 hcoc3
  have step4 := tH.cls_comp a m n hn f (Psir H f hf r ∘ₗ normΔ H) hf hcoc (hP r).1 (hP r).2
    hdeg hinv2 hcoc2
  rw [step1, step2, step3, ← step4]
  rfl

end NormB

end OMA.EV

/- Even centrality and the norm polynomial for the group algebra cohomology ring -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra Polynomial Finset
open scoped DirectSum

universe u

noncomputable section Final

local instance finalHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

/-- The product of two homogeneous elements of the cohomology ring. -/
theorem extOf_comp {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A] {i j l : ℕ}
    (x : cohomologyDegree k A i) (y : cohomologyDegree k A j) (h : i + j = l) :
    (DirectSum.of (cohomologyDegree k A) l (x.comp y h) : cohomologyRing k A) =
      DirectSum.of (cohomologyDegree k A) i x * DirectSum.of (cohomologyDegree k A) j y := by
  subst h
  exact (cohomologyRing_of_mul_of x y).symm

theorem extEquiv_comp (k G : Type u) [Field k] [Group G] {a b c : ℕ} (h : a + b = c)
    (x : cohomologyDegree k (MonoidAlgebra k G) a) (y : cohomologyDegree k (MonoidAlgebra k G) b) :
    groupAlgebraExtEquivRepExt k G c (x.comp y h) =
      (groupAlgebraExtEquivRepExt k G a x).comp (groupAlgebraExtEquivRepExt k G b y) h := by
  subst h
  exact groupAlgebraExtEquivRepExt_comp k G x y

theorem extEquiv_symm_comp (k G : Type u) [Field k] [Group G] {a b c : ℕ} (h : a + b = c)
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) a)
    (y : Ext (Rep.trivial k G k) (Rep.trivial k G k) b) :
    (groupAlgebraExtEquivRepExt k G c).symm (x.comp y h) =
      ((groupAlgebraExtEquivRepExt k G a).symm x).comp
        ((groupAlgebraExtEquivRepExt k G b).symm y) h := by
  apply (groupAlgebraExtEquivRepExt k G c).injective
  rw [LinearEquiv.apply_symm_apply, extEquiv_comp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Classes of even degree are central in the cohomology ring of a group algebra. -/
theorem groupEvenCentral (k : Type u) [Field k] (G : Type u) [Group G] :
    GroupEvenCentral k G := by
  intro m hm x n y
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) m x *
      DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) n y =
    DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) n y *
      DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) m x
  rw [← extOf_comp x y rfl, ← extOf_comp y x (Nat.add_comm n m)]
  congr 1
  apply (groupAlgebraExtEquivRepExt k G (m + n)).injective
  rw [extEquiv_comp, extEquiv_comp]
  exact (Triv.self G).even_comm projective_tower_self m n hm _ _

section Polynomials

/-- A polynomial with leading coefficient one, written with descending powers. -/
theorem monic_descending {A : Type*} [Semiring A] (m : ℕ) (c : ℕ → A) (h0 : c 0 = 1) :
    (∑ r ∈ range (m + 1), C (c r) * X ^ (m - r)).Monic := by
  rw [sum_range_succ', h0, map_one, one_mul, Nat.sub_zero, add_comm]
  apply monic_X_pow_add
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_)
  intro r hr
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  have h : m - (r + 1) < m := by
    have := mem_range.mp hr
    omega
  exact Nat.cast_lt.mpr h

/-- The telescoping factorization of the norm polynomial. -/
theorem descending_factor {B : Type*} [Semiring B] (b : B) (m : ℕ) (u q : ℕ → B)
    (hu0 : u 0 = q 0) (hu : ∀ r, r < m → u (r + 1) = q (r + 1) + b * q r) (hqm : q m = 0) :
    ∑ r ∈ range (m + 1), C (u r) * X ^ (m - r) =
      (X + C b) * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) := by
  have h1 : ∑ r ∈ range (m + 1), C (u r) * X ^ (m - r) =
      ∑ r ∈ range m, (C (q (r + 1)) * X ^ (m - 1 - r) + C b * (C (q r) * X ^ (m - 1 - r))) +
        C (q 0) * X ^ m := by
    rw [sum_range_succ', hu0, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have he : m - (r + 1) = m - 1 - r := by omega
    rw [hu r hr', he, map_add, map_mul, add_mul, mul_assoc]
  have h2 : X * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) =
      ∑ r ∈ range m, C (q (r + 1)) * X ^ (m - 1 - r) + C (q 0) * X ^ m := by
    have h3 : X * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) =
        ∑ r ∈ range m, C (q r) * X ^ (m - r) := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hr' := mem_range.mp hr
      have he : m - r = m - 1 - r + 1 := by omega
      rw [← mul_assoc, X_mul_C, mul_assoc, he, pow_succ']
    have h4 : ∑ r ∈ range m, C (q r) * X ^ (m - r) =
        ∑ r ∈ range (m + 1), C (q r) * X ^ (m - r) := by
      rw [sum_range_succ, hqm, map_zero, zero_mul, add_zero]
    rw [h3, h4, sum_range_succ', Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have he : m - (r + 1) = m - 1 - r := by omega
    rw [he]
  rw [h1, add_mul, h2, mul_sum, sum_add_distrib]
  abel

end Polynomials

section Factors

variable (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)

theorem restrictionDegree_eq (n : ℕ) (z : cohomologyDegree k (MonoidAlgebra k G) n) :
    restrictionDegree k H n z = (groupAlgebraExtEquivRepExt k H n).symm
      ((groupAlgebraExtEquivRepExt k G n z).mapExactFunctor (Rep.resFunctor H.subtype)) := rfl

/-- Restriction on the even subalgebras, typed with the instances found in this file. -/
def resEven : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G)) →ₐ[k]
    evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)) :=
  mapEvenSubalgebra (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) (cohomologyRestriction k H)
    (cohomologyRestriction_degree k H)

theorem resEven_val (z : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G))) :
    (resEven k H z).val = cohomologyRestriction k H z.val := rfl

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)
  (hcoc : f ∘ₗ dM k G = 0) (a : ℕ) (ha : Even a)
  (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

/-- The norm classes as classes of the group algebra. -/
def normExt (r n : ℕ) : cohomologyDegree k (MonoidAlgebra k G) n :=
  (groupAlgebraExtEquivRepExt k G n).symm (normClass H f hf hcoc a ha hdeg r n)

/-- The quotient classes as classes of the group algebra of the subgroup. -/
def quotExt (r n : ℕ) : cohomologyDegree k (MonoidAlgebra k H) n :=
  (groupAlgebraExtEquivRepExt k H n).symm (quotClass H f hf hcoc a ha hdeg r n)

theorem normExt_zero : normExt k H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 _) := by
  rw [normExt, normClass_zero]
  exact (LinearEquiv.symm_apply_eq _).mpr (groupAlgebraExtEquivRepExt_id k G).symm

theorem quotExt_zero : quotExt k H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 _) := by
  rw [quotExt, quotClass_zero]
  exact (LinearEquiv.symm_apply_eq _).mpr (groupAlgebraExtEquivRepExt_id k H).symm

theorem quotExt_card (n : ℕ) :
    quotExt k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) n = 0 := by
  rw [quotExt, quotClass_card, map_zero]

/-- The restriction of a norm class, in the cohomology of the group algebras. -/
theorem restriction_normExt (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x)
    (r n m : ℕ) (hn : a + m = n) :
    restrictionDegree k H n (normExt k H f hf hcoc a ha hdeg (r + 1) n) =
      quotExt k H f hf hcoc a ha hdeg (r + 1) n +
        x.comp (quotExt k H f hf hcoc a ha hdeg r m) hn := by
  rw [restrictionDegree_eq, normExt, LinearEquiv.apply_symm_apply,
    res_normClass H f hf hcoc a ha hdeg r n m hn, map_add, hfx, extEquiv_symm_comp,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The coefficients of the norm polynomial. -/
def normCoeff (r : ℕ) : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G)) :=
  ⟨DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) (a * r)
      (normExt k H f hf hcoc a ha hdeg r (a * r)),
    Algebra.subset_adjoin ⟨a * r, ha.mul_right r, _, rfl⟩⟩

/-- The coefficients of the cofactor of the norm polynomial. -/
def quotCoeff (r : ℕ) : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)) :=
  ⟨DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * r)
      (quotExt k H f hf hcoc a ha hdeg r (a * r)),
    Algebra.subset_adjoin ⟨a * r, ha.mul_right r, _, rfl⟩⟩

theorem normCoeff_zero : normCoeff k H f hf hcoc a ha hdeg 0 = 1 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) 0
    (normExt k H f hf hcoc a ha hdeg 0 0) = 1
  rw [normExt_zero]
  rfl

theorem quotCoeff_zero : quotCoeff k H f hf hcoc a ha hdeg 0 = 1 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) 0
    (quotExt k H f hf hcoc a ha hdeg 0 0) = 1
  rw [quotExt_zero]
  rfl

theorem quotCoeff_card : quotCoeff k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) = 0 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * Fintype.card (G ⧸ H))
    (quotExt k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) (a * Fintype.card (G ⧸ H))) = 0
  rw [quotExt_card, map_zero]

/-- The restriction of a coefficient of the norm polynomial. -/
theorem map_normCoeff (b : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)))
    (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hbx : b.val = DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) a x)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x) (r : ℕ) :
    resEven k H (normCoeff k H f hf hcoc a ha hdeg (r + 1)) =
      quotCoeff k H f hf hcoc a ha hdeg (r + 1) + b * quotCoeff k H f hf hcoc a ha hdeg r := by
  have hn : a + a * r = a * (r + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  apply Subtype.ext
  rw [resEven_val]
  change cohomologyRestriction k H (DirectSum.of (cohomologyDegree k (MonoidAlgebra k G))
      (a * (r + 1)) (normExt k H f hf hcoc a ha hdeg (r + 1) (a * (r + 1)))) =
    DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * (r + 1))
        (quotExt k H f hf hcoc a ha hdeg (r + 1) (a * (r + 1))) +
      b.val * DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * r)
        (quotExt k H f hf hcoc a ha hdeg r (a * r))
  rw [cohomologyRestriction_of,
    restriction_normExt k H f hf hcoc a ha hdeg x hfx r (a * (r + 1)) (a * r) hn, map_add,
    extOf_comp x _ hn, hbx]

theorem normPoly_monic :
    (∑ r ∈ range (Fintype.card (G ⧸ H) + 1), C (normCoeff k H f hf hcoc a ha hdeg r) *
      X ^ (Fintype.card (G ⧸ H) - r)).Monic :=
  monic_descending _ _ (normCoeff_zero k H f hf hcoc a ha hdeg)

theorem normPoly_map :
    (∑ r ∈ range (Fintype.card (G ⧸ H) + 1), C (normCoeff k H f hf hcoc a ha hdeg r) *
      X ^ (Fintype.card (G ⧸ H) - r)).map (resEven k H).toRingHom =
      ∑ r ∈ range (Fintype.card (G ⧸ H) + 1),
        C (resEven k H (normCoeff k H f hf hcoc a ha hdeg r)) *
          X ^ (Fintype.card (G ⧸ H) - r) := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rfl

include ha hdeg in
/-- The norm polynomial and its linear factor after restriction. -/
theorem exists_normPoly
    (b : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)))
    (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hbx : b.val = DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) a x)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x) :
    ∃ F : Polynomial (evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G))),
      F.Monic ∧ X + Polynomial.C b ∣ F.map (resEven k H).toRingHom := by
  refine ⟨_, normPoly_monic k H f hf hcoc a ha hdeg,
    Dvd.intro (∑ r ∈ range (Fintype.card (G ⧸ H)),
      C (quotCoeff k H f hf hcoc a ha hdeg r) * X ^ (Fintype.card (G ⧸ H) - 1 - r)) ?_⟩
  rw [normPoly_map]
  exact (descending_factor b (Fintype.card (G ⧸ H)) _ (quotCoeff k H f hf hcoc a ha hdeg)
    (by rw [normCoeff_zero, map_one, quotCoeff_zero])
    (fun r _ => map_normCoeff k H f hf hcoc a ha hdeg b x hbx hfx r)
    (quotCoeff_card k H f hf hcoc a ha hdeg)).symm

end Factors

set_option maxHeartbeats 1600000 in
/-- The norm polynomial: every homogeneous class of even degree of a subgroup of finite index is
a root, up to sign, of a monic polynomial whose coefficients are restrictions of even classes. -/
theorem fixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : FixedCosetFactors k H := by
  intro b hb
  obtain ⟨a, ha, x, hbx⟩ := hb
  let instF : Fintype (G ⧸ H) := Fintype.ofFinite _
  let instL : LinearOrder (G ⧸ H) :=
    LinearOrder.lift' (Fintype.equivFin (G ⧸ H)) (Fintype.equivFin (G ⧸ H)).injective
  obtain ⟨f, hf0, hcoc, hdeg, hfx0⟩ := (Triv.ofSubgroup H).cls_surjective
    (projective_tower_subgroup H) a (groupAlgebraExtEquivRepExt k H a x)
  have hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f := hf0
  have hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x := hfx0
  exact exists_normPoly k H f hf hcoc a ha hdeg b x hbx hfx

end Final

end OMA.EV

theorem EvensVenkov.evens_venkov_proved (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite G] : Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G)) :=
  OMA.EV.solution_of_evenCentral_and_norm (fun k _ _ _ _ G _ _ => OMA.EV.groupEvenCentral k G)
    (fun k _ _ _ _ _ _ _ H => OMA.EV.fixedCosetFactors k H) k G

theorem OMA.solution : type_of% @HopfAlgebraCohomology.cohomologyRing_finiteType_monoidAlgebra := by
  intro k _ G _ _
  exact EvensVenkov.evens_venkov_proved k G
