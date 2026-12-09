import OMAStatements.S_mo_445447
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open CategoryTheory Limits AlgebraicGeometry Opposite
open PrimeSpectrum (basicOpen)
open CommRingCat (ofHom)
open Submonoid (powers)
open MvPolynomial (eval₂Hom)
open Localization (AtPrime)
open SheafOfModules (IsFinitePresentation)
open DerivedCategory.Plus (singleFunctor)
open AlgebraicGeometry.Proj (awayι)
open HomogeneousLocalization (awayMap)
open Localization (Away)
open CategoryTheory.ShortComplex (ShortExact)
open DerivedCategory (Bounded)
open HomogeneousIdeal (irrelevant)
open AlgebraicGeometry.StructureSheaf (openAlgebra)
open PrimeSpectrum (asIdeal)
open Polynomial (natDegree)
open MvPolynomial (aeval)
open MvPolynomial (isHomogeneous_C isHomogeneous_X isHomogeneous_one)
open IsLocalization (mk')
namespace ThmAlias
alias hVMk := HomogeneousLocalization.Away.val_mk
alias hAMk := HomogeneousLocalization.Away.map_mk
alias hVIn := HomogeneousLocalization.val_injective
alias hAwM := HomogeneousLocalization.awayMap_mk
alias cgH := CategoryTheory.ConcreteCategory.congr_hom
alias cAs := CategoryTheory.Category.assoc
alias cv0 := Matrix.cons_val_zero
alias cv1 := Matrix.cons_val_one
alias rAp := RingHom.comp_apply
alias sMC := AlgebraicGeometry.Spec.map_comp
alias oHC := CommRingCat.ofHom_comp
alias lMkE := Localization.mk_eq_mk'
alias lMIS := IsLocalization.Away.mul_invSelf
alias e2X := MvPolynomial.eval₂Hom_X'
alias e2C := MvPolynomial.eval₂Hom_C
alias aeX := MvPolynomial.aeval_X
alias evX := MvPolynomial.eval_X
alias evC := MvPolynomial.eval_C
alias cMo := Polynomial.coeff_monomial
alias mMM := Polynomial.monomial_mul_monomial
alias mbO := PrimeSpectrum.mem_basicOpen
alias msS := Submodule.mem_span_singleton
alias qEZ := Ideal.Quotient.eq_zero_iff_mem
end ThmAlias
open ThmAlias

/-! ### Isolated 3-fold Gorenstein cA2 singularity and 7-chart projective resolution -/

noncomputable section
namespace SR
open OMA.S_mo_445447 MvPolynomial
noncomputable section Gorenstein
open Polynomial TensorProduct
def sA (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    (B[X] ⊗[B] M) →ₗ[B[X]] (B[X] ⊗[B] M) := by
  let bil : B[X] →ₗ[B] (M →ₗ[B] (B[X] ⊗[B] M)) :=
    { toFun := fun p =>
        { toFun := fun m => (Polynomial.X * p) ⊗ₜ[B] m - p ⊗ₜ[B] ((Polynomial.X : B[X]) • m)
          map_add' := fun m₁ m₂ => by
            rw [smul_add, tmul_add, tmul_add, sub_add_sub_comm]
          map_smul' := fun b m => by
            have hcomm : (Polynomial.X : B[X]) • (b • m) = b • ((Polynomial.X : B[X]) • m) := by
              rw [← algebraMap_smul B[X] b m,
                ← algebraMap_smul B[X] b ((Polynomial.X : B[X]) • m),
                ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, mul_comm]
            change (Polynomial.X * p) ⊗ₜ[B] (b • m) - p ⊗ₜ[B] ((Polynomial.X : B[X]) • (b • m)) =
              b • ((Polynomial.X * p) ⊗ₜ[B] m - p ⊗ₜ[B] ((Polynomial.X : B[X]) • m))
            rw [hcomm, ← smul_tmul, ← smul_tmul, smul_sub, smul_tmul', smul_tmul'] }
      map_add' := fun p₁ p₂ => LinearMap.ext (fun m => by
        change (Polynomial.X * (p₁ + p₂)) ⊗ₜ[B] m -
          (p₁ + p₂) ⊗ₜ[B] ((Polynomial.X : B[X]) • m) =
          ((Polynomial.X * p₁) ⊗ₜ[B] m - p₁ ⊗ₜ[B] ((Polynomial.X : B[X]) • m)) +
            ((Polynomial.X * p₂) ⊗ₜ[B] m - p₂ ⊗ₜ[B] ((Polynomial.X : B[X]) • m))
        rw [mul_add, add_tmul, add_tmul, sub_add_sub_comm])
      map_smul' := fun b p => LinearMap.ext (fun m => by
        change (Polynomial.X * (b • p)) ⊗ₜ[B] m -
          (b • p) ⊗ₜ[B] ((Polynomial.X : B[X]) • m) =
          b • ((Polynomial.X * p) ⊗ₜ[B] m - p ⊗ₜ[B] ((Polynomial.X : B[X]) • m))
        rw [mul_smul_comm, smul_sub, smul_tmul', smul_tmul']) }
  exact
    { toFun := TensorProduct.lift bil
      map_add' := map_add (TensorProduct.lift bil)
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul p m =>
          change TensorProduct.lift bil ((q * p) ⊗ₜ[B] m) = q • TensorProduct.lift bil (p ⊗ₜ[B] m)
          simp only [TensorProduct.lift.tmul, bil, LinearMap.coe_mk, AddHom.coe_mk, smul_sub,
            TensorProduct.smul_tmul', smul_eq_mul]
          rw [mul_left_comm]
        | add x y hx hy =>
          change TensorProduct.lift bil (q • (x + y)) = q • TensorProduct.lift bil (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
def sB (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    (B[X] ⊗[B] M) →ₗ[B[X]] M := by
  let bil : B[X] →ₗ[B] (M →ₗ[B] M) :=
    { toFun := fun p =>
        { toFun := fun m => p • m
          map_add' := fun m₁ m₂ => smul_add p m₁ m₂
          map_smul' := fun b m => by
            change p • (b • m) = b • (p • m)
            rw [← algebraMap_smul B[X] b m, ← algebraMap_smul B[X] b (p • m),
              ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul, mul_comm] }
      map_add' := fun p₁ p₂ => LinearMap.ext (fun m => add_smul p₁ p₂ m)
      map_smul' := fun b p => LinearMap.ext (fun m => IsScalarTower.smul_assoc b p m) }
  exact
    { toFun := TensorProduct.lift bil
      map_add' := map_add (TensorProduct.lift bil)
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul p m => exact mul_smul q p m
        | add x y hx hy =>
          change TensorProduct.lift bil (q • (x + y)) = q • TensorProduct.lift bil (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }
def pTE1 (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] : (B[X] ⊗[B] M) ≃ₗ[B] (ℕ →₀ M) :=
  let pEq : B[X] ≃ₗ[B] (ℕ →₀ B) :=
    { toFun := fun p => ⟨p.support, p.coeff, fun {n} => Polynomial.mem_support_iff⟩
      invFun := fun f => f.sum (fun n b => Polynomial.monomial n b)
      map_add' := fun p q => by ext n; exact Polynomial.coeff_add p q n
      map_smul' := fun b p => by ext n; exact Polynomial.coeff_smul b p n
      left_inv := fun p => by
        ext n
        change (∑ k ∈ p.support, Polynomial.monomial k (p.coeff k)).coeff n = p.coeff n
        rw [← Polynomial.as_sum_support p]
      right_inv := fun f => by
        ext n
        change (f.sum (fun k b => Polynomial.monomial k b)).coeff n = f n
        rw [Finsupp.sum, Polynomial.finsetSum_coeff]
        simp [cMo] }
  (TensorProduct.comm B B[X] M).trans
    ((TensorProduct.congr (LinearEquiv.refl B M) pEq).trans
      (finsuppScalarRight B B M ℕ))
lemma pTE (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] (k : ℕ) (m : M) :
    pTE1 B M ((Polynomial.monomial k (1 : B)) ⊗ₜ[B] m) = Finsupp.single k m := by
  ext n
  let s1 : ℕ →₀ B := Finsupp.single k (1 : B)
  have h1 : (⟨(Polynomial.monomial k (1 : B)).support, (Polynomial.monomial k (1 : B)).coeff,
      fun {j} => Polynomial.mem_support_iff⟩ : ℕ →₀ B) = s1 := by
    ext j
    change (Polynomial.monomial k (1 : B)).coeff j = (Finsupp.single k (1 : B)) j
    simp [cMo, Finsupp.single_apply]
  dsimp only [pTE1, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [h1, finsuppScalarRight_apply_tmul_apply]
  simp [s1, Finsupp.single_apply]
lemma sAi (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    Function.Injective (sA B M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  set f := pTE1 B M z with hf
  have hz_eq : z = f.sum (fun k m => (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m) := by
    apply (pTE1 B M).injective
    rw [← hf, map_finsuppSum]
    simp_rw [pTE]
    exact f.sum_single.symm
  have himg : f.sum (fun (k : ℕ) (m : M) =>
      Finsupp.single (k + 1) m - Finsupp.single k ((Polynomial.X : B[X]) • m)) = 0 := by
    have hmap : pTE1 B M (sA B M z) = f.sum (fun (k : ℕ) (m : M) =>
          Finsupp.single (k + 1) m - Finsupp.single k ((Polynomial.X : B[X]) • m)) := by
      conv_lhs => rw [hz_eq]
      rw [map_finsuppSum, map_finsuppSum]
      refine Finsupp.sum_congr (fun k _ => ?_)
      have htm : sA B M ((Polynomial.monomial k (1 : B)) ⊗ₜ[B] f k) = (Polynomial.monomial (k +
          1) (1 : B)) ⊗ₜ[B] f k -
            (Polynomial.monomial k (1 : B)) ⊗ₜ[B] ((Polynomial.X : B[X]) • f k) := by
        have hdef : sA B M ((Polynomial.monomial k (1 : B)) ⊗ₜ[B] f k) =
            ((Polynomial.X : B[X]) * Polynomial.monomial k (1 : B)) ⊗ₜ[B] f k -
              (Polynomial.monomial k (1 : B)) ⊗ₜ[B] ((Polynomial.X : B[X]) • f k) := rfl
        rw [hdef, Polynomial.X_mul_monomial]
      rw [htm, map_sub, pTE, pTE]
    rw [← hmap, hz, map_zero]
  have hcoeff : ∀ n : ℕ, (if n = 0 then (0 : M) else f (n - 1)) = (Polynomial.X : B[X]) • f n := by
    intro n
    have h0 : (∑ k ∈ f.support,
        (Finsupp.single (k + 1) (f k) - Finsupp.single k ((Polynomial.X : B[X]) • f k))) n = 0 :=
      DFunLike.congr_fun himg n
    rw [Finsupp.finsetSum_apply] at h0
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply] at h0
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
    have hr : ∑ x ∈ f.support, (if x = n then (Polynomial.X : B[X]) • f x else 0) =
        (Polynomial.X : B[X]) • f n := by
      by_cases hn : n ∈ f.support
      · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => absurd hn h), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = n => hn (h ▸ hb))),
          Finsupp.notMem_support_iff.mp hn, smul_zero]
    have hl : ∑ x ∈ f.support, (if x + 1 = n then f x else 0) =
        if n = 0 then 0 else f (n - 1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
        by_cases hk : k ∈ f.support
        · rw [Finset.sum_eq_single k (fun b _ hb => if_neg hb) (fun h => absurd hk h), if_pos rfl]
        · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = k => hk (h ▸ hb))),
            Finsupp.notMem_support_iff.mp hk]
    rwa [hl, hr] at h0
  suffices hfn : ∀ n : ℕ, f n = 0 by
    have hf0 : f = 0 := by ext n; exact hfn n
    rw [hz_eq, hf0, Finsupp.sum_zero_index]
  have hlarge : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = 0 := by
    by_cases hne : f.support.Nonempty
    · refine ⟨f.support.max' hne + 1, fun n hn => Finsupp.notMem_support_iff.mp (fun hmem => ?_)⟩
      have := Finset.le_max' f.support n hmem
      omega
    · exact ⟨0, fun n _ => Finsupp.notMem_support_iff.mp
        (fun hmem => hne ⟨n, hmem⟩)⟩
  rcases hlarge with ⟨N, hN⟩
  have hdesc : ∀ K : ℕ, (∀ n : ℕ, K ≤ n → f n = 0) → ∀ n : ℕ, f n = 0 := by
    intro K
    induction K with
    | zero => exact fun h0 n => h0 n (Nat.zero_le n)
    | succ K ih =>
      intro hK
      refine ih (fun n hn => ?_)
      rcases eq_or_lt_of_le hn with rfl | hlt
      · have hc := hcoeff (K + 1)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hK (K + 1) le_rfl,
          smul_zero] at hc
        exact hc
      · exact hK n hlt
  exact hdesc N hN
lemma sBs (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    Function.Surjective (sB B M) := fun m =>
  ⟨(1 : B[X]) ⊗ₜ[B] m, by change (1 : B[X]) • m = m; exact one_smul B[X] m⟩
lemma sce (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    (sB B M).comp (sA B M) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p m =>
    have h : sB B M (sA B M (p ⊗ₜ[B] m)) =
        (Polynomial.X * p) • m - p • ((Polynomial.X : B[X]) • m) := by
      change sB B M (((Polynomial.X * p) ⊗ₜ[B] m) - p ⊗ₜ[B] ((Polynomial.X : B[X]) • m)) = _
      rw [map_sub]; rfl
    change sB B M (sA B M (p ⊗ₜ[B] m)) = 0
    rw [h, ← mul_smul, mul_comm p, sub_self]
  | add x y hx hy =>
    simp only [map_add, LinearMap.zero_apply] at hx hy ⊢
    rw [hx, hy, add_zero]
lemma se (B : Type) [CommRing B] (M : Type) [AddCommGroup M]
    [Module B M] [Module B[X] M] [IsScalarTower B B[X] M] :
    Function.Exact (sA B M) (sB B M) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (sce B M))
  intro z hz
  have hmod : ∀ (k : ℕ) (m : M), (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m -
        (1 : B[X]) ⊗ₜ[B] ((Polynomial.monomial k (1 : B)) • m) ∈
        LinearMap.range (sA B M) := by
    intro k
    induction k with
    | zero =>
      intro m
      have h1 : Polynomial.monomial 0 (1 : B) = 1 := Polynomial.C_1
      rw [h1, one_smul, sub_self]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro m
      have hstep : (Polynomial.monomial (k + 1) (1 : B)) ⊗ₜ[B] m -
          (Polynomial.monomial k (1 : B)) ⊗ₜ[B] ((Polynomial.X : B[X]) • m) ∈
          LinearMap.range (sA B M) :=
        ⟨(Polynomial.monomial k (1 : B)) ⊗ₜ[B] m, by
          have : sA B M ((Polynomial.monomial k (1 : B)) ⊗ₜ[B] m) =
              ((Polynomial.X : B[X]) * Polynomial.monomial k (1 : B)) ⊗ₜ[B] m -
                (Polynomial.monomial k (1 : B)) ⊗ₜ[B] ((Polynomial.X : B[X]) • m) := rfl
          rw [this, Polynomial.X_mul_monomial]⟩
      have hmk : Polynomial.monomial (k + 1) (1 : B) =
          Polynomial.monomial k (1 : B) * Polynomial.X := by
        rw [← Polynomial.X_mul_monomial, mul_comm]
      have hsub := Submodule.add_mem _ hstep (ih ((Polynomial.X : B[X]) • m))
      rwa [sub_add_sub_cancel, ← mul_smul, ← hmk] at hsub
  set f := pTE1 B M z with hf
  have hz_eq : z = f.sum (fun k m => (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m) := by
    apply (pTE1 B M).injective
    rw [← hf, map_finsuppSum]
    simp_rw [pTE]
    exact f.sum_single.symm
  have hsum_mem : f.sum (fun k m => (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m -
        (1 : B[X]) ⊗ₜ[B] ((Polynomial.monomial k (1 : B)) • m)) ∈
      LinearMap.range (sA B M) :=
    Submodule.sum_mem _ (fun k _ => hmod k (f k))
  have hbeta : f.sum (fun k m => (Polynomial.monomial k (1 : B)) • m) = 0 := by
    have h0 : sB B M z = 0 := hz
    rw [hz_eq, map_finsuppSum] at h0
    exact h0
  have hsplit : f.sum (fun k m => (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m -
        (1 : B[X]) ⊗ₜ[B] ((Polynomial.monomial k (1 : B)) • m)) = z := by
    simp only [Finsupp.sum, Finset.sum_sub_distrib, ← tmul_sum]
    change f.sum (fun k m => (Polynomial.monomial k (1 : B)) ⊗ₜ[B] m) -
      (1 : B[X]) ⊗ₜ[B] f.sum (fun k m => (Polynomial.monomial k (1 : B)) • m) = z
    rw [← hz_eq, hbeta, tmul_zero, sub_zero]
  rwa [hsplit] at hsum_mem
lemma pth (B : Type) [CommRing B] :
    ∀ (n : ℕ) (N : ModuleCat.{0} B), HasProjectiveDimensionLE N n →
      HasProjectiveDimensionLE (ModuleCat.of B[X] (B[X] ⊗[B] N)) n
  | 0, N, hN => by
    have _ : Projective N := by
      rwa [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one] at hN
    have _ : Module.Projective B N := ModuleCat.projective_of_module_projective N
    have _ : Module.Projective B[X] (B[X] ⊗[B] N) := Module.Projective.tensorProduct
    have hproj' : Projective (ModuleCat.of B[X] (B[X] ⊗[B] N)) := inferInstance
    rw [HasProjectiveDimensionLE, zero_add, ← projective_iff_hasProjectiveDimensionLT_one]
    exact hproj'
  | n + 1, N, hN => by
    have ep : EnoughProjectives (ModuleCat.{0} B) := inferInstance
    rcases ep.1 N with ⟨p⟩
    let S := ShortComplex.mk (kernel.ι p.f) p.f (kernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p.f }
    have hP : Projective S.X₂ := p.projective
    have hK : HasProjectiveDimensionLE S.X₁ n := (hS.hasProjectiveDimensionLT_X₃_iff n hP).mp hN
    have hgf : S.g.hom.comp S.f.hom = 0 := LinearMap.ext (fun y => cgH S.zero y)
    let T := ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.baseChange B[X] S.f.hom))
      (ModuleCat.ofHom (LinearMap.baseChange B[X] S.g.hom))
      (ModuleCat.hom_ext (by
        rw [ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          ← LinearMap.baseChange_comp, hgf, LinearMap.baseChange_zero]))
    have hS_ex : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    have hS_inj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
    have hS_surj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
    have hT : T.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mpr
          (Module.Flat.lTensor_exact B[X] hS_ex)
        mono_f := (ModuleCat.mono_iff_injective T.f).mpr
          (Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hS_inj)
        epi_g := (ModuleCat.epi_iff_surjective T.g).mpr
          (LinearMap.lTensor_surjective B[X] hS_surj) }
    have hTP : Projective T.X₂ := by
      have _ : Projective S.X₂ := hP
      have _ : Module.Projective B S.X₂ := ModuleCat.projective_of_module_projective S.X₂
      have _ : Module.Projective B[X] (B[X] ⊗[B] S.X₂) := Module.Projective.tensorProduct
      exact inferInstanceAs (Projective (ModuleCat.of B[X] (B[X] ⊗[B] S.X₂)))
    have _ : HasProjectiveDimensionLT T.X₁ (n + 1) := pth B n S.X₁ hK
    exact (hT.hasProjectiveDimensionLT_X₃_iff n hTP).mpr inferInstance
lemma gpD1 {B : Type} [CommRing B] {n : ℕ}
    (hB : ∀ N : ModuleCat.{0} B, HasProjectiveDimensionLE N n) :
    ∀ M : ModuleCat.{0} B[X], HasProjectiveDimensionLE M (n + 1) := by
  intro M
  let _ : Module B M := Module.compHom M (algebraMap B B[X])
  have _ : IsScalarTower B B[X] M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let S := ShortComplex.mk
    (ModuleCat.ofHom (sA B M))
    (ModuleCat.ofHom (sB B M))
    (ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
      exact sce B M))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
        (se B M)
      mono_f := (ModuleCat.mono_iff_injective S.f).mpr (sAi B M)
      epi_g := (ModuleCat.epi_iff_surjective S.g).mpr (sBs B M) }
  have h1 : HasProjectiveDimensionLT S.X₁ (n + 1) :=
    pth B n (ModuleCat.of B M) (hB (ModuleCat.of B M))
  have h2 : HasProjectiveDimensionLT S.X₂ (n + 2) :=
    @hasProjectiveDimensionLT_of_ge _ _ _ S.X₂ (n + 1) (n + 2) (Nat.le_succ _) h1
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) h1 h2
lemma hPD {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [EnoughProjectives C] [EnoughProjectives D]
    (E : C ≌ D) (n : ℕ) (X : C) (hX : HasProjectiveDimensionLT X n) :
    HasProjectiveDimensionLT (E.functor.obj X) n := by
  have _ : E.functor.IsEquivalence := E.isEquivalence_functor
  induction n generalizing X with
  | zero =>
    have hz : IsZero X := (hasProjectiveDimensionLT_zero_iff_isZero X).mp hX
    exact (E.functor.map_isZero hz).hasProjectiveDimensionLT_zero
  | succ k ih => cases k with
    | zero =>
      have _ : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr hX
      have _ : Projective (E.functor.obj X) := E.functor.projective_obj X
      infer_instance
    | succ m =>
      obtain ⟨p⟩ := (inferInstance : EnoughProjectives C).1 X
      let S := ShortComplex.mk (kernel.ι p.f) p.f (kernel.condition p.f)
      have hS : S.ShortExact := { exact := ShortComplex.exact_kernel p.f }
      have hK : HasProjectiveDimensionLT S.X₁ (m + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff m p.projective).mp hX
      have hSE : (S.map E.functor).ShortExact := hS.map_of_exact E.functor
      have _ : Projective S.X₂ := p.projective
      have hPE : Projective (S.map E.functor).X₂ := E.functor.projective_obj S.X₂
      exact (hSE.hasProjectiveDimensionLT_X₃_iff m hPE).mpr (ih S.X₁ hK)
lemma hID {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    (E : C ≌ D) (n : ℕ) (X : C) (hX : HasInjectiveDimensionLT X n) :
    HasInjectiveDimensionLT (E.functor.obj X) n := by
  have _ : E.functor.IsEquivalence := E.isEquivalence_functor
  induction n generalizing X with
  | zero =>
    exact (E.functor.map_isZero ((hasInjectiveDimensionLT_zero_iff_isZero X).mp
        hX)).hasInjectiveDimensionLT_zero
  | succ k ih => cases k with
    | zero =>
      have _ : Injective X := injective_iff_hasInjectiveDimensionLT_one.mpr hX
      have _ : Injective (E.functor.obj X) := E.functor.injective_obj X
      infer_instance
    | succ m =>
      rcases (inferInstance : EnoughInjectives C).1 X with ⟨J, hJ, ι, _⟩
      let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
      have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
      have hQ : HasInjectiveDimensionLT S.X₃ (m + 1) :=
        (hS.hasInjectiveDimensionLT_X₃_iff m hJ).mpr hX
      have hSE : (S.map E.functor).ShortExact := hS.map_of_exact E.functor
      have hJE : Injective (S.map E.functor).X₂ := E.functor.injective_obj S.X₂
      exact (hSE.hasInjectiveDimensionLT_X₃_iff m hJE).mp (ih S.X₃ hQ)
lemma gpD :
    ∀ (n : ℕ) (M : ModuleCat.{0} (MvPolynomial (Fin n) ℂ)), HasProjectiveDimensionLE M n
  | 0, M => by
    let e : MvPolynomial (Fin 0) ℂ ≃+* ℂ := (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv
    let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
    let MC : ModuleCat.{0} ℂ := eqv.inverse.obj M
    have _ : Module.Free ℂ MC := Module.Free.of_divisionRing ℂ MC
    have _ : Module.Projective ℂ MC := Module.Projective.of_free
    have _ : Projective MC := inferInstance
    have hMC : HasProjectiveDimensionLT MC 1 := inferInstance
    have hFMC : HasProjectiveDimensionLT (eqv.functor.obj MC) 1 := hPD eqv 1 MC hMC
    exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (eqv.counitIso.app M) 1 hFMC
  | n + 1, M => by
    let e : MvPolynomial (Fin (n + 1)) ℂ ≃+* (MvPolynomial (Fin n) ℂ)[X] :=
      (MvPolynomial.finSuccEquiv ℂ n).toRingEquiv
    let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
    let M' : ModuleCat.{0} (MvPolynomial (Fin n) ℂ)[X] := eqv.inverse.obj M
    have hM' : HasProjectiveDimensionLT M' (n + 2) := gpD1 (gpD n) M'
    have hFM' : HasProjectiveDimensionLT (eqv.functor.obj M') (n + 2) := hPD eqv (n + 2) M' hM'
    exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (eqv.counitIso.app M) (n + 2) hFM'
def tS (S : Type) [CommRing S] (f : S) (I : Type) [AddCommGroup I] [Module S I] :
    Submodule S I :=
  LinearMap.ker (LinearMap.lsmul S I f)
instance instModuleQuotTorsion (S : Type) [CommRing S] (f : S)
    (I : Type) [AddCommGroup I] [Module S I] :
    Module (S ⧸ Ideal.span ({f} : Set S)) (tS S f I) where
  smul q x := Quotient.liftOn' q (fun s => s • x) (fun a b hab => by
    apply Subtype.ext
    have hmem : a - b ∈ Ideal.span ({f} : Set S) := (Submodule.quotientRel_def _).mp hab
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hx : f • (x : I) = 0 := x.2
    calc a • (x : I) = (b + (a - b)) • (x : I) := by rw [add_sub_cancel]
      _ = b • (x : I) + (f * c) • (x : I) := by rw [add_smul, hc]
      _ = b • (x : I) + c • (f • (x : I)) := by rw [mul_comm, mul_smul]
      _ = b • (x : I) := by rw [hx, smul_zero, add_zero])
  one_smul x := one_smul S x
  mul_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ (fun a b => mul_smul a b x)
  smul_zero q := Quotient.inductionOn' q (fun a => smul_zero a)
  smul_add q x y := Quotient.inductionOn' q (fun a => smul_add a x y)
  add_smul q₁ q₂ x := Quotient.inductionOn₂' q₁ q₂ (fun a b => add_smul a b x)
  zero_smul x := zero_smul S x
lemma ito (S : Type) [CommRing S] (f : S)
    (I : ModuleCat.{0} S) [hIobj : Injective I] :
    Injective (ModuleCat.of (S ⧸ Ideal.span ({f} : Set S)) (tS S f I)) := by
  set R := S ⧸ Ideal.span ({f} : Set S)
  rw [← Module.injective_iff_injective_object]
  have hI : Module.Injective S I := (Module.injective_iff_injective_object S I).mpr hIobj
  refine ⟨fun {M N} _ _ _ _ u hu g => ?_⟩
  let _ : Module S M := Module.compHom M (Ideal.Quotient.mk (Ideal.span ({f} : Set S)))
  let _ : Module S N := Module.compHom N (Ideal.Quotient.mk (Ideal.span ({f} : Set S)))
  let uS : M →ₗ[S] N :=
    { toAddHom := u.toAddHom
      map_smul' := fun s m => u.map_smul (Ideal.Quotient.mk _ s) m }
  let gS : M →ₗ[S] I :=
    { toFun := fun m => (g m : I)
      map_add' := fun x y => congr_arg Subtype.val (g.map_add x y)
      map_smul' := fun s m => congr_arg Subtype.val (g.map_smul (Ideal.Quotient.mk _ s) m) }
  obtain ⟨hS, hhS⟩ := hI.out uS hu gS
  have htor : ∀ n : N, hS n ∈ tS S f I := fun n => by
    change f • hS n = 0
    have hsm : hS ((Ideal.Quotient.mk (Ideal.span ({f} : Set S)) f) • n) = f • hS n :=
      hS.map_smul f n
    have hqf : Ideal.Quotient.mk (Ideal.span ({f} : Set S)) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hqf, zero_smul, map_zero] at hsm
    exact hsm.symm
  refine ⟨{ toFun := fun n => ⟨hS n, htor n⟩
            map_add' := fun x y => Subtype.ext (hS.map_add x y)
            map_smul' := fun q n => Quotient.inductionOn' q
              (fun s => Subtype.ext (hS.map_smul s n)) },
    fun m => Subtype.ext (hhS m)⟩
def tM (S : Type) [CommRing S] (f : S)
    {I J : Type} [AddCommGroup I] [Module S I] [AddCommGroup J] [Module S J]
    (φ : I →ₗ[S] J) :
    (tS S f I) →ₗ[S ⧸ Ideal.span ({f} : Set S)] (tS S f J) where
  toFun x := ⟨φ x.1, by
    change f • φ x.1 = 0
    have hx : f • x.1 = 0 := x.2
    rw [← φ.map_smul, hx, map_zero]⟩
  map_add' x y := Subtype.ext (φ.map_add x.1 y.1)
  map_smul' q x := Quotient.inductionOn' q (fun s => Subtype.ext (φ.map_smul s x.1))
lemma sso (S : Type) [CommRing S] {f : S}
    (hf : ∀ s : S, f * s = 0 → s = 0) (I : ModuleCat.{0} S) [hIobj : Injective I] :
    Function.Surjective (fun x : I => f • x) := by
  have hI : Module.Injective S I := (Module.injective_iff_injective_object S I).mpr hIobj
  intro y
  let u : S →ₗ[S] S := LinearMap.mulLeft S f
  have hu : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    exact hf
  let g : S →ₗ[S] I := LinearMap.toSpanSingleton S I y
  obtain ⟨h, hh⟩ := hI.out u hu g
  refine ⟨h 1, ?_⟩
  have h1 := hh 1
  change h (f * 1) = (1 : S) • y at h1
  rw [one_smul, ← smul_eq_mul, h.map_smul] at h1
  exact h1
lemma thI (S : Type) [CommRing S] {f : S}
    (hf : ∀ s : S, f * s = 0 → s = 0) :
    ∀ (k : ℕ) (M : ModuleCat.{0} S), (∀ x : M, ∃ y : M, f • y = x) → HasInjectiveDimensionLE M k →
      HasInjectiveDimensionLE
        (ModuleCat.of (S ⧸ Ideal.span ({f} : Set S)) (tS S f M)) k
  | 0, M, _, hM => by
    have _ : Injective M := by
      rwa [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one] at hM
    have _ : Injective
        (ModuleCat.of (S ⧸ Ideal.span ({f} : Set S)) (tS S f M)) :=
      ito S f M
    rw [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one]
    infer_instance
  | k + 1, M, hdiv, hM => by
    have ei : EnoughInjectives (ModuleCat.{0} S) := inferInstance
    rcases ei.1 M with ⟨J, hJ, ι, hmono⟩
    let SM := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hSM : SM.ShortExact := { exact := ShortComplex.exact_cokernel ι }
    have _ : HasInjectiveDimensionLT SM.X₁ (k + 2) := hM
    have hQ : HasInjectiveDimensionLE SM.X₃ k := (hSM.hasInjectiveDimensionLT_X₃_iff k hJ).mpr hM
    have hιM : Function.Injective SM.f.hom := (ModuleCat.mono_iff_injective SM.f).mp hmono
    have hπM : Function.Surjective SM.g.hom := (ModuleCat.epi_iff_surjective SM.g).mp hSM.epi_g
    have hM_ex : Function.Exact SM.f.hom SM.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact SM).mp hSM.exact
    have hQdiv : ∀ z : SM.X₃, ∃ w : SM.X₃, f • w = z := fun z => by
      obtain ⟨x, rfl⟩ := hπM z
      obtain ⟨y, hy⟩ := sso S hf J x
      have hfy : f • y = x := hy
      exact ⟨SM.g.hom y, by rw [← map_smul, hfy]⟩
    let u1 := tM S f SM.f.hom
    let u2 := tM S f SM.g.hom
    have hu1 : Function.Injective u1 := fun a b hab =>
      Subtype.ext (hιM (congr_arg Subtype.val hab))
    have hu2 : Function.Surjective u2 := fun c => by
      obtain ⟨x, hx⟩ := hπM c.1
      obtain ⟨m, hm⟩ : ∃ m : M, SM.f.hom m = f • x :=
        (hM_ex _).mp (by rw [map_smul, hx]; exact c.2)
      obtain ⟨m₀, rfl⟩ := hdiv m
      refine ⟨⟨x - SM.f.hom m₀, ?_⟩, Subtype.ext ?_⟩
      · change f • (x - SM.f.hom m₀) = 0
        rw [smul_sub, ← map_smul, hm, sub_self]
      · change SM.g.hom (x - SM.f.hom m₀) = c.1
        rw [map_sub, hx, (hM_ex _).mpr ⟨m₀, rfl⟩, sub_zero]
    have hu_ex : Function.Exact u1 u2 := fun y => ⟨fun hy => by
        obtain ⟨m, hm⟩ : ∃ m : M, SM.f.hom m = y.1 := (hM_ex y.1).mp (congr_arg Subtype.val hy)
        have hfm : f • m = 0 := hιM (by rw [map_smul, hm, map_zero]; exact y.2)
        exact ⟨⟨m, hfm⟩, Subtype.ext hm⟩,
       fun ⟨a, ha⟩ => by
        rw [← ha]; exact Subtype.ext ((hM_ex _).mpr ⟨a.1, rfl⟩)⟩
    let TR := ShortComplex.mk (ModuleCat.ofHom u1) (ModuleCat.ofHom u2)
      (ModuleCat.hom_ext (LinearMap.ext (fun a => Subtype.ext ((hM_ex _).mpr ⟨a.1, rfl⟩))))
    have hTR : TR.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact TR).mpr hu_ex
        mono_f := (ModuleCat.mono_iff_injective TR.f).mpr hu1
        epi_g := (ModuleCat.epi_iff_surjective TR.g).mpr hu2 }
    have hTRJ : Injective TR.X₂ := ito S f J
    have _ : HasInjectiveDimensionLT TR.X₃ (k + 1) := thI S hf k SM.X₃ hQdiv hQ
    exact (hTR.hasInjectiveDimensionLT_X₃_iff k hTRJ).mp inferInstance
lemma hhI (S : Type) [CommRing S] {f : S}
    (hf : ∀ s : S, f * s = 0 → s = 0) {n : ℕ}
    (hS : HasInjectiveDimensionLE (ModuleCat.of S S) (n + 1)) :
    HasInjectiveDimensionLE
      (ModuleCat.of (S ⧸ Ideal.span ({f} : Set S)) (S ⧸ Ideal.span ({f} : Set S))) n := by
  set R := S ⧸ Ideal.span ({f} : Set S)
  have ei : EnoughInjectives (ModuleCat.{0} S) := inferInstance
  rcases ei.1 (ModuleCat.of S S) with ⟨I0, hI0, ι0, hmono0⟩
  let S0 := ShortComplex.mk ι0 (cokernel.π ι0) (cokernel.condition ι0)
  have hS0 : S0.ShortExact := { exact := ShortComplex.exact_cokernel ι0 }
  have _ : HasInjectiveDimensionLT S0.X₁ (n + 2) := hS
  have hC1 : HasInjectiveDimensionLE S0.X₃ n := (hS0.hasInjectiveDimensionLT_X₃_iff n hI0).mpr hS
  have hι_inj : Function.Injective S0.f.hom := (ModuleCat.mono_iff_injective S0.f).mp hmono0
  have hπ_surj : Function.Surjective S0.g.hom := (ModuleCat.epi_iff_surjective S0.g).mp hS0.epi_g
  have h0_ex : Function.Exact S0.f.hom S0.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S0).mp hS0.exact
  have h0_mem : ∀ y : S0.X₂, S0.g.hom y = 0 → ∃ s : S, S0.f.hom s = y :=
    fun y hy => (h0_ex y).mp hy
  have hδ_rel : ∀ (c : tS S f S0.X₃) (x₁ x₂ : S0.X₂) (s₁ s₂ : S),
      S0.g.hom x₁ = c.1 → S0.g.hom x₂ = c.1 → S0.f.hom s₁ = f • x₁ → S0.f.hom s₂ = f • x₂ →
      Ideal.Quotient.mk (Ideal.span ({f} : Set S)) s₁ =
        Ideal.Quotient.mk (Ideal.span ({f} : Set S)) s₂ := by
    intro c x₁ x₂ s₁ s₂ hx₁ hx₂ hs₁ hs₂
    obtain ⟨t, ht⟩ := h0_mem (x₁ - x₂) (by rw [map_sub, hx₁, hx₂, sub_self])
    have hst : s₁ - s₂ = f * t := hι_inj (by
      rw [map_sub, hs₁, hs₂, ← smul_sub, ← ht, ← smul_eq_mul, map_smul])
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨t, hst⟩)
  let δFun : tS S f S0.X₃ → R := fun c =>
    let hex : ∃ s : S, S0.f.hom s = f • Classical.choose (hπ_surj c.1) :=
      h0_mem _ (by rw [map_smul, Classical.choose_spec (hπ_surj c.1)]; exact c.2)
    Ideal.Quotient.mk (Ideal.span ({f} : Set S)) (Classical.choose hex)
  have hδ_spec : ∀ (c : tS S f S0.X₃) (x : S0.X₂) (s : S), S0.g.hom x = c.1 → S0.f.hom s = f • x →
      δFun c = Ideal.Quotient.mk (Ideal.span ({f} : Set S)) s := by
    intro c x s hx hs
    set x₀ := Classical.choose (hπ_surj c.1)
    have hx₀ : S0.g.hom x₀ = c.1 := Classical.choose_spec (hπ_surj c.1)
    have hex₀ : ∃ s₀ : S, S0.f.hom s₀ = f • x₀ := h0_mem _ (by rw [map_smul, hx₀]; exact c.2)
    exact hδ_rel c x₀ x (Classical.choose hex₀) s hx₀ hx (Classical.choose_spec hex₀) hs
  let δ : tS S f S0.X₃ →ₗ[R] R :=
    { toFun := δFun
      map_add' := fun c₁ c₂ => by
        obtain ⟨x₁, hx₁⟩ := hπ_surj c₁.1
        obtain ⟨x₂, hx₂⟩ := hπ_surj c₂.1
        obtain ⟨s₁, hs₁⟩ := h0_mem _ (by rw [map_smul, hx₁]; exact c₁.2)
        obtain ⟨s₂, hs₂⟩ := h0_mem _ (by rw [map_smul, hx₂]; exact c₂.2)
        rw [hδ_spec c₁ x₁ s₁ hx₁ hs₁, hδ_spec c₂ x₂ s₂ hx₂ hs₂, ← map_add,
          hδ_spec (c₁ + c₂) (x₁ + x₂) (s₁ + s₂) (by rw [map_add, hx₁, hx₂]; rfl)
            (by rw [map_add, smul_add, hs₁, hs₂])]
      map_smul' := fun q c => Quotient.inductionOn' q (fun a => by
        obtain ⟨x, hx⟩ := hπ_surj c.1
        obtain ⟨s, hs⟩ := h0_mem _ (by rw [map_smul, hx]; exact c.2)
        change δFun (Ideal.Quotient.mk _ a • c) = Ideal.Quotient.mk _ a * δFun c
        rw [hδ_spec c x s hx hs, ← map_mul]
        exact hδ_spec _ (a • x) (a * s) (by rw [map_smul, hx]; rfl)
          (by rw [← smul_eq_mul, map_smul, hs, smul_comm f a x])) }
  have hδ_surj : Function.Surjective δ := fun q => Quotient.inductionOn' q (fun s => by
      obtain ⟨x, hx⟩ := sso S hf I0 (S0.f.hom s)
      have hfx : f • x = S0.f.hom s := hx
      exact ⟨⟨S0.g.hom x, by
          change f • S0.g.hom x = 0; rw [← map_smul, hfx]
          exact (h0_ex _).mpr ⟨s, rfl⟩⟩,
        hδ_spec _ x s rfl hfx.symm⟩)
  let τ := tM S f S0.g.hom
  have hτ_inj : Function.Injective τ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply Subtype.ext
    obtain ⟨s, hs⟩ := h0_mem y.1 (congr_arg Subtype.val hy)
    have hfs : f * s = 0 := hι_inj (by
      rw [map_zero, ← smul_eq_mul, S0.f.hom.map_smul, hs]; exact y.2)
    rw [← hs, hf s hfs, map_zero]; rfl
  have hτδ_ex : Function.Exact τ δ := fun c => ⟨fun hc => by
      obtain ⟨x, hx⟩ := hπ_surj c.1
      obtain ⟨s, hs⟩ := h0_mem _ (by rw [map_smul, hx]; exact c.2)
      have hq : Ideal.Quotient.mk (Ideal.span ({f} : Set S)) s = 0 :=
        (hδ_spec c x s hx hs).symm.trans hc
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      refine ⟨⟨x - S0.f.hom t, ?_⟩, Subtype.ext ?_⟩
      · change f • (x - S0.f.hom t) = 0
        rw [smul_sub, ← hs, ht, ← map_smul, smul_eq_mul, sub_self]
      · change S0.g.hom (x - S0.f.hom t) = c.1
        rw [map_sub, hx, (h0_ex _).mpr ⟨t, rfl⟩, sub_zero],
     fun ⟨y, hy⟩ => by
      rw [← hy]
      exact hδ_spec (τ y) y.1 0 rfl (by rw [map_zero]; exact (show f • y.1 = 0 from y.2).symm)⟩
  have hC1_div : ∀ z : S0.X₃, ∃ w : S0.X₃, f • w = z := fun z => by
    obtain ⟨x, rfl⟩ := hπ_surj z
    obtain ⟨y, hy⟩ := sso S hf I0 x
    have hfy : f • y = x := hy
    exact ⟨S0.g.hom y, by rw [← map_smul, hfy]⟩
  have _ : HasInjectiveDimensionLT (ModuleCat.of R (tS S f S0.X₃)) (n + 1) :=
    thI S hf n S0.X₃ hC1_div hC1
  have _ : Injective (ModuleCat.of R (tS S f I0)) := ito S f I0
  have _ : Mono (ModuleCat.ofHom τ) := (ModuleCat.mono_iff_injective _).mpr hτ_inj
  let ret : ModuleCat.of R (tS S f S0.X₃) ⟶
      ModuleCat.of R (tS S f I0) :=
    Injective.factorThru (𝟙 _) (ModuleCat.ofHom τ)
  obtain ⟨c1, hc1⟩ := hδ_surj (1 : R)
  let c0 : tS S f S0.X₃ := c1 - τ (ret.hom c1)
  have hδ0 : δ c0 = 1 := by
    rw [map_sub, hc1, (hτδ_ex _).mpr ⟨ret.hom c1, rfl⟩, sub_zero]
  let sec : R →ₗ[R] tS S f S0.X₃ := LinearMap.toSpanSingleton R _ c0
  let rct : Retract (ModuleCat.of R R) (ModuleCat.of R (tS S f S0.X₃)) :=
    { i := ModuleCat.ofHom sec
      r := ModuleCat.ofHom δ
      retract := ModuleCat.hom_ext (LinearMap.ext (fun r => by
        change δ (r • c0) = r
        rw [map_smul, smul_eq_mul, hδ0, mul_one])) }
  exact rct.hasInjectiveDimensionLT (n + 1)
end Gorenstein
abbrev P4 : Type := MvPolynomial (Fin 4) ℂ
def cA21 : P4 := X 0 * X 1 - X 2 * (X 2 ^ 2 - X 3 ^ 2)
def cA22 : Ideal P4 := Ideal.span ({cA21} : Set P4)
abbrev RB1 : Type := P4 ⧸ cA22
def mkR : P4 →+* RB1 := Ideal.Quotient.mk cA22
def rU : RB1 := mkR (X 0)
def rV : RB1 := mkR (X 1)
def rZ : RB1 := mkR (X 2)
def rW : RB1 := mkR (X 3)
def rY : RB1 := rZ - rW
lemma rUe : rU * rV = rZ * (rZ ^ 2 - rW ^ 2) := by
  change mkR (X 0) * mkR (X 1) = mkR (X 2) * (mkR (X 2) ^ 2 - mkR (X 3) ^ 2)
  rw [← map_pow, ← map_pow, ← map_sub, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
lemma cA23 : cA21 ≠ 0 := by
  intro h
  have hev := congr_arg (MvPolynomial.eval ![1, 1, 0, 0]) h
  simp [cA21] at hev
lemma cA24 : cA22.IsPrime := by
  rw [cA22, Ideal.span_singleton_prime cA23]
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
  let e : P4 ≃+* Polynomial (MvPolynomial (Fin 3) ℂ) :=
    (MvPolynomial.finSuccEquiv ℂ 3).toRingEquiv
  let q : Polynomial (MvPolynomial (Fin 3) ℂ) := e cA21
  have hq : q = Polynomial.C (X (0 : Fin 3)) * Polynomial.X -
      Polynomial.C (X (1 : Fin 3) * (X (1 : Fin 3) ^ 2 - X (2 : Fin 3) ^ 2)) := by
    change finSuccEquiv ℂ 3 (X 0 * X (Fin.succ 0) -
      X (Fin.succ 1) * (X (Fin.succ 1) ^ 2 - X (Fin.succ 2) ^ 2)) = _
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      mul_comm Polynomial.X]
  have ha0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hb0 : (X (1 : Fin 3) * (X (1 : Fin 3) ^ 2 - X (2 : Fin 3) ^ 2) :
      MvPolynomial (Fin 3) ℂ) ≠ 0 := by
    intro h
    have hev := congr_arg (MvPolynomial.eval ![0, 1, 0]) h
    simp at hev
  have hndvd : ¬ (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ∣
      X (1 : Fin 3) * (X (1 : Fin 3) ^ 2 - X (2 : Fin 3) ^ 2) := by
    rintro ⟨g, hg⟩
    let ev0 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
      (eval₂Hom MvPolynomial.C ![0, X 0, X 1])
    have h1 := congr_arg ev0 hg
    simp only [ev0, map_mul, map_sub, map_pow, eval₂Hom_X', cv0, cv1, zero_mul] at h1
    have h2 := congr_arg (MvPolynomial.eval ![1, 0]) h1
    simp at h2
  have hq_nd : q.natDegree = 1 := by
    rw [hq, sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ ha0
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha0]
      exact Nat.zero_lt_one
  have hq_nunit : ¬ IsUnit q := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hq_irr : Irreducible q := by
    refine ⟨hq_nunit, fun f g hfg => ?_⟩
    have hf0 : f ≠ 0 := fun h => by
      have h1 : q = 0 := by rw [hfg, h, zero_mul]
      simp [h1] at hq_nd
    have hg0 : g ≠ 0 := fun h => by
      have h1 : q = 0 := by rw [hfg, h, mul_zero]
      simp [h1] at hq_nd
    have hdeg : f.natDegree + g.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hq_nd]
    have hcoeff1 : q.coeff 1 = X (0 : Fin 3) := by
      rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero]
    have hcoeff0 : q.coeff 0 = -(X (1 : Fin 3) * (X (1 : Fin 3) ^ 2 - X (2 : Fin 3) ^ 2)) := by
      rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        Polynomial.coeff_C_zero, zero_sub]
    have hprim : ∀ c : MvPolynomial (Fin 3) ℂ, c ∣ q.coeff 1 → c ∣ q.coeff 0 → IsUnit c := by
      intro c hc1 hc0
      rw [hcoeff1] at hc1
      have hxnu : ¬ IsUnit (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) := fun hu => by
        rcases hu.exists_right_inv with ⟨b, hb⟩
        have h := congr_arg (MvPolynomial.eval (0 : Fin 3 → ℂ)) hb
        simp at h
      have hxprime : Prime (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) := by
        refine ⟨MvPolynomial.X_ne_zero 0, hxnu, fun a b hab => ?_⟩
        let π0 : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
          eval₂Hom MvPolynomial.C ![0, X 0, X 1]
        have hdvd_iff : ∀ u : MvPolynomial (Fin 3) ℂ, X 0 ∣ u ↔ π0 u = 0 := fun u => by
          refine ⟨fun ⟨v, hv⟩ => by rw [hv, map_mul]; simp [π0], fun hu => ?_⟩
          let ι0 : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 3) ℂ :=
            eval₂Hom MvPolynomial.C ![X 1, X 2]
          have hmod : ∀ w : MvPolynomial (Fin 3) ℂ, X 0 ∣ w - ι0 (π0 w) := fun w => by
            induction w using MvPolynomial.induction_on with
            | C _ => simp [π0, ι0]
            | add w₁ w₂ h₁ h₂ =>
              have := dvd_add h₁ h₂
              convert this using 1; simp only [map_add]; ring
            | mul_X w i hw =>
              fin_cases i
              · simp [π0, ι0]
              · convert dvd_mul_of_dvd_left hw (X 1) using 1; simp [π0, ι0, sub_mul]
              · convert dvd_mul_of_dvd_left hw (X 2) using 1; simp [π0, ι0, sub_mul]
          have h := hmod u
          rwa [hu, map_zero, sub_zero] at h
        rw [hdvd_iff, hdvd_iff]
        rw [hdvd_iff, map_mul] at hab
        exact mul_eq_zero.mp hab
      rcases hxprime.irreducible.dvd_iff.mp hc1 with hu | hassoc
      · exact hu
      · exfalso; apply hndvd
        exact hassoc.dvd.trans (dvd_neg.mp (hcoeff0 ▸ hc0))
    rcases (show f.natDegree = 0 ∨ g.natDegree = 0 by omega) with hfd | hgd
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hfd] at hfg ⊢
      have hc1 : f.coeff 0 ∣ q.coeff 1 := ⟨g.coeff 1, by rw [hfg, Polynomial.coeff_C_mul]⟩
      have hc0 : f.coeff 0 ∣ q.coeff 0 := ⟨g.coeff 0, by rw [hfg, Polynomial.coeff_C_mul]⟩
      exact (hprim _ hc1 hc0).map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd, mul_comm] at hfg
      rw [Polynomial.eq_C_of_natDegree_eq_zero hgd]
      have hc1 : g.coeff 0 ∣ q.coeff 1 := ⟨f.coeff 1, by rw [hfg, Polynomial.coeff_C_mul]⟩
      have hc0 : g.coeff 0 ∣ q.coeff 0 := ⟨f.coeff 0, by rw [hfg, Polynomial.coeff_C_mul]⟩
      exact (hprim _ hc1 hc0).map Polynomial.C
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hq_irr
instance instIsDomainRBase : IsDomain RB1 :=
  have _ : cA22.IsPrime := cA24
  Ideal.Quotient.isDomain cA22
instance instAlgebraCRBase : Algebra ℂ RB1 := Ideal.Quotient.algebra ℂ
lemma rBh :
    HasInjectiveDimensionLE (ModuleCat.of RB1 RB1) 3 := by
  have hS : HasInjectiveDimensionLE (ModuleCat.of P4 P4) 4 :=
    HasInjectiveDimensionLT.mk (fun i hi Z e => by
      have _ : HasProjectiveDimensionLT Z 5 := gpD 4 Z
      exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e 5 hi)
  exact hhI P4
    (fun s hs => (mul_eq_zero.mp hs).resolve_left cA23) hS
def eOR : RB1 →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ cA22 (aeval (0 : Fin 4 → ℂ)) (by
    intro p hp
    rw [cA22, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨g, rfl⟩
    simp [cA21])
def oIR : Ideal RB1 := RingHom.ker eOR.toRingHom
lemma eOR2 : Function.Surjective eOR := fun c => ⟨algebraMap ℂ RB1 c, eOR.commutes c⟩
instance originIdealR_isMaximal : oIR.IsMaximal := Ideal.Quotient.maximal_of_isField oIR
    ((RingHom.quotientKerEquivOfSurjective (f := eOR.toRingHom)
      eOR2).toMulEquiv.isField (Field.toIsField ℂ))
instance originIdealR_isPrime : oIR.IsPrime := originIdealR_isMaximal.isPrime
lemma oIR1 :
    oIR = Ideal.span ({rU, rV, rZ, rW} : Set RB1) := by
  refine le_antisymm ?_ ?_
  · intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hq0 : MvPolynomial.eval (0 : Fin 4 → ℂ) p = 0 := hq
    have hpoly : ∀ g : P4, g - MvPolynomial.C (MvPolynomial.eval (0 : Fin 4 → ℂ) g) ∈
          Ideal.span ({X 0, X 1, X 2, X 3} : Set P4) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb =>
        have h := Ideal.add_mem _ ha hb
        convert h using 1; simp only [map_add]; ring
      | mul_X a i _ =>
        rw [map_mul, eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
        refine Ideal.mul_mem_left _ a (Ideal.subset_span ?_)
        fin_cases i <;> simp
    have hp := hpoly p
    rw [hq0, map_zero, sub_zero] at hp
    have hmap := Ideal.mem_map_of_mem mkR hp
    rw [Ideal.map_span] at hmap
    have hset : mkR '' ({X 0, X 1, X 2, X 3} : Set P4) = ({rU, rV, rZ, rW} : Set RB1) := by
      ext t; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [rU, rV, rZ, rW]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨X 0, Or.inl rfl, rfl⟩
        · exact ⟨X 1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨X 2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨X 3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    rwa [hset] at hmap
  · rw [Ideal.span_le]
    rintro t (rfl | rfl | rfl | rfl) <;>
      change eOR _ = 0 <;>
      simp [rU, rV, rZ, rW, mkR, eOR]
abbrev XS : Scheme.{0} := Spec (.of RB1)
abbrev pXM : XS ⟶ Spec (.of ℂ) := Spec.map (ofHom (algebraMap ℂ RB1))
def x0Pt : PrimeSpectrum RB1 := ⟨oIR, originIdealR_isPrime⟩
lemma rKD2 :
    ringKrullDim (AtPrime oIR) = 3 := by
  let P0 : Ideal RB1 := ⊥
  let P1 : Ideal RB1 := Ideal.span ({rU, rZ} : Set RB1)
  let P2 : Ideal RB1 := Ideal.span ({rU, rZ, rW} : Set RB1)
  let P3 : Ideal RB1 := oIR
  have hP0 : P0.IsPrime := Ideal.isPrime_bot
  let φ1 : RB1 →+* MvPolynomial (Fin 2) ℂ := Ideal.Quotient.lift cA22
      (eval₂Hom MvPolynomial.C ![0, X 0, 0, X 1]) (by
        intro p hp
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp [cA21])
  have hφ1_surj : Function.Surjective φ1 := by
    intro q
    refine ⟨mkR (eval₂Hom MvPolynomial.C ![X 1, X 3] q), ?_⟩
    induction q using MvPolynomial.induction_on with
    | C c => simp [φ1, mkR]
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | mul_X a i ha =>
      simp only [map_mul] at ha ⊢
      rw [ha]
      fin_cases i <;> simp [φ1, mkR]
  have hP1_eq : P1 = RingHom.ker φ1 := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro t (rfl | rfl) <;> change φ1 _ = 0 <;> simp [φ1, rU, rZ, mkR]
    · intro q hq
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      let lift1 : MvPolynomial (Fin 2) ℂ →+* P4 := eval₂Hom MvPolynomial.C ![X 1, X 3]
      have hmod : ∀ g : P4, g - lift1 (eval₂Hom MvPolynomial.C ![0, X 0, 0, X 1] g) ∈
            Ideal.span ({X 0, X 2} : Set P4) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [lift1]
        | add a b ha hb =>
          have := Ideal.add_mem _ ha hb
          convert this using 1; simp only [map_add]; ring
        | mul_X a i ha =>
          fin_cases i
          · simp [lift1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
          · have hmul := Ideal.mul_mem_right (X (1 : Fin 4)) _ ha
            convert hmul using 1; simp [lift1, sub_mul]
          · simp [lift1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
          · have hmul := Ideal.mul_mem_right (X (3 : Fin 4)) _ ha
            convert hmul using 1; simp [lift1, sub_mul]
      have h0 : (eval₂Hom MvPolynomial.C
          ![(0 : MvPolynomial (Fin 2) ℂ), X 0, 0, X 1]) p = 0 := hq
      have hp := hmod p
      rw [h0, map_zero, sub_zero] at hp
      have hm := Ideal.mem_map_of_mem mkR hp
      rw [Ideal.map_span] at hm
      have hset : mkR '' ({X 0, X 2} : Set P4) = ({rU, rZ} : Set RB1) := by
        ext t; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, rU, rZ, mkR]
        constructor
        · rintro ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl) <;> [exact ⟨X 0, Or.inl rfl, rfl⟩; exact ⟨X 2, Or.inr rfl, rfl⟩]
      rwa [hset] at hm
  have hP1 : P1.IsPrime := by
    rw [hP1_eq]
    exact RingHom.ker_isPrime φ1
  let φ2 : RB1 →+* Polynomial ℂ := Ideal.Quotient.lift cA22
      (eval₂Hom Polynomial.C ![0, Polynomial.X, 0, 0]) (by
        intro p hp
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp [cA21])
  have hP2_eq : P2 = RingHom.ker φ2 := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro t (rfl | rfl | rfl) <;> change φ2 _ = 0 <;> simp [φ2, rU, rZ, rW, mkR]
    · intro q hq
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      let lift2 : Polynomial ℂ →+* P4 := Polynomial.eval₂RingHom MvPolynomial.C (X 1)
      have hmod : ∀ g : P4, g - lift2 (eval₂Hom Polynomial.C ![0, Polynomial.X, 0, 0] g) ∈
            Ideal.span ({X 0, X 2, X 3} : Set P4) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c => simp [lift2]
        | add a b ha hb =>
          have := Ideal.add_mem _ ha hb
          convert this using 1; simp only [map_add]; ring
        | mul_X a i ha =>
          fin_cases i
          · simp [lift2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
          · have hmul := Ideal.mul_mem_right (X (1 : Fin 4)) _ ha
            convert hmul using 1; simp [lift2, sub_mul]
          · simp [lift2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
          · simp [lift2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
      have h0 : eval₂Hom Polynomial.C ![0, Polynomial.X, 0, 0] p = 0 :=
        show φ2 (mkR p) = 0 from hq
      have hp := hmod p
      rw [h0, map_zero, sub_zero] at hp
      have hm := Ideal.mem_map_of_mem mkR hp
      rw [Ideal.map_span] at hm
      have hset : mkR '' ({X 0, X 2, X 3} : Set P4) = ({rU, rZ, rW} : Set RB1) := by
        ext t; constructor
        · rintro ⟨_, rfl | rfl | rfl, rfl⟩ <;> simp [rU, rZ, rW]
        · rintro (rfl | rfl | rfl)
          · exact ⟨X 0, Or.inl rfl, rfl⟩
          · exact ⟨X 2, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨X 3, Or.inr (Or.inr rfl), rfl⟩
      rwa [hset] at hm
  have hP2 : P2.IsPrime := by rw [hP2_eq]; exact RingHom.ker_isPrime φ2
  have hP3 : P3.IsPrime := originIdealR_isPrime
  have h01 : P0 < P1 := lt_of_le_of_ne bot_le (fun h => by
    have hu : rU ∈ P1 := Ideal.subset_span (Or.inl rfl)
    rw [← h, Ideal.mem_bot] at hu
    let evU : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 0, 0, 0]) (by
      intro p hp; obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
    have h1 : evU rU = 1 := by simp [evU, rU, mkR]
    rw [hu, map_zero] at h1
    exact zero_ne_one h1)
  have h12 : P1 < P2 := lt_of_le_of_ne
    (Ideal.span_mono (by intro t ht; rcases ht with rfl | rfl <;> simp))
    (fun h => by
      have hw : rW ∈ P1 := h ▸ Ideal.subset_span (Or.inr (Or.inr rfl))
      rw [hP1_eq, RingHom.mem_ker] at hw
      have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) = 0 := by
        change (eval₂Hom MvPolynomial.C ![0, X 0, 0, X 1]) (X 3) = 0 at hw
        simp at hw
      exact MvPolynomial.X_ne_zero 1 hx1)
  have h23 : P2 < P3 := lt_of_le_of_ne
    (by
      change P2 ≤ oIR
      rw [oIR1]
      exact Ideal.span_mono (by rintro t (rfl | rfl | rfl) <;> simp))
    (fun h => by
      have hv : rV ∈ P2 := by
        rw [h]; change rV ∈ oIR; rw [oIR1]
        exact Ideal.subset_span (Or.inr (Or.inl rfl))
      rw [hP2_eq, RingHom.mem_ker] at hv
      have hxv : (Polynomial.X : Polynomial ℂ) = 0 := by
        change (eval₂Hom Polynomial.C ![0, Polynomial.X, 0, 0]) (X 1) = 0 at hv
        simp at hv
      exact Polynomial.X_ne_zero hxv)
  let mapP : {I : Ideal RB1 // I ≤ P3 ∧ I.IsPrime} → PrimeSpectrum (AtPrime P3) :=
    fun I => ⟨Ideal.map (algebraMap RB1 (AtPrime P3)) I.1,
      IsLocalization.isPrime_of_isPrime_disjoint P3.primeCompl _ I.1 I.2.2
        (Set.disjoint_left.mpr (fun _ hs hi => hs (I.2.1 hi)))⟩
  have hmap_lt : ∀ {A B : {I : Ideal RB1 // I ≤ P3 ∧ I.IsPrime}}, A.1 < B.1 →
      mapP A < mapP B := fun {A B} hlt => by
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) (fun heq => hlt.ne ?_)
    have hA : (mapP A).1.under RB1 = A.1 :=
      IsLocalization.under_map_of_isPrime_disjoint P3.primeCompl _ A.2.2
        (Set.disjoint_left.mpr (fun _ hs hi => hs (A.2.1 hi)))
    have hB : (mapP B).1.under RB1 = B.1 :=
      IsLocalization.under_map_of_isPrime_disjoint P3.primeCompl _ B.2.2
        (Set.disjoint_left.mpr (fun _ hs hi => hs (B.2.1 hi)))
    have hcongr : (mapP A).1 = (mapP B).1 := congr_arg asIdeal heq
    rw [← hA, ← hB, hcongr]
  let Q0 := mapP ⟨P0, bot_le, hP0⟩
  let Q1 := mapP ⟨P1, (h12.trans h23).le, hP1⟩
  let Q2 := mapP ⟨P2, h23.le, hP2⟩
  let Q3 := mapP ⟨P3, le_rfl, hP3⟩
  have hge3 : (3 : WithBot ℕ∞) ≤ ringKrullDim (AtPrime P3) := by
    let s : LTSeries (PrimeSpectrum (AtPrime P3)) :=
      { length := 3
        toFun := ![Q0, Q1, Q2, Q3]
        step := fun i => by
          fin_cases i
          · exact hmap_lt (A := ⟨P0, bot_le, hP0⟩) (B := ⟨P1, (h12.trans h23).le, hP1⟩) h01
          · exact hmap_lt (A := ⟨P1, (h12.trans h23).le, hP1⟩) (B := ⟨P2, h23.le, hP2⟩) h12
          · exact hmap_lt (A := ⟨P2, h23.le, hP2⟩) (B := ⟨P3, le_rfl, hP3⟩) h23 }
    exact le_iSup (fun t : LTSeries (PrimeSpectrum (AtPrime P3)) => (t.length : WithBot ℕ∞)) s
  have hle_R : ringKrullDim (AtPrime P3) ≤ ringKrullDim RB1 := by
    refine iSup_le (fun t => ?_)
    let tR : LTSeries (PrimeSpectrum RB1) :=
      { length := t.length
        toFun := fun j => ⟨(t.toFun j).asIdeal.comap (algebraMap RB1 _),
          (t.toFun j).isPrime.comap _⟩
        step := fun j => by
          have hj : (t.toFun j.castSucc).asIdeal < (t.toFun j.succ).asIdeal := t.step j
          refine lt_of_le_of_ne (Ideal.comap_mono hj.le) (fun heq => hj.ne ?_)
          rw [← IsLocalization.map_under P3.primeCompl (AtPrime P3)
                (t.toFun j.castSucc).asIdeal,
              ← IsLocalization.map_under P3.primeCompl (AtPrime P3)
                (t.toFun j.succ).asIdeal]
          exact congr_arg (Ideal.map (algebraMap RB1 (AtPrime P3))) heq }
    exact le_iSup (fun u : LTSeries (PrimeSpectrum RB1) => (u.length : WithBot ℕ∞)) tR
  have hdim_poly4 : ringKrullDim P4 = 4 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
    rfl
  have hR_succ : ringKrullDim RB1 + 1 ≤ ringKrullDim P4 :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero cA23)
  have hle3 : ringKrullDim RB1 ≤ 3 := by
    rw [hdim_poly4] at hR_succ
    rcases h : ringKrullDim RB1 with _ | d
    · exact bot_le
    · rw [h] at hR_succ
      cases d with
      | top =>
        change (⊤ : WithBot ℕ∞) ≤ (4 : WithBot ℕ∞) at hR_succ
        exact absurd (top_le_iff.mp hR_succ) (by intro hc; cases hc)
      | coe k =>
        have h4 : ((k + 1 : ℕ) : ℕ∞) ≤ ((4 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hR_succ
        have hk : k + 1 ≤ 4 := ENat.natCast_le_natCast.mp h4
        have hk3 : k ≤ 3 := by omega
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk3)
  exact le_antisymm (hle_R.trans hle3) hge3
lemma esx :
    ∃ (evA : AtPrime oIR →+* ℂ)
      (dA : Fin 4 → (AtPrime oIR →+ ℂ)),
      (∀ (i : Fin 4) (a b : AtPrime oIR), dA i (a * b) = evA a * dA i b + evA b * dA i a) ∧
      (∀ c : ℂ, evA (algebraMap RB1 _ (algebraMap ℂ RB1 c)) = c) ∧
      (∀ i j : Fin 4,
        dA i (algebraMap RB1 _ (![rU, rV, rZ, rW] j)) = if i = j then 1 else 0) := by
  let A := AtPrime oIR
  have hpd_poly : ∀ i : Fin 4, MvPolynomial.eval (0 : Fin 4 → ℂ)
      (MvPolynomial.pderiv i cA21) = 0 := fun i => by
    fin_cases i <;> simp [cA21, pow_two]
  have hev_poly : MvPolynomial.eval (0 : Fin 4 → ℂ) cA21 = 0 := by simp [cA21]
  let d0 : Fin 4 → (RB1 →+ ℂ) := fun i =>
    { toFun := fun q => Quotient.liftOn' q
        (fun p => MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv i p))
        (fun a b hab => by
          obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab)
          have hsub : MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv i (a - b)) = 0 := by
            rw [hg, Derivation.leibniz]
            simp only [map_add, smul_eq_mul, map_mul, hpd_poly i, hev_poly, mul_zero, zero_mul,
              add_zero]
          exact sub_eq_zero.mp (by simpa only [map_sub] using hsub))
      map_zero' := by change MvPolynomial.eval 0 (MvPolynomial.pderiv i 0) = 0; simp
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ (fun a b => by
        change MvPolynomial.eval 0 (MvPolynomial.pderiv i (a + b)) = _; simp) }
  have hd0_mul : ∀ (i : Fin 4) (a b : RB1),
      d0 i (a * b) = eOR a * d0 i b + eOR b * d0 i a := fun i a b =>
    Quotient.inductionOn₂' a b (fun p q => by
      change MvPolynomial.eval (0 : Fin 4 → ℂ) (MvPolynomial.pderiv i (p * q)) =
        MvPolynomial.eval 0 p * MvPolynomial.eval 0 (MvPolynomial.pderiv i q) +
          MvPolynomial.eval 0 q * MvPolynomial.eval 0 (MvPolynomial.pderiv i p)
      rw [Derivation.leibniz]; simp [smul_eq_mul])
  let J2 : Ideal RB1 := oIR ^ 2
  let mk2 : RB1 →+* (RB1 ⧸ J2) := Ideal.Quotient.mk J2
  have hunit2 : ∀ s : oIR.primeCompl, IsUnit (mk2 s.1) := fun s => by
    let c : ℂ := eOR s.1
    have hc : c ≠ 0 := s.2
    let t : RB1 := algebraMap ℂ RB1 c⁻¹ * s.1 - 1
    have ht : t ∈ oIR := by
      change eOR t = 0
      simp [t, eOR.commutes, inv_mul_cancel₀ hc, c]
    have ht2 : mk2 t ^ 2 = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ht 2)
    have hprod : mk2 s.1 * (mk2 (algebraMap ℂ RB1 c⁻¹) * (1 - mk2 t)) = 1 := by
      have hcs : mk2 (algebraMap ℂ RB1 c⁻¹) * mk2 s.1 = 1 + mk2 t := by
        rw [← map_mul]; simp [t]
      calc mk2 s.1 * (mk2 (algebraMap ℂ RB1 c⁻¹) * (1 - mk2 t))
          = (mk2 (algebraMap ℂ RB1 c⁻¹) * mk2 s.1) * (1 - mk2 t) := by ring
        _ = (1 + mk2 t) * (1 - mk2 t) := by rw [hcs]
        _ = 1 - mk2 t ^ 2 := by ring
        _ = 1 := by rw [ht2, sub_zero]
    exact IsUnit.of_mul_eq_one _ hprod
  let toQ2 : A →+* (RB1 ⧸ J2) :=
    @IsLocalization.lift RB1 _ oIR.primeCompl A _ _ (RB1 ⧸ J2) _ _ mk2
      (fun y => hunit2 y)
  let evQ2 : (RB1 ⧸ J2) →+* ℂ := Ideal.Quotient.lift J2 eOR.toRingHom (fun r hr => by
    rw [show J2 = oIR * oIR from pow_two oIR] at hr
    refine Submodule.smul_induction_on hr (fun a ha b _ => ?_) (fun u v hu hv => ?_)
    · change eOR (a * b) = 0
      rw [map_mul, show eOR a = 0 from ha, zero_mul]
    · rw [map_add, hu, hv, add_zero])
  let dQ2 : Fin 4 → ((RB1 ⧸ J2) →+ ℂ) := fun i =>
    { toFun := fun q => Quotient.liftOn' q (d0 i) (fun a b hab => by
        have hmem : a - b ∈ oIR * oIR := by
          have hj : a - b ∈ J2 := (Submodule.quotientRel_def J2).mp hab
          rwa [show J2 = oIR * oIR from pow_two oIR] at hj
        have h0 : d0 i (a - b) = 0 := Submodule.smul_induction_on hmem
            (fun u hu v hv => by
              change d0 i (u * v) = 0
              rw [hd0_mul, show eOR u = 0 from hu, show eOR v = 0 from hv,
                zero_mul, zero_mul, add_zero])
            (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
        exact sub_eq_zero.mp (by rwa [← map_sub]))
      map_zero' := (d0 i).map_zero
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ (d0 i).map_add }
  have hdQ2_mul : ∀ (i : Fin 4) (q₁ q₂ : RB1 ⧸ J2),
      dQ2 i (q₁ * q₂) = evQ2 q₁ * dQ2 i q₂ + evQ2 q₂ * dQ2 i q₁ := fun i q₁ q₂ =>
    Quotient.inductionOn₂' q₁ q₂ (hd0_mul i)
  let evA : A →+* ℂ := evQ2.comp toQ2
  let dA : Fin 4 → (A →+ ℂ) := fun i => (dQ2 i).comp toQ2.toAddMonoidHom
  refine ⟨evA, dA, fun i a b => ?_, fun c => ?_, fun i j => ?_⟩
  · change dQ2 i (toQ2 (a * b)) = evQ2 (toQ2 a) * dQ2 i (toQ2 b) + evQ2 (toQ2 b) * dQ2 i (toQ2 a)
    rw [map_mul, hdQ2_mul]
  · change evQ2 (toQ2 (algebraMap RB1 A (algebraMap ℂ RB1 c))) = c
    have hl : toQ2 (algebraMap RB1 A (algebraMap ℂ RB1 c)) = mk2 (algebraMap ℂ RB1 c) :=
      IsLocalization.lift_eq _ _
    rw [hl]; exact eOR.commutes c
  · let gen : Fin 4 → RB1 := ![rU, rV, rZ, rW]
    have hl : toQ2 (algebraMap RB1 A (gen j)) = mk2 (gen j) := IsLocalization.lift_eq _ _
    change dQ2 i (toQ2 (algebraMap RB1 A (gen j))) = _
    rw [hl]
    have hX : ∀ (a b : Fin 4),
        dQ2 a (mk2 (mkR (X b : P4))) = if a = b then 1 else 0 := fun a b => by
      change (MvPolynomial.eval (0 : Fin 4 → ℂ)) (pderiv a (X b : P4)) = _
      rw [pderiv_X]; split_ifs with h <;> simp [h, eq_comm]
    fin_cases j
    · exact hX i 0
    · exact hX i 1
    · exact hX i 2
    · exact hX i 3
lemma flf {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (evA : A →+* ℂ) (dA : Fin 4 → (A →+ ℂ))
    (hdA_mul : ∀ (i : Fin 4) (a b : A), dA i (a * b) = evA a * dA i b + evA b * dA i a)
    (hevA_surj : Function.Surjective evA)
    (gA : Fin 4 → A) (hgA : ∀ j, gA j ∈ IsLocalRing.maximalIdeal A)
    (hkron : ∀ i j : Fin 4, dA i (gA j) = if i = j then 1 else 0) :
    4 ≤ Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
  let mA : Ideal A := IsLocalRing.maximalIdeal A
  have hevA_ker : RingHom.ker evA = mA :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_def.mpr ⟨fun htop =>
      one_ne_zero (by have h1 : evA 1 = 0 := (Ideal.eq_top_iff_one _).mp htop; rwa [map_one] at h1),
      fun J hlt => Ideal.eq_top_of_isUnit_mem J (by
        obtain ⟨a, haJ, hna⟩ := SetLike.exists_of_lt hlt
        obtain ⟨b, hb⟩ := hevA_surj (evA a)⁻¹
        have hd : 1 - b * a ∈ RingHom.ker evA := by
          change evA (1 - b * a) = 0
          rw [map_sub, map_one, map_mul, hb, inv_mul_cancel₀ hna, sub_self]
        simpa using J.add_mem (hlt.le hd) (J.mul_mem_left b haJ)) isUnit_one⟩)
  have hevA_mA : ∀ a : A, a ∈ mA → evA a = 0 := fun a ha => by
    rw [← hevA_ker] at ha; exact ha
  let resToCHom : IsLocalRing.ResidueField A →+* ℂ := Ideal.Quotient.lift mA evA hevA_mA
  let resToC : IsLocalRing.ResidueField A ≃+* ℂ := RingEquiv.ofBijective resToCHom
      ⟨fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ (fun a b (hab : evA a = evA b) =>
        Ideal.Quotient.eq.mpr (show a - b ∈ mA by
          rw [← hevA_ker]; change evA (a - b) = 0; rw [map_sub, sub_eq_zero]; exact hab)),
       fun c => let ⟨a, ha⟩ := hevA_surj c; ⟨Ideal.Quotient.mk mA a, ha⟩⟩
  have hkill : ∀ (i : Fin 4) (z : mA), z ∈ mA • (⊤ : Submodule A mA) → dA i z.1 = 0 :=
    fun i z hz => Submodule.smul_induction_on hz
      (fun a ha w _ => by
        change dA i (a * w.1) = 0
        rw [hdA_mul, hevA_mA a ha, hevA_mA w.1 w.2, zero_mul, zero_mul, add_zero])
      (fun u v hu hv => by change dA i (u.1 + v.1) = 0; rw [map_add, hu, hv, add_zero])
  let cotMap : IsLocalRing.CotangentSpace A →ₗ[IsLocalRing.ResidueField A]
      (Fin 4 → IsLocalRing.ResidueField A) :=
    { toFun := fun q i => Quotient.liftOn' q (fun x : mA => resToC.symm (dA i x.1))
        (fun x y hxy => congr_arg resToC.symm (sub_eq_zero.mp (by
          rw [← map_sub]; exact hkill i (x - y) ((Submodule.quotientRel_def _).mp hxy))))
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ (fun x y => funext (fun i => by
        change resToC.symm (dA i (x.1 + y.1)) = resToC.symm (dA i x.1) + resToC.symm (dA i y.1)
        rw [map_add, map_add]))
      map_smul' := fun c q => Quotient.inductionOn' c (fun a =>
        Quotient.inductionOn' q (fun x => funext (fun i => resToC.injective (by
          have hw0 : evA x.1 = 0 := hevA_mA x.1 x.2
          let cR : IsLocalRing.ResidueField A := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a
          change resToC (resToC.symm (dA i (a * x.1))) = resToC (cR * resToC.symm (dA i x.1))
          rw [RingEquiv.apply_symm_apply, resToC.map_mul, RingEquiv.apply_symm_apply,
            hdA_mul, hw0, zero_mul, add_zero]; rfl)))) }
  have hsurj : Function.Surjective cotMap := fun v =>
    ⟨∑ j : Fin 4, v j • Ideal.toCotangent mA ⟨gA j, hgA j⟩, funext (fun i => by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hv : ∀ j : Fin 4, cotMap (Ideal.toCotangent mA ⟨gA j, hgA j⟩) i =
          if i = j then 1 else 0 := fun j => by
        change resToC.symm (dA i (gA j)) = _; rw [hkron i j]; split_ifs <;> simp
      simp_rw [hv, mul_ite, mul_one, mul_zero]; simp)⟩
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hsurj
lemma niR :
    ¬ IsRegularLocalRing (AtPrime oIR) := by
  intro hreg
  let A := AtPrime oIR
  obtain ⟨evA, dA, hdA_mul, hevA_c, hkron⟩ := esx
  have hge4 : 4 ≤ Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) :=
    flf evA dA hdA_mul
      (fun c => ⟨algebraMap RB1 A (algebraMap ℂ RB1 c), hevA_c c⟩)
      (fun j => algebraMap RB1 A (![rU, rV, rZ, rW] j))
      (fun j => by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        refine Ideal.mem_map_of_mem _ ?_
        rw [oIR1]
        fin_cases j
        · exact Ideal.subset_span (Or.inl rfl)
        · exact Ideal.subset_span (Or.inr (Or.inl rfl))
        · exact Ideal.subset_span (Or.inr (Or.inr (Or.inl rfl)))
        · exact Ideal.subset_span (Or.inr (Or.inr (Or.inr rfl))))
      hkron
  have hreg_eq : (Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) :
      WithBot ℕ∞) = ringKrullDim A :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp hreg
  rw [rKD2] at hreg_eq
  have h3 : Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) = 3 :=
    ENat.natCast_inj.mp (WithBot.coe_inj.mp hreg_eq)
  omega
lemma iRL {B : Type} [CommRing B] [IsDomain B]
    [IsRegularLocalRing B] {f : B} (hf0 : f ≠ 0) (hfm : f ∈ IsLocalRing.maximalIdeal B)
    (hfn : f ∉ IsLocalRing.maximalIdeal B ^ 2) :
    IsRegularLocalRing (B ⧸ Ideal.span ({f} : Set B)) := by
  set m := IsLocalRing.maximalIdeal B
  set I := Ideal.span ({f} : Set B)
  set Q := B ⧸ I
  have hlt : I < ⊤ := lt_of_le_of_ne le_top (fun h =>
    (IsLocalRing.notMem_maximalIdeal.mpr (Ideal.span_singleton_eq_top.mp h)) hfm)
  have _ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hlt.ne
  have _ : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  set mQ := IsLocalRing.maximalIdeal Q
  have hmQ : Ideal.comap (Ideal.Quotient.mk I) mQ = m := by
    have _ : (Ideal.comap (Ideal.Quotient.mk I) mQ).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    exact IsLocalRing.eq_maximalIdeal inferInstance
  have _ : IsLocalHom (Ideal.Quotient.mk I) := ⟨fun b hb => by
      by_contra hnb
      have hbm : b ∈ m := by
        by_contra hnm; exact hnb (IsLocalRing.notMem_maximalIdeal.mp hnm)
      rw [← hmQ, Ideal.mem_comap] at hbm
      exact (IsLocalRing.notMem_maximalIdeal.mpr hb) hbm⟩
  let kB := IsLocalRing.ResidueField B
  let kQ := IsLocalRing.ResidueField Q
  let resHom : kB →+* kQ := IsLocalRing.ResidueField.map (Ideal.Quotient.mk I)
  have hres_bij : Function.Bijective resHom := by
    refine ⟨RingHom.injective resHom, fun q => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨IsLocalRing.residue B b, rfl⟩
  let resEq : kB ≃+* kQ := RingEquiv.ofBijective resHom hres_bij
  let cotPush : IsLocalRing.CotangentSpace B →+ IsLocalRing.CotangentSpace Q :=
    Ideal.mapCotangent m mQ (Ideal.Quotient.mkₐ B I) (fun x hx => by
      change Ideal.Quotient.mk I x ∈ mQ
      rw [← Ideal.mem_comap, hmQ]; exact hx)
  let _ : Module kB (IsLocalRing.CotangentSpace Q) := Module.compHom _ resHom
  let cotLin : IsLocalRing.CotangentSpace B →ₗ[kB] IsLocalRing.CotangentSpace Q :=
    { toAddHom := cotPush
      map_smul' := fun c q => Quotient.inductionOn' c (fun b =>
        Quotient.inductionOn' q (fun x => by
          have hl : cotPush (IsLocalRing.residue B b • Ideal.toCotangent m x) =
              Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I (b * x.1), by
                rw [← Ideal.mem_comap, hmQ]; exact m.mul_mem_left b x.2⟩ := rfl
          have hr : (IsLocalRing.residue Q (Ideal.Quotient.mk I b)) •
              Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I x.1, by
                rw [← Ideal.mem_comap, hmQ]; exact x.2⟩ =
              Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I b * Ideal.Quotient.mk I x.1,
                mQ.mul_mem_left _ (by rw [← Ideal.mem_comap, hmQ]; exact x.2)⟩ := rfl
          change cotPush (IsLocalRing.residue B b • Ideal.toCotangent m x) =
            (IsLocalRing.residue Q (Ideal.Quotient.mk I b)) •
              Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I x.1, _⟩
          rw [hl, hr]
          exact congr_arg (Ideal.toCotangent mQ) (Subtype.ext (map_mul _ b x.1)))) }
  have hcot_surj : Function.Surjective cotLin := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective mQ q
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y.1
    have hbm : b ∈ m := by rw [← hmQ, Ideal.mem_comap, hb]; exact y.2
    refine ⟨Ideal.toCotangent m ⟨b, hbm⟩, ?_⟩
    change Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I b, _⟩ = Ideal.toCotangent mQ y
    congr 1
    exact Subtype.ext hb
  let vf : IsLocalRing.CotangentSpace B := Ideal.toCotangent m ⟨f, hfm⟩
  have hvf_ne : vf ≠ 0 := by
    intro h0
    rw [Ideal.toCotangent_eq_zero] at h0
    exact hfn h0
  have hvf_ker : vf ∈ LinearMap.ker cotLin := by
    change Ideal.toCotangent mQ ⟨Ideal.Quotient.mk I f, _⟩ = 0
    have hz : Ideal.Quotient.mk I f = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hsub : (⟨Ideal.Quotient.mk I f, by rw [hz]; exact mQ.zero_mem⟩ : mQ) = 0 :=
      Subtype.ext hz
    simp [hsub]
  have hfin_eq : Module.finrank kB (IsLocalRing.CotangentSpace Q) =
      Module.finrank kQ (IsLocalRing.CotangentSpace Q) := by
    let bQ := Module.finBasis kQ (IsLocalRing.CotangentSpace Q)
    have hli : LinearIndependent kB (fun i => bQ i) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hQ : ∑ i, resEq (g i) • bQ i = 0 := hg
      have hall := Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun i => resEq (g i)) hQ
      exact fun i => resEq.injective (by rw [hall i, map_zero])
    have hsp : ⊤ ≤ Submodule.span kB (Set.range (fun i => bQ i)) := by
      intro v _
      have hv : v = ∑ i, (bQ.repr v i) • bQ i := (bQ.sum_repr v).symm
      rw [hv]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      have hsm : (bQ.repr v i) • bQ i = (resEq.symm (bQ.repr v i) : kB) • bQ i := by
        change (bQ.repr v i) • bQ i = resEq (resEq.symm (bQ.repr v i)) • bQ i
        rw [resEq.apply_symm_apply]
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bB : Module.Basis (Fin (Module.finrank kQ (IsLocalRing.CotangentSpace Q))) kB
        (IsLocalRing.CotangentSpace Q) := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis bB, Fintype.card_fin]
  have hfin_lt : Module.finrank kQ (IsLocalRing.CotangentSpace Q) + 1 ≤
      Module.finrank kB (IsLocalRing.CotangentSpace B) := by
    rw [← hfin_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker cotLin
    rw [LinearMap.range_eq_top.mpr hcot_surj, finrank_top] at hrn
    have hker_pos : 1 ≤ Module.finrank kB (LinearMap.ker cotLin) :=
      Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨vf, hvf_ker⟩,
        fun h => hvf_ne (congr_arg Subtype.val h)⟩)
    omega
  set dB := Module.finrank kB (IsLocalRing.CotangentSpace B)
  set dQ := Module.finrank kQ (IsLocalRing.CotangentSpace Q)
  have hregB : (dB : WithBot ℕ∞) = ringKrullDim B :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance
  have hdim_eq : ringKrullDim Q + 1 = ringKrullDim B :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hf0) (fun hu => (IsLocalRing.notMem_maximalIdeal.mpr hu) hfm)
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Q ?_
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  have h1 : (dB : WithBot ℕ∞) = ringKrullDim Q + 1 := hregB.trans hdim_eq.symm
  have h2 : ((dQ + 1 : ℕ) : WithBot ℕ∞) ≤ (dB : WithBot ℕ∞) := by exact_mod_cast hfin_lt
  have h3 : ((dQ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim Q + 1 := h2.trans h1.le
  rcases hq : ringKrullDim Q with _ | r
  · rw [hq] at h3
    exact absurd h3 (not_le_of_gt (WithBot.bot_lt_coe _))
  · cases r with
    | top => exact le_top
    | coe k =>
      rw [hq] at h3
      have h3' : ((dQ + 1 : ℕ) : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp h3
      have hk : dQ + 1 ≤ k + 1 := ENat.natCast_le_natCast.mp h3'
      have hk' : dQ ≤ k := by omega
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hk')
lemma iRL1 (p : PrimeSpectrum RB1) (hp : p ≠ x0Pt) :
    IsRegularLocalRing (AtPrime p.asIdeal) := by
  let P : Ideal P4 := Ideal.comap mkR p.asIdeal
  have hP_prime : P.IsPrime := p.isPrime.comap mkR
  have hcA2_mem : cA21 ∈ P := Ideal.mem_comap.mpr (by
      rw [show mkR cA21 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
      exact p.asIdeal.zero_mem)
  have hjac : ∃ i : Fin 4, MvPolynomial.pderiv i cA21 ∉ P := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have hv : (X 1 : P4) ∈ P := by simpa [cA21] using h0
    have hu : (X 0 : P4) ∈ P := by simpa [cA21] using h1
    have hzw : (2 : P4) * X 2 * X 3 ∈ P := by
      convert h3 using 1
      simp [cA21, pow_two, Derivation.leibniz]
      ring
    have h2z : -(3 : P4) * X 2 ^ 2 + X 3 ^ 2 ∈ P := by
      convert h2 using 1
      simp [cA21, pow_two, Derivation.leibniz]
      ring
    have h2_nmem : (2 : P4) ∉ P := fun h => hP_prime.ne_top (P.eq_top_of_isUnit_mem h (by
        rw [show (2 : P4) = MvPolynomial.C (2 : ℂ) from map_ofNat MvPolynomial.C 2]
        exact (IsUnit.mk0 (2 : ℂ) (by norm_num)).map MvPolynomial.C))
    have h3_nmem : -(3 : P4) ∉ P := fun h => hP_prime.ne_top (P.eq_top_of_isUnit_mem h (by
        have h3c : (-(3 : P4)) = MvPolynomial.C (-3 : ℂ) := by
          rw [map_neg, map_ofNat]
        rw [h3c]
        exact (IsUnit.mk0 (-3 : ℂ) (by norm_num)).map MvPolynomial.C))
    have hzx3 : X 2 ∈ P ∧ X 3 ∈ P := by
      rcases hP_prime.mem_or_mem hzw with h2x | hx3
      · have hx2 : X 2 ∈ P := (hP_prime.mem_or_mem h2x).resolve_left h2_nmem
        have hx3sq : X 3 ^ 2 ∈ P := by
          have := P.sub_mem h2z (P.mul_mem_left (-(3 : P4))
            (P.pow_mem_of_mem hx2 2 (by omega)))
          simpa using this
        exact ⟨hx2, hP_prime.mem_of_pow_mem 2 hx3sq⟩
      · have hx2sq : -(3 : P4) * X 2 ^ 2 ∈ P := by
          have := P.sub_mem h2z (P.pow_mem_of_mem hx3 2 (by omega))
          simpa using this
        have hx2 : X 2 ∈ P :=
          hP_prime.mem_of_pow_mem 2 ((hP_prime.mem_or_mem hx2sq).resolve_left h3_nmem)
        exact ⟨hx2, hx3⟩
    have horig_le : oIR ≤ p.asIdeal := by
      rw [oIR1, Ideal.span_le]
      rintro t (rfl | rfl | rfl | rfl)
      · exact hu
      · exact hv
      · exact hzx3.1
      · exact hzx3.2
    have heq : oIR = p.asIdeal := originIdealR_isMaximal.eq_of_le p.isPrime.ne_top horig_le
    exact hp (PrimeSpectrum.ext heq.symm)
  rcases hjac with ⟨i, hi⟩
  set B := AtPrime P
  have _ : IsRegularLocalRing B := (isRegularRing_iff.mp (inferInstance : IsRegularRing P4)) P
  set fB : B := algebraMap P4 B cA21
  have hfB0 : fB ≠ 0 := fun h =>
    cA23 ((IsLocalization.map_eq_zero_iff P.primeCompl B cA21).mp h |> fun ⟨t, ht⟩ =>
      (mul_eq_zero.mp ht).resolve_left (fun ht0 => t.2 (ht0 ▸ P.zero_mem)))
  have hfBm : fB ∈ IsLocalRing.maximalIdeal B := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hcA2_mem
  have hfBnsq : fB ∉ IsLocalRing.maximalIdeal B ^ 2 := by
    intro hsq
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hsq
    have hex_sq := (IsLocalization.mem_map_algebraMap_iff P.primeCompl B).mp hsq
    let q : P4 := hex_sq.choose.1.1
    have hq : q ∈ P ^ 2 := hex_sq.choose.1.2
    let s : P.primeCompl := hex_sq.choose.2
    have hqs : algebraMap P4 B (s.1 * cA21) = algebraMap P4 B q := by
      have hsp : fB * algebraMap P4 B s.1 = algebraMap P4 B q := hex_sq.choose_spec
      rw [map_mul, mul_comm]; exact hsp
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl B).mp hqs
    have hsc : t.1 * s.1 * cA21 ∈ P ^ 2 := by
      have ht' : t.1 * s.1 * cA21 = t.1 * q := by linear_combination ht
      rw [ht']
      exact Ideal.mul_mem_left _ t.1 hq
    have hpderiv_sq : ∀ g ∈ P ^ 2, MvPolynomial.pderiv i g ∈ P := by
      intro g hg
      rw [pow_two] at hg
      refine Submodule.smul_induction_on hg (fun a ha b hb => ?_) (fun u v hu hv => ?_)
      · change MvPolynomial.pderiv i (a * b) ∈ P
        rw [Derivation.leibniz]
        exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ hb)
      · rw [map_add]; exact P.add_mem hu hv
    have hd := hpderiv_sq _ hsc
    rw [Derivation.leibniz] at hd
    have hterm2 : cA21 • MvPolynomial.pderiv i (t.1 * s.1) ∈ P := P.mul_mem_right _ hcA2_mem
    have hterm1 : (t.1 * s.1) * MvPolynomial.pderiv i cA21 ∈ P := by
      simpa [smul_eq_mul] using P.sub_mem hd hterm2
    have hts : t.1 * s.1 ∉ P := P.primeCompl.mul_mem t.2 s.2
    exact hi ((hP_prime.mem_or_mem hterm1).resolve_left hts)
  have _ : IsRegularLocalRing (B ⧸ Ideal.span ({fB} : Set B)) := iRL hfB0 hfBm hfBnsq
  have _ : p.asIdeal.IsPrime := p.isPrime
  let toLoc : B →+* AtPrime p.asIdeal :=
    IsLocalization.lift (M := P.primeCompl)
      (g := (algebraMap RB1 (AtPrime p.asIdeal)).comp mkR)
      (fun s => IsLocalization.map_units (AtPrime p.asIdeal)
        (⟨mkR s.1, s.2⟩ : p.asIdeal.primeCompl))
  have htoLoc_kill : ∀ x ∈ Ideal.span ({fB} : Set B), toLoc x = 0 := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h0 : toLoc fB = 0 := by
      change toLoc (algebraMap P4 B cA21) = 0
      rw [IsLocalization.lift_eq, rAp,
        show mkR cA21 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        map_zero]
    rw [map_mul, h0, zero_mul]
  let qToLoc : (B ⧸ Ideal.span ({fB} : Set B)) →+* AtPrime p.asIdeal :=
    Ideal.Quotient.lift (Ideal.span ({fB} : Set B)) toLoc htoLoc_kill
  let rToQ : RB1 →+* (B ⧸ Ideal.span ({fB} : Set B)) := Ideal.Quotient.lift cA22
      ((Ideal.Quotient.mk (Ideal.span ({fB} : Set B))).comp (algebraMap P4 B))
      (fun g hg => by
        obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hg
        simp only [rAp, map_mul]
        rw [show Ideal.Quotient.mk (Ideal.span ({fB} : Set B)) fB = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul])
  let locToQ : AtPrime p.asIdeal →+* (B ⧸ Ideal.span ({fB} : Set B)) :=
    @IsLocalization.lift RB1 _ p.asIdeal.primeCompl (AtPrime p.asIdeal) _ _
      (B ⧸ Ideal.span ({fB} : Set B)) _ _ rToQ (fun s => by
        rcases Ideal.Quotient.mk_surjective s.1 with ⟨g, hg_eq⟩
        have hg : g ∉ P := fun h => s.2 (hg_eq ▸ h)
        have hrg : rToQ s.1 =
            Ideal.Quotient.mk (Ideal.span ({fB} : Set B)) (algebraMap P4 B g) := by
          rw [← hg_eq]; rfl
        rw [hrg]
        exact (IsLocalization.map_units B (⟨g, hg⟩ : P.primeCompl)).map
          (Ideal.Quotient.mk (Ideal.span ({fB} : Set B))))
  have hleft : locToQ.comp qToLoc = RingHom.id _ := by
    ext x
    obtain ⟨gs, hgs⟩ := IsLocalization.mk'_surjective P.primeCompl (S := B) x
    rcases gs with ⟨g, s⟩
    rw [← hgs]
    simp only [rAp, RingHom.id_apply]
    change locToQ (toLoc (mk' B g s)) = Ideal.Quotient.mk _ (mk' B g s)
    apply (IsLocalization.map_units B s).map (Ideal.Quotient.mk (Ideal.span ({fB} : Set B)))
      |>.mul_right_injective
    have hs1 : locToQ (toLoc (algebraMap P4 B s.1)) =
        Ideal.Quotient.mk _ (algebraMap P4 B s.1) := by
      have h1 : toLoc (algebraMap P4 B s.1) = algebraMap RB1 _ (mkR s.1) :=
        IsLocalization.lift_eq _ _
      have h2 : locToQ (algebraMap RB1 _ (mkR s.1)) = rToQ (mkR s.1) := IsLocalization.lift_eq _ _
      rw [h1, h2]; rfl
    have hg1 : locToQ (toLoc (algebraMap P4 B g)) =
        Ideal.Quotient.mk _ (algebraMap P4 B g) := by
      have h1 : toLoc (algebraMap P4 B g) = algebraMap RB1 _ (mkR g) := IsLocalization.lift_eq _ _
      have h2 : locToQ (algebraMap RB1 _ (mkR g)) = rToQ (mkR g) := IsLocalization.lift_eq _ _
      rw [h1, h2]; rfl
    dsimp only
    rw [← map_mul, IsLocalization.mk'_spec', ← hs1, ← map_mul, ← map_mul,
      IsLocalization.mk'_spec', hg1]
  have hright : qToLoc.comp locToQ = RingHom.id _ := by
    ext y
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl (S :=
        AtPrime p.asIdeal) y
    rw [← hrs]
    simp only [rAp, RingHom.id_apply]
    apply (IsLocalization.map_units (AtPrime p.asIdeal) s).mul_right_injective
    dsimp only
    have hqr : ∀ u : RB1, qToLoc (rToQ u) = algebraMap RB1 _ u := fun u => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
      exact IsLocalization.lift_eq _ g
    have hls : locToQ (algebraMap RB1 _ s.1) = rToQ s.1 := IsLocalization.lift_eq _ s.1
    have hlr : locToQ (algebraMap RB1 _ r) = rToQ r := IsLocalization.lift_eq _ r
    rw [IsLocalization.mk'_spec', ← hqr s.1, ← map_mul, ← hls, ← map_mul,
      IsLocalization.mk'_spec', hlr, hqr r]
  let eqv : (B ⧸ Ideal.span ({fB} : Set B)) ≃+* AtPrime p.asIdeal :=
    RingEquiv.ofRingHom qToLoc locToQ hright hleft
  exact @IsRegularLocalRing.of_ringEquiv _ _ ‹_› _ _ eqv
lemma iGL {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (hA : IsGorensteinLocalRing A) : IsGorensteinLocalRing B := by
  rcases hA with ⟨_, _, n, hdim⟩
  refine ⟨e.isLocalRing, isNoetherianRing_of_ringEquiv A e, n, ?_⟩
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm
  let FA : ModuleCat.{0} B := eqv.functor.obj (ModuleCat.of A A)
  let linEq : (FA : Type) ≃ₗ[B] B :=
    { toFun := fun a : FA => e a
      invFun := fun b : B => (e.symm b : FA)
      map_add' := fun x y => e.map_add x y
      map_smul' := fun b (a : FA) => by
        let a0 : A := a
        have hsm : e (b • a) = e (e.symm b * a0) := rfl
        rw [hsm, map_mul, e.apply_symm_apply]; rfl
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun x => e.apply_symm_apply x }
  let isoB : FA ≅ ModuleCat.of B B := linEq.toModuleIso
  have hFA : HasInjectiveDimensionLT FA (n + 1) := hID eqv (n + 1) (ModuleCat.of A A) hdim
  exact @hasInjectiveDimensionLT_of_iso _ _ _ _ _ isoB (n + 1) hFA
theorem xSi :
    IsIsolatedGorensteinSingularity pXM (x0Pt : XS) := by
  have hft : Algebra.FiniteType ℂ RB1 := Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ ℂ cA22) Ideal.Quotient.mk_surjective
  have hstalk : ∀ p : PrimeSpectrum RB1,
      Nonempty (XS.presheaf.stalk (p : XS) ≃+* AtPrime p.asIdeal) :=
    fun p => by
      have _ : p.asIdeal.IsPrime := p.isPrime
      let _ : Algebra RB1 (XS.presheaf.stalk (p : XS)) :=
        (StructureSheaf.toStalk RB1 p).hom.toAlgebra
      have _ : IsLocalization.AtPrime (XS.presheaf.stalk (p : XS)) p.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk RB1 p
      exact ⟨(IsLocalization.algEquiv p.asIdeal.primeCompl
        (XS.presheaf.stalk (p : XS)) (AtPrime p.asIdeal)).toRingEquiv⟩
  rcases hstalk x0Pt with ⟨ex0⟩
  have hloc_dim : HasInjectiveDimensionLE
      (ModuleCat.of (AtPrime oIR) (AtPrime oIR)) 3 := by
    have _ : HasInjectiveDimensionLE (ModuleCat.of RB1 RB1) 3 := rBh
    let RM : ModuleCat.{0} RB1 := ModuleCat.of RB1 RB1
    have hL : HasInjectiveDimensionLT (RM.localizedModule oIR.primeCompl) 4 :=
      ModuleCat.localizedModule_hasInjectiveDimensionLE 3 oIR.primeCompl RM
    let LMod : ModuleCat.{0} (AtPrime oIR) := RM.localizedModule oIR.primeCompl
    have _ : IsLocalizedModule oIR.primeCompl
        (RM.localizedModuleMkLinearMap oIR.primeCompl) :=
      ModuleCat.localizedModule_isLocalizedModule RM oIR.primeCompl
    let rEq : LMod ≃ₗ[RB1] AtPrime oIR := IsLocalizedModule.linearEquiv oIR.primeCompl
        (RM.localizedModuleMkLinearMap oIR.primeCompl)
        (Algebra.linearMap RB1 (AtPrime oIR))
    have hsmul_comp : ∀ (r : RB1) (m : LMod),
        (algebraMap RB1 (AtPrime oIR) r) • m = r • m := fun r m => by
      obtain ⟨⟨x, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective oIR.primeCompl
        (RM.localizedModuleMkLinearMap oIR.primeCompl) m
      have halg : algebraMap RB1 (AtPrime oIR) r =
          mk' (AtPrime oIR) r (1 : oIR.primeCompl) :=
        (IsLocalization.mk'_one _ r).symm
      dsimp only [Function.uncurry]
      rw [halg, IsLocalizedModule.mk'_smul_mk', one_mul, ← IsLocalizedModule.mk'_smul]
    let linEq : LMod ≃ₗ[AtPrime oIR] AtPrime oIR :=
      { toFun := fun m => rEq m
        invFun := fun a => rEq.symm a
        map_add' := rEq.map_add
        map_smul' := fun a m => by
          obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective oIR.primeCompl (S := AtPrime oIR) a
          rw [← hrs]
          apply (IsLocalization.map_units (AtPrime oIR) s).mul_left_injective
          dsimp only
          have hcancel : algebraMap RB1 (AtPrime oIR) s.1 * mk' (AtPrime oIR) r s =
              algebraMap RB1 (AtPrime oIR) r :=
            IsLocalization.mk'_spec' (AtPrime oIR) r s
          have h1 : rEq (mk' (AtPrime oIR) r s • m) *
              algebraMap RB1 (AtPrime oIR) s.1 = rEq (r • m) := by
            rw [mul_comm, ← Algebra.smul_def, ← rEq.map_smul, ← hsmul_comp, ← smul_assoc,
              smul_eq_mul, hcancel, hsmul_comp]
          have h2 : (mk' (AtPrime oIR) r s * rEq m) *
              algebraMap RB1 (AtPrime oIR) s.1 = rEq (r • m) := by
            rw [mul_comm, ← mul_assoc, hcancel, ← Algebra.smul_def, rEq.map_smul]
          exact h1.trans h2.symm
        left_inv := rEq.left_inv
        right_inv := rEq.right_inv }
    exact @hasInjectiveDimensionLT_of_iso _ _ _ _ _ linEq.toModuleIso 4 hL
  have hgor0 : IsGorensteinLocalRing (AtPrime oIR) := ⟨inferInstance, inferInstance, 3, hloc_dim⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr hft
  · infer_instance
  · infer_instance
  · have _ : IsDomain Γ(XS, ⊤) := MulEquiv.isDomain RB1
        (Scheme.ΓSpecIso (.of RB1)).commRingCatIsoToRingEquiv.toMulEquiv
    exact isIntegral_of_isAffine_of_isDomain XS
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal x0Pt).mpr originIdealR_isMaximal
  · rw [ringKrullDim_eq_of_ringEquiv ex0]
    change (2 : WithBot ℕ∞) ≤ ringKrullDim (AtPrime oIR)
    rw [rKD2]
    exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega : 2 ≤ 3))
  · exact iGL ex0.symm hgor0
  · intro hreg
    have _ : IsRegularLocalRing (XS.presheaf.stalk (x0Pt : XS)) := hreg
    exact niR (IsRegularLocalRing.of_ringEquiv ex0)
  · intro p hp
    let p' : PrimeSpectrum RB1 := p
    rcases hstalk p' with ⟨ep⟩
    have _ : p'.asIdeal.IsPrime := p'.isPrime
    have hregp : IsRegularLocalRing (AtPrime p'.asIdeal) := iRL1 p' hp
    exact @IsRegularLocalRing.of_ringEquiv _ _ hregp _ _ ep.symm
noncomputable section Resolution
open MvPolynomial
open scoped DirectSum
abbrev P31 : Type := MvPolynomial (Fin 3) ℂ
def jGen : Fin 7 → RB1
  | 0 => rU ^ 5
  | 1 => rU ^ 4 * rW
  | 2 => rU ^ 3 * rZ
  | 3 => rU ^ 2 * rZ ^ 2
  | 4 => rU * rZ ^ 3 * rY
  | 5 => rV * rZ ^ 4 * rY ^ 2
  | 6 => rZ ^ 4 * rY ^ 3
def jI : Ideal RB1 := Ideal.span (Set.range jGen)
abbrev RA1 : Type := ↥(reesAlgebra jI)
def rP (n : ℕ) : Submodule RB1 RA1 where
  carrier := {p | ∃ r : RB1, p.1 = Polynomial.monomial n r}
  add_mem' := by
    rintro _ _ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
    exact ⟨r₁ + r₂, by change _ + _ = _; rw [h₁, h₂, map_add]⟩
  zero_mem' := ⟨0, by change (0 : Polynomial RB1) = _; rw [map_zero]⟩
  smul_mem' := by
    rintro c _ ⟨r, hr⟩
    exact ⟨c * r, by change c • _ = _; rw [hr, Polynomial.smul_monomial, smul_eq_mul]⟩
lemma mrA {n : ℕ} {r : RB1} (hr : r ∈ jI ^ n) :
    Polynomial.monomial n r ∈ reesAlgebra jI := by
  rw [mem_reesAlgebra_iff]
  intro k
  rw [cMo]
  split_ifs with h
  · subst h; exact hr
  · exact (jI ^ k).zero_mem
lemma cmo (p : RA1) (n : ℕ) :
    p.1.coeff n ∈ jI ^ n :=
  p.2 n
def rM (n : ℕ) (r : RB1) (hr : r ∈ jI ^ n) : RA1 := ⟨Polynomial.monomial n r, mrA hr⟩
lemma rMm (n : ℕ) (r : RB1) (hr : r ∈ jI ^ n) :
    rM n r hr ∈ rP n :=
  ⟨r, rfl⟩
lemma rMm1 {m n : ℕ} {a b : RB1} (ha : a ∈ jI ^ m) (hb : b ∈ jI ^ n) :
    rM m a ha * rM n b hb = rM (m + n) (a * b)
        ((pow_add jI m n).symm ▸ Ideal.mul_mem_mul ha hb) := by
  apply Subtype.ext
  exact mMM m n a b
instance instGradedMonoidRees : SetLike.GradedMonoid rP where
  one_mem := ⟨1, Polynomial.C_1.symm⟩
  mul_mem := by
    rintro m n _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by
      change _ * _ = _
      rw [ha, hb, mMM]⟩
def rD : RA1 →ₐ[RB1] ⨁ n : ℕ, rP n := by
  let toF : RA1 → ⨁ n : ℕ, rP n := fun p => ∑ n ∈ p.1.support, DirectSum.of (fun k => ↥(rP k)) n
        ⟨rM n (p.1.coeff n) (cmo p n), rMm n (p.1.coeff n) (cmo p n)⟩
  have hcoe_inj : Function.Injective (DirectSum.coeAddMonoidHom rP) := by
    intro x y hxy
    refine DFinsupp.ext (fun n => Subtype.ext (Subtype.ext ?_))
    have hcoeff := congr_arg (fun q : RA1 => q.1.coeff n) hxy
    have hsum : ∀ z : ⨁ k : ℕ, rP k, (DirectSum.coeAddMonoidHom rP z).1.coeff n =
          ((z n : ↥(rP n)) : RA1).1.coeff n := fun z => by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k v =>
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hk : k = n
        · subst hk; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
          rcases v with ⟨pv, rv, hrv⟩
          change pv.1.coeff n = 0
          rw [hrv, cMo, if_neg hk]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, DirectSum.add_apply]
        change ((DirectSum.coeAddMonoidHom rP z₁).1 +
          (DirectSum.coeAddMonoidHom rP z₂).1).coeff n =
          (((z₁ n : ↥(rP n)) : RA1).1 + ((z₂ n : ↥(rP n)) : RA1).1).coeff n
        rw [Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂]
    rw [hsum x, hsum y] at hcoeff
    rcases hx : x n with ⟨px, rx, hrx⟩
    rcases hy : y n with ⟨py, ry, hry⟩
    rw [hx, hy] at hcoeff
    change px.1 = py.1
    change px.1.coeff n = py.1.coeff n at hcoeff
    rw [hrx, hry, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same] at hcoeff
    rw [hrx, hry, hcoeff]
  have hcoe_toF : ∀ p : RA1, DirectSum.coeAddMonoidHom rP (toF p) = p := fun p => by
    apply Subtype.ext
    have hs : (DirectSum.coeAddMonoidHom rP (toF p)).1 =
        ∑ n ∈ p.1.support, Polynomial.monomial n (p.1.coeff n) := by
      simp only [toF, map_sum, DirectSum.coeAddMonoidHom_of]
      exact AddSubmonoidClass.coe_finsetSum _ _
    rw [hs]; exact (Polynomial.as_sum_support p.1).symm
  have hcoe_mul : ∀ x y : ⨁ k : ℕ, rP k, DirectSum.coeAddMonoidHom rP (x * y) =
        DirectSum.coeAddMonoidHom rP x * DirectSum.coeAddMonoidHom rP y :=
    map_mul (DirectSum.coeRingHom rP)
  exact
    { toFun := toF
      map_one' := hcoe_inj (by
        rw [hcoe_toF]; exact (map_one (DirectSum.coeRingHom rP)).symm)
      map_mul' := fun p q => hcoe_inj (by rw [hcoe_toF, hcoe_mul, hcoe_toF, hcoe_toF])
      map_zero' := hcoe_inj (by rw [hcoe_toF, map_zero])
      map_add' := fun p q => hcoe_inj (by rw [hcoe_toF, map_add, hcoe_toF, hcoe_toF])
      commutes' := fun r => hcoe_inj (by
        rw [hcoe_toF]
        exact ((DirectSum.coeAlgHom rP).commutes r).symm) }
instance instGradedAlgebraRees : GradedAlgebra rP := GradedAlgebra.ofAlgHom rP rD
    (AlgHom.ext (fun p => Subtype.ext (by
      have hs : (DirectSum.coeAlgHom rP (rD p)).1 =
          ∑ n ∈ p.1.support, Polynomial.monomial n (p.1.coeff n) := by
        have h1 : DirectSum.coeAlgHom rP (rD p) =
            ∑ n ∈ p.1.support, rM n (p.1.coeff n) (cmo p n) := by
          change DirectSum.coeAlgHom rP (∑ n ∈ p.1.support, DirectSum.of (fun k => ↥(rP k)) n
              ⟨rM n (p.1.coeff n) (cmo p n), rMm _ _ _⟩) = _
          simp only [map_sum, DirectSum.coeAlgHom_of]
        rw [h1]; exact map_sum (reesAlgebra jI).toSubsemiring.subtype _ _
      exact hs.trans (Polynomial.as_sum_support p.1).symm)))
    (fun m x => by
      rcases x with ⟨p, r, hr⟩
      by_cases hr0 : r = 0
      · subst hr0
        have hp0 : p = 0 := Subtype.ext (by rw [hr, map_zero]; rfl)
        subst hp0
        change rD 0 = DirectSum.of _ m 0
        rw [map_zero, map_zero]
      · change ∑ n ∈ p.1.support, _ = DirectSum.of (fun k => ↥(rP k)) m ⟨p, r, hr⟩
        have hsupp : p.1.support = {m} := by rw [hr, Polynomial.support_monomial m hr0]
        rw [hsupp, Finset.sum_singleton]
        congr 1; apply Subtype.ext; apply Subtype.ext
        change Polynomial.monomial m (p.1.coeff m) = p.1
        rw [hr, Polynomial.coeff_monomial_same])
def genH (i : Fin 7) : RA1 := rM 1 (jGen i)
    ((pow_one jI).symm ▸ Ideal.subset_span ⟨i, rfl⟩)
lemma gHm (i : Fin 7) : genH i ∈ rP 1 := rMm 1 (jGen i) _
def rBE : RB1 ≃+* ↥(rP 0) where
  toFun r := ⟨rM 0 r ((pow_zero jI).symm ▸ (Ideal.one_eq_top (R := RB1)).symm ▸ Submodule.mem_top),
    rMm 0 r _⟩
  invFun x := x.1.1.coeff 0
  left_inv r := Polynomial.coeff_monomial_same 0 r
  right_inv x := by
    rcases x with ⟨p, r, hr⟩
    apply Subtype.ext; apply Subtype.ext
    change Polynomial.monomial 0 (p.1.coeff 0) = p.1
    rw [hr, Polynomial.coeff_monomial_same]
  map_mul' a b := by
    apply Subtype.ext; apply Subtype.ext
    exact (mMM 0 0 a b).symm
  map_add' a b := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add (Polynomial.monomial 0) a b
lemma aMp (r : RB1) :
    algebraMap (↥(rP 0)) RA1 (rBE r) =
      rM 0 r ((pow_zero jI).symm ▸ (Ideal.one_eq_top (R := RB1)).symm ▸ Submodule.mem_top) := rfl
lemma agH :
    Algebra.adjoin (↥(rP 0)) (Set.range genH) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hspan1 : ∀ {x : RB1}, x ∈ jI → ∀ (hx1 : x ∈ jI ^ 1),
      rM 1 x hx1 ∈ Algebra.adjoin (↥(rP 0)) (Set.range genH) := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => ∀ hx1 : x ∈ jI ^ 1, rM 1 x hx1 ∈ Algebra.adjoin (↥(rP 0)) (Set.range genH))
      (fun y hy hx1 => by
        rcases hy with ⟨i, rfl⟩
        have heq : rM 1 (jGen i) hx1 = genH i := rfl
        rw [heq]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
      (fun hx1 => by
        have h0 : rM 1 0 hx1 = 0 := Subtype.ext (map_zero _)
        rw [h0]; exact Subalgebra.zero_mem _)
      (fun x y hx hy ihx ihy hx1 => by
        have hx' : x ∈ jI ^ 1 := (pow_one jI).symm ▸ hx
        have hy' : y ∈ jI ^ 1 := (pow_one jI).symm ▸ hy
        have hadd : rM 1 (x + y) hx1 = rM 1 x hx' + rM 1 y hy' := Subtype.ext (map_add _ x y)
        rw [hadd]; exact Subalgebra.add_mem _ (ihx hx') (ihy hy'))
      (fun c x hx ihx hx1 => by
        have hx' : x ∈ jI ^ 1 := (pow_one jI).symm ▸ hx
        have hmul : rM 1 (c * x) hx1 =
            algebraMap (↥(rP 0)) RA1 (rBE c) * rM 1 x hx' :=
          Subtype.ext (by
            change Polynomial.monomial 1 (c * x) = Polynomial.monomial 0 c * Polynomial.monomial 1 x
            rw [mMM, Nat.zero_add])
        change rM 1 (c * x) hx1 ∈ _; rw [hmul]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (ihx hx')) hx
  have hmono : ∀ (n : ℕ) (r : RB1) (hr : r ∈ jI ^ n),
      rM n r hr ∈ Algebra.adjoin (↥(rP 0)) (Set.range genH) := by
    intro n
    induction n with
    | zero =>
      intro r _
      rw [← aMp r]
      exact Subalgebra.algebraMap_mem _ _
    | succ k ih =>
      intro r hr
      have hr' : r ∈ jI * jI ^ k := pow_succ' jI k ▸ hr
      have haux : ∀ {z : RB1}, z ∈ jI * jI ^ k → ∀ hz : z ∈ jI ^ (k + 1),
            rM (k + 1) z hz ∈ Algebra.adjoin (↥(rP 0)) (Set.range genH) := by
        intro z hz
        refine Submodule.smul_induction_on'
          (p := fun z _ => ∀ hz1 : z ∈ jI ^ (k + 1),
            rM (k + 1) z hz1 ∈ Algebra.adjoin (↥(rP 0)) (Set.range genH))
          hz (fun a ha b hb hz1 => by
            have ha1 : a ∈ jI ^ 1 := (pow_one jI).symm ▸ ha
            have hmul : rM (k + 1) (a * b) hz1 = rM 1 a ha1 * rM k b hb := Subtype.ext (by
                change Polynomial.monomial (k + 1) (a * b) = Polynomial.monomial 1 a *
                    Polynomial.monomial k b
                rw [mMM, Nat.add_comm])
            change rM (k + 1) (a * b) hz1 ∈ _; rw [hmul]
            exact Subalgebra.mul_mem _ (hspan1 ha ha1) (ih b hb))
          (fun u hu v hv ihu ihv hz1 => by
            have hu' : u ∈ jI ^ (k + 1) := (pow_succ' jI k).symm ▸ hu
            have hv' : v ∈ jI ^ (k + 1) := (pow_succ' jI k).symm ▸ hv
            have hadd : rM (k + 1) (u + v) hz1 =
                rM (k + 1) u hu' + rM (k + 1) v hv' := Subtype.ext (map_add _ u v)
            rw [hadd]; exact Subalgebra.add_mem _ (ihu hu') (ihv hv'))
      exact haux hr' hr
  have hp : p = ∑ n ∈ p.1.support, rM n (p.1.coeff n) (cmo p n) := by
    apply Subtype.ext
    have hcoe : (∑ n ∈ p.1.support, rM n (p.1.coeff n) (cmo p n)).1 =
        ∑ n ∈ p.1.support, Polynomial.monomial n (p.1.coeff n) :=
      map_sum (Subalgebra.val (reesAlgebra jI))
        (fun n => rM n (p.1.coeff n) (cmo p n)) p.1.support
    exact (Polynomial.as_sum_support p.1).trans hcoe.symm
  rw [hp]
  exact Subalgebra.sum_mem _ (fun n _ => hmono n _ _)
instance instFiniteTypeRees : Algebra.FiniteType (↥(rP 0)) RA1 := by
  classical
  exact ⟨⟨Finset.univ.image genH, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact agH⟩⟩
def YS : Scheme.{0} := Proj rP
def zSI : Spec (.of ↥(rP 0)) ≅ XS :=
  { hom := Spec.map (ofHom rBE.toRingHom)
    inv := Spec.map (ofHom rBE.symm.toRingHom)
    hom_inv_id := by
      rw [← sMC, ← oHC]
      have hid : rBE.toRingHom.comp rBE.symm.toRingHom =
          RingHom.id (↥(rP 0)) := RingHom.ext rBE.apply_symm_apply
      rw [hid, CommRingCat.ofHom_id, Spec.map_id]
    inv_hom_id := by
      rw [← sMC, ← oHC]
      have hid : rBE.symm.toRingHom.comp rBE.toRingHom =
          RingHom.id RB1 := RingHom.ext rBE.symm_apply_apply
      rw [hid, CommRingCat.ofHom_id, Spec.map_id] }
def fMor : YS ⟶ XS := Proj.toSpecZero rP ≫ zSI.hom
def pYM : YS ⟶ Spec (.of ℂ) := fMor ≫ pXM
instance instIsProperFMor : IsProper fMor := by
  have _ : IsProper (Proj.toSpecZero rP) := inferInstance
  exact inferInstanceAs (IsProper (Proj.toSpecZero rP ≫ zSI.hom))
lemma jIp (i : Fin 7) (phi : RB1 →+* P31) (rat : Fin 7 → P31)
    (hrat : ∀ j : Fin 7, phi (jGen j) = phi (jGen i) * rat j) :
    ∀ (n : ℕ) {r : RB1}, r ∈ jI ^ n → ∃ q : P31, phi r = phi (jGen i) ^ n * q
  | 0, r, _ => ⟨phi r, by rw [pow_zero, one_mul]⟩
  | n + 1, r, hr => by
    have hr' : r ∈ jI * jI ^ n := pow_succ' jI n ▸ hr
    refine Submodule.smul_induction_on hr' (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · have ha_div : ∃ qa : P31, phi a = phi (jGen i) * qa := by
        refine Submodule.span_induction
          (fun _ ⟨j, hj⟩ => ⟨rat j, hj ▸ hrat j⟩)
          ⟨0, by rw [map_zero, mul_zero]⟩
          (fun x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩ => ⟨qx + qy, by rw [map_add, hqx, hqy, mul_add]⟩)
          (fun c x _ ⟨qx, hqx⟩ =>
            ⟨phi c * qx, by change phi (c * x) = _; rw [map_mul, hqx]; ring⟩) ha
      rcases ha_div with ⟨qa, hqa⟩
      rcases jIp i phi rat hrat n hb with ⟨qb, hqb⟩
      exact ⟨qa * qb, by change phi (a * b) = _; rw [map_mul, hqa, hqb, pow_succ']; ring⟩
    · rcases hu with ⟨qu, hqu⟩
      rcases hv with ⟨qv, hqv⟩
      exact ⟨qu + qv, by rw [map_add, hqu, hqv, mul_add]⟩
def aZ (i : Fin 7) (r : RB1) :
    HomogeneousLocalization.Away rP (genH i) :=
  HomogeneousLocalization.fromZeroRingHom rP (.powers (genH i)) (rBE r)
def aCR (i : Fin 7) :
    ℂ →+* HomogeneousLocalization.Away rP (genH i) :=
  (HomogeneousLocalization.fromZeroRingHom rP (.powers (genH i))).comp
    (rBE.toRingHom.comp (algebraMap ℂ RB1))
lemma vaZ (i : Fin 7) (r : RB1) :
    (aZ i r).val = Localization.mk (rBE r).1 1 := rfl
def aR (i j : Fin 7) :
    HomogeneousLocalization.Away rP (genH i) :=
  HomogeneousLocalization.Away.mk rP (gHm i) 1 (genH j) (by
    rw [one_smul]; exact gHm j)
lemma aZm7 (i j : Fin 7) :
    aZ i (jGen i) * aR i j = aZ i (jGen j) := by
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [aR, HomogeneousLocalization.val_mul, vaZ, hVMk,
    Localization.mk_mul, one_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, Subtype.ext ?_⟩
  have h1 : (genH i).1 = Polynomial.monomial 1 (jGen i) := rfl
  have h2 : (genH j).1 = Polynomial.monomial 1 (jGen j) := rfl
  have h3 : (rBE (jGen i)).1.1 = Polynomial.monomial 0 (jGen i) := rfl
  have h4 : (rBE (jGen j)).1.1 = Polynomial.monomial 0 (jGen j) := rfl
  have heq : (genH i * (rBE (jGen j)).1).1 =
      ((rBE (jGen i)).1 * genH j).1 := by
    change (genH i).1 * (rBE (jGen j)).1.1 = (rBE (jGen i)).1.1 * (genH j).1
    rw [h1, h2, h3, h4, mMM, mMM, Nat.zero_add, Nat.add_zero, mul_comm]
  simp only [Submonoid.coe_one, one_mul]; exact heq.symm
lemma aeo (i : Fin 7) (hf0 : jGen i ≠ 0)
    {x y : HomogeneousLocalization.Away rP (genH i)}
    (h : aZ i (jGen i) * x = aZ i (jGen i) * y) : x = y := by
  obtain ⟨nx, ax, hax, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
  obtain ⟨ny, ay, hay, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) y
  rw [HomogeneousLocalization.ext_iff_val] at h ⊢
  simp only [HomogeneousLocalization.val_mul, vaZ, hVMk, Localization.mk_mul, one_mul] at h ⊢
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h ⊢
  rcases h with ⟨⟨c, k, rfl⟩, hc⟩
  refine ⟨1, ?_⟩
  have hgen0 : (genH i).1 ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial RB1 => p.coeff 1) h0
    simp [genH, rM, hf0] at this
  have hfi0 : (rBE (jGen i)).1.1 ≠ 0 := by
    intro h0
    have := congr_arg (fun p : Polynomial RB1 => p.coeff 0) h0
    simp [rBE, rM, hf0] at this
  have hpoly := congr_arg Subtype.val hc
  change (genH i).1 ^ k * ((genH i).1 ^ ny * ((rBE (jGen i)).1.1 * ax.1)) =
    (genH i).1 ^ k * ((genH i).1 ^ nx * ((rBE (jGen i)).1.1 * ay.1)) at hpoly
  have h1 := mul_left_cancel₀ (pow_ne_zero k hgen0) hpoly
  have h2 : (rBE (jGen i)).1.1 * ((genH i).1 ^ ny * ax.1) =
      (rBE (jGen i)).1.1 * ((genH i).1 ^ nx * ay.1) := by
    linear_combination h1
  have h3 := mul_left_cancel₀ hfi0 h2
  apply Subtype.ext
  change (1 : Polynomial RB1) * ((genH i).1 ^ ny * ax.1) = 1 * ((genH i).1 ^ nx * ay.1)
  simpa using h3
structure ChartSpec (i : Fin 7) where
  phi : RB1 →+* P31
  phi_alg : ∀ c : ℂ, phi (algebraMap ℂ RB1 c) = MvPolynomial.C c
  phi_ne : phi (jGen i) ≠ 0
  rat : Fin 7 → P31
  rat_spec : ∀ j : Fin 7, phi (jGen j) = phi (jGen i) * rat j
  vars : Fin 3 → HomogeneousLocalization.Away rP (genH i)
  vars_spec : ∀ k : Fin 3, (∃ r : RB1, vars k = aZ i r ∧ phi r = X k) ∨
    (∃ j : Fin 7, vars k = aR i j ∧ rat j = X k)
  from_u : eval₂Hom (aCR i) vars (phi rU) = aZ i rU
  from_v : eval₂Hom (aCR i) vars (phi rV) = aZ i rV
  from_z : eval₂Hom (aCR i) vars (phi rZ) = aZ i rZ
  from_w : eval₂Hom (aCR i) vars (phi rW) = aZ i rW
lemma aam (i : Fin 7) (nx ny : ℕ) (ax ay : RA1)
    (hax : ax ∈ rP (nx • 1)) (hay : ay ∈ rP (ny • 1))
    (hz : genH i ^ ny * ax + genH i ^ nx * ay ∈ rP ((nx + ny) • 1)) :
    HomogeneousLocalization.Away.mk rP (gHm i) (nx + ny)
      (genH i ^ ny * ax + genH i ^ nx * ay) hz =
    HomogeneousLocalization.Away.mk rP (gHm i) nx ax hax +
    HomogeneousLocalization.Away.mk rP (gHm i) ny ay hay := by
  rw [HomogeneousLocalization.ext_iff_val]
  simp only [HomogeneousLocalization.val_add, hVMk, Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change (1 : RA1) * ((genH i ^ nx * genH i ^ ny) * (genH i ^ ny * ax + genH i ^ nx * ay)) =
    (1 : RA1) * (genH i ^ (nx + ny) * (genH i ^ nx * ay + genH i ^ ny * ax))
  rw [pow_add]; ring
def ChartSpec.toPolyPkg {i : Fin 7} (S : ChartSpec i) :
    {F : HomogeneousLocalization.Away rP (genH i) →+* P31 //
      ∀ (n : ℕ) (a : RA1) (ha : a ∈ rP (n • 1)), S.phi (a.1.coeff n) = S.phi (jGen i) ^ n *
          F (HomogeneousLocalization.Away.mk rP (gHm i) n a ha)} := by
  have hsm : ∀ m : ℕ, m • (1 : ℕ) = m := fun m => Nat.mul_one m
  have hpow_mono : ∀ m : ℕ, (genH i ^ m).1 = Polynomial.monomial m (jGen i ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact Polynomial.C_1.symm
    | succ m ih =>
      change (genH i ^ m).1 * (genH i).1 = _
      rw [ih]; change _ * Polynomial.monomial 1 (jGen i) = _
      rw [mMM, pow_succ]
  let fElem : ∀ (x : HomogeneousLocalization.Away rP (genH i)),
      {q : P31 // ∀ (n : ℕ) (a : RA1) (ha : a ∈ rP (n • 1)),
        HomogeneousLocalization.Away.mk rP (gHm i) n a ha = x →
        S.phi (a.1.coeff n) = S.phi (jGen i) ^ n * q} := fun x => by
    let hex := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
    let n₀ := hex.choose
    let a₀ := hex.choose_spec.choose
    let ha₀ := hex.choose_spec.choose_spec.choose
    have hmk₀ : HomogeneousLocalization.Away.mk rP (gHm i) n₀ a₀ ha₀ = x :=
      hex.choose_spec.choose_spec.choose_spec
    let hdiv := jIp i S.phi S.rat S.rat_spec n₀ (cmo a₀ n₀)
    refine ⟨hdiv.choose, fun n a ha hmk => ?_⟩
    have hq₀ : S.phi (a₀.1.coeff n₀) = S.phi (jGen i) ^ n₀ * hdiv.choose := hdiv.choose_spec
    have heq : HomogeneousLocalization.Away.mk rP (gHm i) n a ha =
        HomogeneousLocalization.Away.mk rP (gHm i) n₀ a₀ ha₀ := hmk.trans hmk₀.symm
    rw [HomogeneousLocalization.ext_iff_val, hVMk, hVMk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at heq
    rcases heq with ⟨⟨_, k, rfl⟩, hk⟩
    obtain ⟨ra, hra⟩ : ∃ ra : RB1, a.1 = Polynomial.monomial n ra := by
      rcases ha with ⟨ra, hra⟩; exact ⟨ra, (hsm n ▸ hra)⟩
    obtain ⟨ra₀, hra₀⟩ : ∃ ra₀ : RB1, a₀.1 = Polynomial.monomial n₀ ra₀ := by
      rcases ha₀ with ⟨ra₀, hra₀⟩; exact ⟨ra₀, (hsm n₀ ▸ hra₀)⟩
    have hra_c : a.1.coeff n = ra := by rw [hra, Polynomial.coeff_monomial_same]
    have hra₀_c : a₀.1.coeff n₀ = ra₀ := by rw [hra₀, Polynomial.coeff_monomial_same]
    have hcoeff := congr_arg (fun p : RA1 => p.1.coeff (k + (n₀ + n))) hk
    have hl : (genH i ^ k * (genH i ^ n₀ * a)).1.coeff (k + (n₀ + n)) =
        jGen i ^ k * (jGen i ^ n₀ * ra) := by
      change ((genH i ^ k).1 * ((genH i ^ n₀).1 * a.1)).coeff (k + (n₀ + n)) = _
      rw [hpow_mono k, hpow_mono n₀, hra, mMM, mMM, Polynomial.coeff_monomial_same]
    have hr : (genH i ^ k * (genH i ^ n * a₀)).1.coeff (k + (n₀ + n)) =
        jGen i ^ k * (jGen i ^ n * ra₀) := by
      change ((genH i ^ k).1 * ((genH i ^ n).1 * a₀.1)).coeff (k + (n₀ + n)) = _
      rw [hpow_mono k, hpow_mono n, hra₀, mMM, mMM, show k + (n + n₀) = k + (n₀ + n) by omega,
        Polynomial.coeff_monomial_same]
    rw [hl, hr] at hcoeff
    have hphi := congr_arg S.phi hcoeff
    have hq₀' : S.phi ra₀ = S.phi (jGen i) ^ n₀ * hdiv.choose := hra₀_c ▸ hq₀
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hq₀', ← hra_c] at hphi
    exact mul_left_cancel₀ (pow_ne_zero (k + n₀) S.phi_ne) (by
      simp only [pow_add]; linear_combination hphi)
  refine ⟨{
      toFun := fun x => (fElem x).1
      map_one' := by
        have h := (fElem 1).2 0 1 (by rw [zero_smul]; exact SetLike.one_mem_graded rP)
          (by rw [HomogeneousLocalization.ext_iff_val]; rfl)
        have hc : (1 : RA1).1.coeff 0 = 1 := Polynomial.coeff_one_zero
        rw [hc, map_one, pow_zero, one_mul] at h; exact h.symm
      map_zero' := by
        have h := (fElem 0).2 0 0 (Submodule.zero_mem _)
          (by rw [HomogeneousLocalization.ext_iff_val]; rfl)
        have hc : (0 : RA1).1.coeff 0 = 0 := Polynomial.coeff_zero 0
        rw [hc, map_zero, pow_zero, one_mul] at h; exact h.symm
      map_mul' := fun x y => by
        obtain ⟨nx, ax, hax, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
        obtain ⟨ny, ay, hay, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) y
        have hx := (fElem _).2 nx ax hax rfl
        have hy := (fElem _).2 ny ay hay rfl
        have hxy_mem : ax * ay ∈ rP ((nx + ny) • 1) := by
          rw [add_smul]; exact SetLike.mul_mem_graded hax hay
        have hxy_mk : HomogeneousLocalization.Away.mk rP (gHm i) (nx + ny)
            (ax * ay) hxy_mem =
            HomogeneousLocalization.Away.mk rP (gHm i) nx ax hax *
              HomogeneousLocalization.Away.mk rP (gHm i) ny ay hay := by
          rw [HomogeneousLocalization.ext_iff_val]
          simp [Localization.mk_mul, pow_add]
        have hxy := (fElem _).2 (nx + ny) (ax * ay) hxy_mem hxy_mk
        obtain ⟨rx, hrx⟩ : ∃ rx, ax.1 = Polynomial.monomial nx rx := by
          rcases hax with ⟨rx, hrx⟩; exact ⟨rx, hsm nx ▸ hrx⟩
        obtain ⟨ry, hry⟩ : ∃ ry, ay.1 = Polynomial.monomial ny ry := by
          rcases hay with ⟨ry, hry⟩; exact ⟨ry, hsm ny ▸ hry⟩
        have hcx : ax.1.coeff nx = rx := by rw [hrx, Polynomial.coeff_monomial_same]
        have hcy : ay.1.coeff ny = ry := by rw [hry, Polynomial.coeff_monomial_same]
        have hcxy : (ax * ay).1.coeff (nx + ny) = rx * ry := by
          change (ax.1 * ay.1).coeff (nx + ny) = _
          rw [hrx, hry, mMM, Polynomial.coeff_monomial_same]
        rw [hcx] at hx; rw [hcy] at hy; rw [hcxy, map_mul, hx, hy] at hxy
        exact mul_left_cancel₀ (pow_ne_zero (nx + ny) S.phi_ne) (by
          rw [pow_add] at hxy ⊢; linear_combination -hxy)
      map_add' := fun x y => by
        obtain ⟨nx, ax, hax, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
        obtain ⟨ny, ay, hay, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) y
        have hx := (fElem _).2 nx ax hax rfl
        have hy := (fElem _).2 ny ay hay rfl
        let z : RA1 := genH i ^ ny * ax + genH i ^ nx * ay
        have hz_mem : z ∈ rP ((nx + ny) • 1) := by
          refine Submodule.add_mem _ ?_ ?_
          · have h1 : genH i ^ ny * ax ∈ rP (ny • 1 + nx • 1) :=
              SetLike.mul_mem_graded (SetLike.pow_mem_graded ny (gHm i)) hax
            rwa [← add_smul, add_comm ny nx] at h1
          · rw [add_smul]
            exact SetLike.mul_mem_graded (SetLike.pow_mem_graded nx (gHm i)) hay
        have hz_mk := aam i nx ny ax ay hax hay hz_mem
        have hz := (fElem _).2 (nx + ny) z hz_mem hz_mk
        obtain ⟨rx, hrx⟩ : ∃ rx, ax.1 = Polynomial.monomial nx rx := by
          rcases hax with ⟨rx, hrx⟩; exact ⟨rx, hsm nx ▸ hrx⟩
        obtain ⟨ry, hry⟩ : ∃ ry, ay.1 = Polynomial.monomial ny ry := by
          rcases hay with ⟨ry, hry⟩; exact ⟨ry, hsm ny ▸ hry⟩
        have hcx : ax.1.coeff nx = rx := by rw [hrx, Polynomial.coeff_monomial_same]
        have hcy : ay.1.coeff ny = ry := by rw [hry, Polynomial.coeff_monomial_same]
        have hcz : z.1.coeff (nx + ny) = jGen i ^ ny * rx + jGen i ^ nx * ry := by
          change ((genH i ^ ny).1 * ax.1 + (genH i ^ nx).1 * ay.1).coeff (nx + ny) = _
          rw [Polynomial.coeff_add, hpow_mono ny, hpow_mono nx, hrx, hry, mMM, mMM,
            add_comm ny nx, Polynomial.coeff_monomial_same, Polynomial.coeff_monomial_same]
        have hx' : S.phi rx = S.phi (jGen i) ^ nx * (fElem _).1 := hcx ▸ hx
        have hy' : S.phi ry = S.phi (jGen i) ^ ny * (fElem _).1 := hcy ▸ hy
        rw [hcz, map_add, map_mul, map_mul, map_pow, map_pow, hx', hy'] at hz
        exact mul_left_cancel₀ (pow_ne_zero (nx + ny) S.phi_ne) (by
          rw [pow_add] at hz ⊢
          have h1 : ∀ a b : P31, S.phi (jGen i) ^ ny * (S.phi (jGen i) ^ nx * a) +
              S.phi (jGen i) ^ nx * (S.phi (jGen i) ^ ny * b) =
              (S.phi (jGen i) ^ nx * S.phi (jGen i) ^ ny) * (a + b) := fun _ _ => by ring
          exact hz.symm.trans (h1 _ _)) },
    fun n a ha => (fElem _).2 n a ha rfl⟩
def ChartSpec.toPoly {i : Fin 7} (S : ChartSpec i) :
    HomogeneousLocalization.Away rP (genH i) →+* P31 :=
  S.toPolyPkg.1
lemma ChartSpec.toPoly_spec {i : Fin 7} (S : ChartSpec i) (n : ℕ) (a : RA1)
    (ha : a ∈ rP (n • 1)) :
    S.phi (a.1.coeff n) = S.phi (jGen i) ^ n *
      S.toPoly (HomogeneousLocalization.Away.mk rP (gHm i) n a ha) :=
  S.toPolyPkg.2 n a ha
lemma ChartSpec.toPoly_awayZero {i : Fin 7} (S : ChartSpec i) (r : RB1) :
    S.toPoly (aZ i r) = S.phi r := by
  let a0 : RA1 := (rBE r).1
  have ha0 : a0 ∈ rP (0 • 1) := (rBE r).2
  have hmk : HomogeneousLocalization.Away.mk rP (gHm i) 0 a0 ha0 = aZ i r := by
    rw [HomogeneousLocalization.ext_iff_val]; rfl
  have h := S.toPoly_spec 0 a0 ha0
  rw [hmk, pow_zero, one_mul] at h
  have hc : a0.1.coeff 0 = r := Polynomial.coeff_monomial_same 0 r
  rw [hc] at h
  exact h.symm
lemma ChartSpec.toPoly_awayRatio {i : Fin 7} (S : ChartSpec i) (j : Fin 7) :
    S.toPoly (aR i j) = S.rat j := by
  have h := S.toPoly_spec 1 (genH j) (by rw [one_smul]; exact gHm j)
  have hc : (genH j).1.coeff 1 = jGen j := Polynomial.coeff_monomial_same 1 (jGen j)
  rw [hc, S.rat_spec j, pow_one] at h
  exact (mul_left_cancel₀ S.phi_ne h).symm
def ChartSpec.fromPoly {i : Fin 7} (S : ChartSpec i) :
    P31 →+* HomogeneousLocalization.Away rP (genH i) :=
  eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom rP (.powers (genH i))).comp
      (rBE.toRingHom.comp (algebraMap ℂ RB1)))
    S.vars
lemma ChartSpec.fromPoly_phi {i : Fin 7} (S : ChartSpec i) (r : RB1) :
    S.fromPoly (S.phi r) = aZ i r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    change S.fromPoly (S.phi (algebraMap ℂ RB1 c)) = aZ i (algebraMap ℂ RB1 c)
    rw [S.phi_alg c]; exact e2C _ _ c
  | add a b ha hb =>
    simp only [map_add, aZ] at ha hb ⊢; rw [ha, hb]
  | mul_X a k ha =>
    simp only [map_mul, aZ] at ha ⊢
    rw [ha]; congr 1
    fin_cases k
    · exact S.from_u
    · exact S.from_v
    · exact S.from_z
    · exact S.from_w
def ChartSpec.ringEquiv {i : Fin 7} (S : ChartSpec i) :
    HomogeneousLocalization.Away rP (genH i) ≃+* P31 := by
  have hfi0 : jGen i ≠ 0 := fun h => S.phi_ne (by rw [h, map_zero])
  have hright : S.toPoly.comp S.fromPoly = RingHom.id P31 := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c
      simp only [rAp, RingHom.id_apply, ChartSpec.fromPoly, eval₂Hom_C]
      exact (S.toPoly_awayZero (algebraMap ℂ RB1 c)).trans (S.phi_alg c)
    · intro k
      simp only [rAp, RingHom.id_apply, ChartSpec.fromPoly, eval₂Hom_X']
      rcases S.vars_spec k with ⟨r, hv, hr⟩ | ⟨j, hv, hj⟩
      · rw [hv, S.toPoly_awayZero, hr]
      · rw [hv, S.toPoly_awayRatio, hj]
  have hrat_from : ∀ j : Fin 7, S.fromPoly (S.rat j) = aR i j := fun j => aeo i hfi0 (by
      rw [aZm7, ← S.fromPoly_phi (jGen i), ← map_mul, ← S.rat_spec j, S.fromPoly_phi (jGen j)])
  have hleft : S.fromPoly.comp S.toPoly = RingHom.id _ := RingHom.ext (fun x => by
    simp only [rAp, RingHom.id_apply]
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
    have hiter : ∀ (m : ℕ) {u v : HomogeneousLocalization.Away rP (genH i)},
        aZ i (jGen i) ^ m * u = aZ i (jGen i) ^ m * v → u = v := by
      intro m
      induction m with
      | zero =>
        intro u v h
        have h1 : ∀ w : HomogeneousLocalization.Away rP (genH i),
            aZ i (jGen i) ^ 0 * w = w := fun w => by ring
        exact (h1 u).symm.trans (h.trans (h1 v))
      | succ m ih =>
        intro u v h
        refine ih (aeo i hfi0 ?_)
        have hp : ∀ w : HomogeneousLocalization.Away rP (genH i),
            aZ i (jGen i) * (aZ i (jGen i) ^ m * w) =
              aZ i (jGen i) ^ (m + 1) * w := fun w => by ring
        exact (hp u).trans (h.trans (hp v).symm)
    refine hiter n ?_
    have hspec := S.toPoly_spec n a ha
    have hl : aZ i (jGen i) ^ n *
        S.fromPoly (S.toPoly (HomogeneousLocalization.Away.mk rP (gHm i) n a ha)) =
        aZ i (a.1.coeff n) := by
      have hp : S.fromPoly (S.phi (jGen i) ^ n) = aZ i (jGen i) ^ n :=
        (map_pow S.fromPoly (S.phi (jGen i)) n).trans (congrArg (· ^ n) (S.fromPoly_phi (jGen i)))
      rw [← hp, ← map_mul S.fromPoly, ← hspec, S.fromPoly_phi]
    rw [hl]
    obtain ⟨r, hr⟩ := ha
    rw [show n • (1 : ℕ) = n from Nat.mul_one n] at hr
    have hc : a.1.coeff n = r := by rw [hr, Polynomial.coeff_monomial_same]
    rw [hc, HomogeneousLocalization.ext_iff_val]
    have hpow0 : (aZ i (jGen i) ^ n).val =
        Localization.mk (rBE (jGen i ^ n)).1 1 := by
      have h0p : aZ i (jGen i ^ n) = aZ i (jGen i) ^ n := by
        dsimp only [aZ, RingHom.comp_apply]
        rw [map_pow, map_pow]
      rw [← h0p]; rfl
    have hpow1_all : ∀ k : ℕ, (genH i ^ k).1 = Polynomial.monomial k (jGen i ^ k) := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero]; exact Polynomial.C_1.symm
      | succ m ih =>
        change (genH i ^ m).1 * (genH i).1 = Polynomial.monomial (m + 1) (jGen i ^ (m + 1))
        have hg1 : (genH i).1 = Polynomial.monomial 1 (jGen i) := rfl
        rw [ih, hg1, mMM, pow_succ]
    have hpow1 : (genH i ^ n).1 = Polynomial.monomial n (jGen i ^ n) := hpow1_all n
    have ha_mem : a ∈ rP (n • 1) := ⟨r, by simpa using hr⟩
    symm
    rw [HomogeneousLocalization.val_mul]
    change (aZ i (jGen i) ^ n).val *
      (HomogeneousLocalization.Away.mk rP (gHm i) n a ha_mem).val = (aZ i r).val
    rw [hpow0, hVMk, Localization.mk_mul, one_mul]
    change Localization.mk _ _ = Localization.mk (rBE r).1 1
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, Subtype.ext ?_⟩
    change (1 : RA1).1 * ((1 : RA1).1 * ((rBE (jGen i ^ n)).1 * a.1)) =
      (1 : RA1).1 * ((genH i ^ n).1 * (rBE r).1)
    have hr0 : ∀ x : RB1, (rBE x).1 = Polynomial.monomial 0 x := fun _ => rfl
    simp only [OneMemClass.coe_one, one_mul, hr0, hr, hpow1, mMM, add_zero, mul_comm])
  exact RingEquiv.ofRingHom S.toPoly S.fromPoly hright hleft
def mRH5 (u v z w : P31) (hrel : u * v = z * (z ^ 2 - w ^ 2)) :
    RB1 →+* P31 :=
  Ideal.Quotient.lift cA22 (eval₂Hom MvPolynomial.C ![u, v, z, w]) (fun p hp => by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp only [map_mul, cA21, map_sub, map_pow, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
    rw [hrel, sub_self, zero_mul])
lemma mRH4 (u v z w : P31) (hrel : u * v = z * (z ^ 2 - w ^ 2)) (c : ℂ) :
    mRH5 u v z w hrel (algebraMap ℂ RB1 c) = MvPolynomial.C c :=
  e2C _ _ c
lemma mRH2 (u v z w : P31) (h : u * v = z * (z ^ 2 - w ^ 2)) : mRH5 u v z w h rU = u := e2X _ _ 0
lemma mRH3 (u v z w : P31) (h : u * v = z * (z ^ 2 - w ^ 2)) : mRH5 u v z w h rV = v := e2X _ _ 1
lemma mRH1 (u v z w : P31) (h : u * v = z * (z ^ 2 - w ^ 2)) : mRH5 u v z w h rZ = z := e2X _ _ 2
lemma mRH (u v z w : P31) (h : u * v = z * (z ^ 2 - w ^ 2)) : mRH5 u v z w h rW = w := e2X _ _ 3
lemma p3n (p : P31) (pt : Fin 3 → ℂ) (h : MvPolynomial.eval pt p ≠ 0) :
    p ≠ 0 := fun hp => h (by rw [hp, map_zero])
abbrev hP31 : P31 := MvPolynomial.C (2⁻¹ : ℂ)
lemma tmh : (2 : P31) * hP31 = 1 := by
  rw [show (2 : P31) = MvPolynomial.C (2 : ℂ) from map_ofNat MvPolynomial.C 2, hP31, ← map_mul]
  norm_num
lemma acz (i : Fin 7) {c : RB1} (hc : c ≠ 0)
    {x y : HomogeneousLocalization.Away rP (genH i)}
    (h : aZ i c * x = aZ i c * y) : x = y := by
  obtain ⟨nx, ax, hax, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) x
  obtain ⟨ny, ay, hay, rfl⟩ := HomogeneousLocalization.Away.mk_surjective rP (gHm i) y
  rw [HomogeneousLocalization.ext_iff_val] at h ⊢
  simp only [HomogeneousLocalization.val_mul, vaZ, hVMk, Localization.mk_mul, one_mul] at h ⊢
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h ⊢
  rcases h with ⟨⟨_, k, rfl⟩, hk⟩
  by_cases hfi : jGen i = 0
  · refine ⟨⟨genH i, 1, pow_one _⟩, Subtype.ext ?_⟩
    have hg0 : (genH i).1 = 0 := by simp [genH, rM, hfi]
    change (genH i).1 * _ = (genH i).1 * _
    simp [hg0]
  · have hgen0 : (genH i).1 ≠ 0 := fun h0 =>
      hfi (by simpa [genH, rM] using congr_arg (fun p : Polynomial RB1 => p.coeff 1) h0)
    have hc0 : (rBE c).1.1 ≠ 0 := fun h0 => hc (by
      simpa [rBE, rM] using congr_arg (fun p : Polynomial RB1 => p.coeff 0) h0)
    have hpoly := congr_arg Subtype.val hk
    change (genH i).1 ^ k * ((genH i).1 ^ ny * ((rBE c).1.1 * ax.1)) =
      (genH i).1 ^ k * ((genH i).1 ^ nx * ((rBE c).1.1 * ay.1)) at hpoly
    have h1 := mul_left_cancel₀ (pow_ne_zero k hgen0) hpoly
    have h2 := mul_left_cancel₀ hc0 (show (rBE c).1.1 * ((genH i).1 ^ ny * ax.1) =
      (rBE c).1.1 * ((genH i).1 ^ nx * ay.1) by linear_combination h1)
    exact ⟨1, Subtype.ext (by
      change (1 : Polynomial RB1) * _ = (1 : Polynomial RB1) * _; rw [one_mul, one_mul]; exact h2)⟩
lemma aom {i : Fin 7} (x : HomogeneousLocalization.Away rP (genH i)) :
    1 * x = x := by ring
lemma as1 {i : Fin 7} (x : HomogeneousLocalization.Away rP (genH i)) :
    x ^ 2 = x * x := by ring
lemma ama {i : Fin 7} (x y z : HomogeneousLocalization.Away rP (genH i)) :
    x * y * z = x * (y * z) := by ring
lemma aZm6 (i : Fin 7) : aZ i 1 = 1 := by
  simp only [aZ, map_one]
lemma aZm3 (i : Fin 7) (a b : RB1) :
    aZ i (a + b) = aZ i a + aZ i b := by
  simp only [aZ, map_add]
lemma aZm5 (i : Fin 7) : aZ i 2 = 2 := by
  rw [show (2 : RB1) = 1 + 1 by norm_num, aZm3, aZm6]; ring
lemma aZm2 (i : Fin 7) (a b : RB1) :
    aZ i (a - b) = aZ i a - aZ i b := by
  simp only [aZ, map_sub]
lemma aZm1 (i : Fin 7) (a b : RB1) :
    aZ i (a * b) = aZ i a * aZ i b := by
  simp only [aZ, map_mul]
lemma aZm4 (i : Fin 7) (a : RB1) (n : ℕ) :
    aZ i (a ^ n) = aZ i a ^ n := by
  simp only [aZ, map_pow]
lemma aZm (i j : Fin 7) (a b : RB1) (h : a * jGen j = b * jGen i) :
    aZ i a * aR i j = aZ i b := by
  by_cases hfi : jGen i = 0
  · have hg0 : genH i = 0 := Subtype.ext (by simp [genH, rM, hfi])
    have _ : Subsingleton (HomogeneousLocalization.Away rP (genH i)) :=
      HomogeneousLocalization.subsingleton rP (x := .powers (genH i)) ⟨1, by simpa using hg0⟩
    exact Subsingleton.elim _ _
  · refine acz i hfi ?_
    calc aZ i (jGen i) * (aZ i a * aR i j)
        = aZ i a * (aZ i (jGen i) * aR i j) := by ring
      _ = aZ i a * aZ i (jGen j) := by rw [aZm7]
      _ = aZ i (a * jGen j) := (aZm1 i a (jGen j)).symm
      _ = aZ i (b * jGen i) := by rw [h]
      _ = aZ i (jGen i) * aZ i b := by rw [show b * jGen i = jGen i * b from mul_comm b _, aZm1]
lemma rUn : rU ≠ 0 := fun h => by
  let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 0, 0, 0])
    (fun _ hp => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
  have h1 : ev rU = 1 := by simp [ev, rU, mkR]
  rw [h, map_zero] at h1; exact zero_ne_one h1
lemma rVn : rV ≠ 0 := fun h => by
  let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![0, 1, 0, 0])
    (fun _ hp => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
  have h1 : ev rV = 1 := by simp [ev, rV, mkR]
  rw [h, map_zero] at h1; exact zero_ne_one h1
lemma rZn : rZ ≠ 0 := fun h => by
  let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![0, 0, 1, 1])
    (fun _ hp => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
  have h1 : ev rZ = 1 := by simp [ev, rZ, mkR]
  rw [h, map_zero] at h1; exact zero_ne_one h1
lemma rWn : rW ≠ 0 := fun h => by
  let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![0, 0, 1, 1])
    (fun _ hp => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
  have h1 : ev rW = 1 := by simp [ev, rW, mkR]
  rw [h, map_zero] at h1; exact zero_ne_one h1
lemma rYn : rY ≠ 0 := fun h => by
  let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 1, 1, 0])
    (fun _ hp => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
  have h1 : ev rY = 1 := by simp [ev, rY, rZ, rW, mkR]
  rw [h, map_zero] at h1; exact zero_ne_one h1
lemma f7f {P : (i : Fin 7) → P31 → Prop} {a0 a1 a2 a3 a4 a5 a6 : P31}
    (h0 : P 0 a0) (h1 : P 1 a1) (h2 : P 2 a2) (h3 : P 3 a3)
    (h4 : P 4 a4) (h5 : P 5 a5) (h6 : P 6 a6) :
    ∀ j : Fin 7, P j (![a0, a1, a2, a3, a4, a5, a6] j) := fun j => by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
def cS0 : ChartSpec 0 :=
    let yt : P31 := X 0 * X 2 - X 1
    let phi := mRH5 (X 0) (X 0 ^ 3 * X 2 * (X 0 ^ 2 * X 2 ^ 2 - X 1 ^ 2))
      (X 0 ^ 2 * X 2) (X 0 * X 1) (by ring)
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, mRH2])
      rat := ![1, X 1, X 2, X 0 * X 2 ^ 2, X 0 ^ 3 * X 2 ^ 3 * yt,
        X 0 ^ 8 * X 2 ^ 5 * yt ^ 3 * (X 0 * X 2 + X 1), X 0 ^ 6 * X 2 ^ 4 * yt ^ 3]
      rat_spec := fun j => by
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 0) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, yt, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1, mRH] <;>
          ring
      vars := ![aZ 0 rU, aR 0 1, aR 0 2]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inl ⟨rU, rfl, mRH2 _ _ _ _ _⟩
        · exact Or.inr ⟨1, rfl, rfl⟩
        · exact Or.inr ⟨2, rfl, rfl⟩
      from_u := by simp [phi, mRH2]
      from_v := by
        have hw : aZ 0 rU * aR 0 1 = aZ 0 rW := aZm 0 1 rU rW (by simp [jGen]; ring)
        have hz : aZ 0 rU ^ 2 * aR 0 2 = aZ 0 rZ := by
          rw [← aZm4]
          exact aZm 0 2 (rU ^ 2) rZ (by simp [jGen]; ring)
        simp only [phi, mRH3, map_mul, map_pow, map_sub, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
        refine acz 0 rUn ?_
        have h1 : aZ 0 rU * aZ 0 rV =
            aZ 0 rZ * (aZ 0 rZ ^ 2 - aZ 0 rW ^ 2) := by
          simp only [← aZm1, ← aZm4, ← aZm2, rUe]
        rw [h1, ← hz, ← hw]; ring
      from_z := by
        simp only [phi, mRH1, map_mul, map_pow, eval₂Hom_X', cv0, Matrix.cons_val]
        rw [← aZm4]
        exact aZm 0 2 (rU ^ 2) rZ (by simp [jGen]; ring)
      from_w := by
        simp only [phi, mRH, map_mul, eval₂Hom_X', cv0, cv1]
        exact aZm 0 1 rU rW (by simp [jGen]; ring) }
def cS1 : ChartSpec 1 :=
    let yt : P31 := X 0 * X 1 * X 2 - 1
    let phi := mRH5 (X 0 * X 1) (X 0 ^ 3 * X 2 * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 - 1))
      (X 0 ^ 2 * X 1 * X 2) (X 0) (by ring)
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, mRH2, mRH])
      rat := ![X 1, 1, X 2, X 0 * X 2 ^ 2, X 0 ^ 3 * X 2 ^ 3 * yt,
        X 0 ^ 8 * X 2 ^ 5 * yt ^ 3 * (X 0 * X 1 * X 2 + 1), X 0 ^ 6 * X 2 ^ 4 * yt ^ 3]
      rat_spec := fun j => by
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 1) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, yt, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1, mRH] <;>
          ring
      vars := ![aZ 1 rW, aR 1 0, aR 1 2]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inl ⟨rW, rfl, mRH _ _ _ _ _⟩
        · exact Or.inr ⟨0, rfl, rfl⟩
        · exact Or.inr ⟨2, rfl, rfl⟩
      from_u := by
        simp only [phi, mRH2, map_mul, eval₂Hom_X', cv0, cv1]
        exact aZm 1 0 rW rU (by simp [jGen]; ring)
      from_v := by
        have hu : aZ 1 rW * aR 1 0 = aZ 1 rU := aZm 1 0 rW rU (by simp [jGen]; ring)
        have hz : aZ 1 rU * aZ 1 rW * aR 1 2 = aZ 1 rZ := by
          rw [← aZm1]
          exact aZm 1 2 (rU * rW) rZ (by simp [jGen]; ring)
        simp only [phi, mRH3, map_mul, map_pow, map_sub, map_one, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        refine acz 1 rUn ?_
        have h1 : aZ 1 rU * aZ 1 rV =
            aZ 1 rZ * (aZ 1 rZ ^ 2 - aZ 1 rW ^ 2) := by
          simp only [← aZm1, ← aZm4, ← aZm2, rUe]
        have hz' : aZ 1 rW ^ 2 * aR 1 0 * aR 1 2 = aZ 1 rZ := by
          rw [← hz, ← hu]; ring
        rw [h1, ← hz', ← hu]; ring
      from_z := by
        have hu : aZ 1 rW * aR 1 0 = aZ 1 rU := aZm 1 0 rW rU (by simp [jGen]; ring)
        have hz : aZ 1 (rU * rW) * aR 1 2 = aZ 1 rZ := aZm 1 2 (rU * rW) rZ (by simp [jGen]; ring)
        simp only [phi, mRH1, map_mul, map_pow, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
        rw [← hz, aZm1, ← hu]; ring
      from_w := by simp [phi, mRH] }
def cS2 : ChartSpec 2 :=
    let yt : P31 := X 0 * X 1 - X 2
    let phi := mRH5 (X 0 * X 1) (X 0 ^ 3 * (X 0 ^ 2 * X 1 ^ 2 - X 2 ^ 2))
      (X 0 ^ 2 * X 1) (X 0 * X 2) (by ring)
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, mRH2, mRH1])
      rat := ![X 1, X 2, 1, X 0, X 0 ^ 3 * yt,
        X 0 ^ 8 * yt ^ 3 * (X 0 * X 1 + X 2), X 0 ^ 6 * yt ^ 3]
      rat_spec := fun j => by
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 2) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, yt, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1, mRH] <;>
          ring
      vars := ![aR 2 3, aR 2 0, aR 2 1]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inr ⟨3, rfl, rfl⟩
        · exact Or.inr ⟨0, rfl, rfl⟩
        · exact Or.inr ⟨1, rfl, rfl⟩
      from_u := by
        have ha : aZ 2 rU * aR 2 3 = aZ 2 rZ := aZm 2 3 rU rZ (by simp [jGen]; ring)
        have hb : aZ 2 rZ * aR 2 0 = aZ 2 (rU ^ 2) := aZm 2 0 rZ (rU ^ 2) (by simp [jGen]; ring)
        simp only [phi, mRH2, map_mul, eval₂Hom_X', cv0, cv1]
        refine acz 2 rUn ?_
        calc aZ 2 rU * (aR 2 3 * aR 2 0)
            = (aZ 2 rU * aR 2 3) * aR 2 0 := by ring
          _ = aZ 2 rZ * aR 2 0 := by rw [ha]
          _ = aZ 2 rU * aZ 2 rU := by rw [hb, aZm4, as1]
      from_v := by
        have ha : aZ 2 rU * aR 2 3 = aZ 2 rZ := aZm 2 3 rU rZ (by simp [jGen]; ring)
        have hu : aR 2 3 * aR 2 0 = aZ 2 rU := acz 2 rUn (by
            have hb := aZm 2 0 rZ (rU ^ 2) (by simp [jGen]; ring)
            calc aZ 2 rU * (aR 2 3 * aR 2 0)
                = aZ 2 rZ * aR 2 0 := by rw [← ama, ha]
              _ = aZ 2 rU * aZ 2 rU := by rw [hb, aZm4, as1])
        have hw : aR 2 3 * aR 2 1 = aZ 2 rW := acz 2 rUn (by
            have hc := aZm 2 1 rZ (rU * rW) (by simp [jGen]; ring)
            calc aZ 2 rU * (aR 2 3 * aR 2 1)
                = aZ 2 rZ * aR 2 1 := by rw [← ama, ha]
              _ = aZ 2 rU * aZ 2 rW := by rw [hc, aZm1])
        simp only [phi, mRH3, map_mul, map_pow, map_sub, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
        refine acz 2 rUn ?_
        have h1 : aZ 2 rU * aZ 2 rV =
            aZ 2 rZ * (aZ 2 rZ ^ 2 - aZ 2 rW ^ 2) := by
          simp only [← aZm1, ← aZm4, ← aZm2, rUe]
        have h1' : aZ 2 rU * (aR 2 3 ^ 3 * (aR 2 3 ^ 2 * aR 2 0 ^ 2 - aR 2 1 ^ 2)) =
            aZ 2 rZ * (aZ 2 rZ ^ 2 - aZ 2 rW ^ 2) := by
          calc aZ 2 rU * (aR 2 3 ^ 3 * (aR 2 3 ^ 2 * aR 2 0 ^ 2 - aR 2 1 ^ 2))
              = (aZ 2 rU * aR 2 3) * (((aR 2 3 * aR 2 0) * aR 2 3) ^ 2 -
                  (aR 2 3 * aR 2 1) ^ 2) := by ring
            _ = aZ 2 rZ * (aZ 2 rZ ^ 2 - aZ 2 rW ^ 2) := by
              rw [ha, hu, ha, hw]
        exact h1'.trans h1.symm
      from_z := by
        have ha : aZ 2 rU * aR 2 3 = aZ 2 rZ := aZm 2 3 rU rZ (by simp [jGen]; ring)
        have hb : aZ 2 rZ * aR 2 0 = aZ 2 (rU ^ 2) := aZm 2 0 rZ (rU ^ 2) (by simp [jGen]; ring)
        simp only [phi, mRH1, map_mul, map_pow, eval₂Hom_X', cv0, cv1]
        refine acz 2 rUn ?_
        calc aZ 2 rU * (aR 2 3 ^ 2 * aR 2 0)
            = ((aZ 2 rU * aR 2 3) * aR 2 0) * aR 2 3 := by ring
          _ = aZ 2 (rU ^ 2) * aR 2 3 := by rw [ha, hb]
          _ = aZ 2 rU * (aZ 2 rU * aR 2 3) := by
            rw [aZm4]; ring
          _ = aZ 2 rU * aZ 2 rZ := by rw [ha]
      from_w := by
        have ha : aZ 2 rU * aR 2 3 = aZ 2 rZ := aZm 2 3 rU rZ (by simp [jGen]; ring)
        have hc : aZ 2 rZ * aR 2 1 = aZ 2 (rU * rW) := aZm 2 1 rZ (rU * rW) (by simp [jGen]; ring)
        simp only [phi, mRH, map_mul, eval₂Hom_X', cv0, Matrix.cons_val]
        refine acz 2 rUn ?_
        rw [← ama, ha, hc, aZm1] }
def cS3 : ChartSpec 3 :=
    let phi := mRH5 (X 0 * X 1) (X 2 * (2 * X 0 - X 1 * X 2))
      (X 0) (X 0 - X 1 * X 2) (by ring)
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, mRH2, mRH1])
      rat := ![X 0 * X 1 ^ 3, X 1 ^ 2 * (X 0 - X 1 * X 2), X 1, 1, X 2,
        X 2 ^ 3 * (2 * X 0 - X 1 * X 2), X 1 * X 2 ^ 3]
      rat_spec := fun j => by
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 3) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1, mRH] <;>
          ring
      vars := ![aZ 3 rZ, aR 3 2, aR 3 4]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inl ⟨rZ, rfl, mRH1 _ _ _ _ _⟩
        · exact Or.inr ⟨2, rfl, rfl⟩
        · exact Or.inr ⟨4, rfl, rfl⟩
      from_u := by
        simp only [phi, mRH2, map_mul, eval₂Hom_X', cv0, cv1]
        exact aZm 3 2 rZ rU (by simp [jGen]; ring)
      from_v := by
        have hsig : aZ 3 rZ * aR 3 2 = aZ 3 rU := aZm 3 2 rZ rU (by simp [jGen]; ring)
        have hbet : aZ 3 rU * aR 3 4 = aZ 3 (rZ * rY) :=
          aZm 3 4 rU (rZ * rY) (by simp [jGen]; ring)
        have hy : aR 3 2 * aR 3 4 = aZ 3 rY := acz 3 rZn (by
            rw [← ama, hsig, hbet, aZm1])
        simp only [phi, mRH3, map_mul, map_sub, map_ofNat, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
        refine acz 3 rUn ?_
        rw [hy]
        calc aZ 3 rU * (aR 3 4 * (2 * aZ 3 rZ - aZ 3 rY))
            = (aZ 3 rU * aR 3 4) * aZ 3 (rZ + rW) := by
              rw [aZm3]; simp only [rY, aZm2]; ring
          _ = aZ 3 (rZ * (rZ ^ 2 - rW ^ 2)) := by
              rw [hbet, ← aZm1]; congr 1; simp only [rY]; ring
          _ = aZ 3 rU * aZ 3 rV := by rw [← rUe, aZm1]
      from_z := by simp [phi, mRH1]
      from_w := by
        have hsig : aZ 3 rZ * aR 3 2 = aZ 3 rU := aZm 3 2 rZ rU (by simp [jGen]; ring)
        have hbet : aZ 3 rU * aR 3 4 = aZ 3 (rZ * rY) :=
          aZm 3 4 rU (rZ * rY) (by simp [jGen]; ring)
        have hy : aR 3 2 * aR 3 4 = aZ 3 rY := acz 3 rZn (by rw [← ama, hsig, hbet, aZm1])
        simp only [phi, mRH, map_sub, map_mul, eval₂Hom_X', cv0,
          cv1, Matrix.cons_val, hy, rY, aZm2]
        ring }
def cS4 : ChartSpec 4 :=
    let zt : P31 := hP31 * (X 2 + X 0 * X 1)
    let wt : P31 := hP31 * (X 0 * X 1 - X 2)
    let phi := mRH5 (X 0 ^ 3 * X 2 * zt) (X 0 * X 1) (X 0 * zt) (X 0 * wt) (by
      have h2 := tmh
      have hzw : zt ^ 2 - wt ^ 2 = ((2 * hP31) ^ 2) * X 0 * X 1 * X 2 := by
        simp only [zt, wt]; ring
      simp only [h2, one_pow, one_mul] at hzw
      calc (X 0 ^ 3 * X 2 * zt) * (X 0 * X 1)
          = (X 0 * zt) * (X 0 ^ 2 * (X 0 * X 1 * X 2)) := by ring
        _ = (X 0 * zt) * (X 0 ^ 2 * (zt ^ 2 - wt ^ 2)) := by rw [← hzw]
        _ = (X 0 * zt) * ((X 0 * zt) ^ 2 - (X 0 * wt) ^ 2) := by ring)
    have htau : aZ 4 (rZ * rY) * aR 4 3 = aZ 4 rU := aZm 4 3 (rZ * rY) rU (by simp [jGen]; ring)
    have hvb : aZ 4 rU * aR 4 5 = aZ 4 (rV * rZ * rY) :=
      aZm 4 5 rU (rV * rZ * rY) (by simp [jGen]; ring)
    have hyc : aZ 4 rU * aR 4 6 = aZ 4 (rZ * rY ^ 2) :=
      aZm 4 6 rU (rZ * rY ^ 2) (by simp [jGen]; ring)
    have hv : aR 4 3 * aR 4 5 = aZ 4 rV := acz 4 (mul_ne_zero rZn rYn) (by
        rw [← ama, htau, hvb]; simp only [aZm1]; ring)
    have hy : aR 4 3 * aR 4 6 = aZ 4 rY := acz 4 (mul_ne_zero rZn rYn) (by
        rw [← ama, htau, hyc]; simp only [aZm1, aZm4]; ring)
    have hzp : aR 4 3 * aZ 4 rV = aZ 4 (rZ + rW) := acz 4 (mul_ne_zero rZn rYn) (by
        rw [← ama, htau, ← aZm1, rUe, ← aZm1]
        congr 1; simp only [rY]; ring)
    have hhalf : aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * aZ 4 2 = 1 := by
      rw [← aZm1, ← map_ofNat (algebraMap ℂ RB1) 2, ← map_mul]; norm_num; exact aZm6 _
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, rY, mRH2, mRH1, mRH, zt, wt, hP31])
      rat := ![X 0 ^ 8 * X 2 ^ 3 * zt, X 0 ^ 6 * X 2 ^ 2 * wt, X 0 ^ 3 * X 2, X 0, 1, X 1, X 2]
      rat_spec := fun j => by
        have h2 := tmh
        have hy_eq : X 0 * zt - X 0 * wt = X 0 * X 2 := by
          calc X 0 * zt - X 0 * wt = (2 * hP31) * X 0 * X 2 := by simp only [zt, wt]; ring
            _ = X 0 * X 2 := by rw [h2, one_mul]
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 4) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1,
            mRH, hy_eq] <;> ring
      vars := ![aR 4 3, aR 4 5, aR 4 6]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inr ⟨3, rfl, rfl⟩
        · exact Or.inr ⟨5, rfl, rfl⟩
        · exact Or.inr ⟨6, rfl, rfl⟩
      from_u := by
        have hzp : aR 4 3 * (aR 4 3 * aR 4 5) = aZ 4 (rZ + rW) := by
          rw [hv]
          refine acz 4 (mul_ne_zero rZn rYn) ?_
          calc aZ 4 (rZ * rY) * (aR 4 3 * aZ 4 rV)
              = (aZ 4 (rZ * rY) * aR 4 3) * aZ 4 rV := by ring
            _ = aZ 4 (rU * rV) := by rw [htau, aZm1]
            _ = aZ 4 (rZ * rY) * aZ 4 (rZ + rW) := by
              rw [rUe, ← aZm1]; congr 1; simp only [rY]; ring
        have hhalf : aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * aZ 4 2 = 1 := by
          rw [← aZm1, ← map_ofNat (algebraMap ℂ RB1) 2, ← map_mul]
          norm_num; exact aZm6 _
        have hz : aR 4 3 * (aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) *
            (aR 4 6 + aR 4 3 * aR 4 5)) = aZ 4 rZ := by
          calc aR 4 3 * (aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * (aR 4 6 + aR 4 3 * aR 4 5))
              = aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) *
                (aR 4 3 * aR 4 6 + aR 4 3 * (aR 4 3 * aR 4 5)) := by ring
            _ = aZ 4 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * aZ 4 2 * aZ 4 rZ := by
              rw [hy, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
            _ = aZ 4 rZ := by rw [hhalf, aom]
        simp only [phi, mRH2, zt, hP31, map_mul, map_pow, map_add, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aR 4 3 ^ 3 * aR 4 6 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) *
            (aR 4 6 + aR 4 3 * aR 4 5)) = aZ 4 rU
        calc aR 4 3 ^ 3 * aR 4 6 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 6 + aR 4 3 * aR 4 5))
            = (aR 4 3 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 6 + aR 4 3 * aR 4 5))) *
              (aR 4 3 * aR 4 6) * aR 4 3 := by ring
          _ = aZ 4 (rZ * rY) * aR 4 3 := by rw [hz, hy, aZm1]
          _ = aZ 4 rU := htau
      from_v := by
        simp only [phi, mRH3, map_mul, eval₂Hom_X', cv0, cv1]
        refine acz 4 (mul_ne_zero rZn rYn) ?_
        rw [← ama, htau, hvb]; simp only [aZm1]; ring
      from_z := by
        simp only [phi, mRH1, zt, hP31, map_mul, map_add, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aR 4 3 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 6 + aR 4 3 * aR 4 5)) = aZ 4 rZ
        calc aR 4 3 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 6 + aR 4 3 * aR 4 5))
            = aZ 4 (algebraMap ℂ RB1 2⁻¹) *
              (aR 4 3 * aR 4 6 + aR 4 3 * (aR 4 3 * aR 4 5)) := by ring
          _ = aZ 4 (algebraMap ℂ RB1 2⁻¹) * aZ 4 2 * aZ 4 rZ := by
            rw [hy, hv, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 4 rZ := by rw [hhalf, aom]
      from_w := by
        simp only [phi, mRH, wt, hP31, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aR 4 3 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 3 * aR 4 5 - aR 4 6)) = aZ 4 rW
        calc aR 4 3 * (aZ 4 (algebraMap ℂ RB1 2⁻¹) * (aR 4 3 * aR 4 5 - aR 4 6))
            = aZ 4 (algebraMap ℂ RB1 2⁻¹) *
              (aR 4 3 * (aR 4 3 * aR 4 5) - aR 4 3 * aR 4 6) := by ring
          _ = aZ 4 (algebraMap ℂ RB1 2⁻¹) * aZ 4 2 * aZ 4 rW := by
            rw [hy, hv, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 4 rW := by rw [hhalf, aom] }
def cS5 : ChartSpec 5 :=
    let zt : P31 := hP31 * (X 1 + X 0 * X 2)
    let wt : P31 := hP31 * (X 0 * X 2 - X 1)
    let phi := mRH5 (X 0 ^ 3 * X 1 * X 2 * zt) (X 0) (X 0 * zt) (X 0 * wt) (by
      have h2 := tmh
      have hzw : zt ^ 2 - wt ^ 2 = ((2 * hP31) ^ 2) * X 0 * X 1 * X 2 := by
        simp only [zt, wt]; ring
      simp only [h2, one_pow, one_mul] at hzw
      calc (X 0 ^ 3 * X 1 * X 2 * zt) * X 0
          = (X 0 * zt) * (X 0 ^ 2 * (X 0 * X 1 * X 2)) := by ring
        _ = (X 0 * zt) * (X 0 ^ 2 * (zt ^ 2 - wt ^ 2)) := by rw [← hzw]
        _ = (X 0 * zt) * ((X 0 * zt) ^ 2 - (X 0 * wt) ^ 2) := by ring)
    have hy : aZ 5 rV * aR 5 6 = aZ 5 rY := aZm 5 6 rV rY (by simp [jGen]; ring)
    have hc : aZ 5 (rV * rZ * rY) * aR 5 4 = aZ 5 rU :=
      aZm 5 4 (rV * rZ * rY) rU (by simp [jGen]; ring)
    have hzp : aZ 5 rV ^ 2 * aR 5 4 = aZ 5 (rZ + rW) := acz 5 (mul_ne_zero rZn rYn) (by
        calc aZ 5 (rZ * rY) * (aZ 5 rV ^ 2 * aR 5 4)
            = (aZ 5 (rV * rZ * rY) * aR 5 4) * aZ 5 rV := by
              simp only [aZm1]; ring
          _ = aZ 5 (rZ * rY) * aZ 5 (rZ + rW) := by
            rw [hc, ← aZm1, rUe, ← aZm1]
            congr 1; simp only [rY]; ring)
    have hhalf : aZ 5 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * aZ 5 2 = 1 := by
      rw [← aZm1, ← map_ofNat (algebraMap ℂ RB1) 2, ← map_mul]; norm_num; exact aZm6 _
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, rY, mRH3, mRH1, mRH, zt, wt, hP31])
      rat := ![X 0 ^ 8 * X 1 ^ 3 * X 2 ^ 5 * zt, X 0 ^ 6 * X 1 ^ 2 * X 2 ^ 4 * wt,
        X 0 ^ 3 * X 1 * X 2 ^ 3, X 0 * X 2 ^ 2, X 2, 1, X 1]
      rat_spec := fun j => by
        have h2 := tmh
        have hy_eq : X 0 * zt - X 0 * wt = X 0 * X 1 := by
          calc X 0 * zt - X 0 * wt = (2 * hP31) * X 0 * X 1 := by simp only [zt, wt]; ring
            _ = X 0 * X 1 := by rw [h2, one_mul]
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 5) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1,
            mRH, hy_eq] <;> ring
      vars := ![aZ 5 rV, aR 5 6, aR 5 4]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inl ⟨rV, rfl, mRH3 _ _ _ _ _⟩
        · exact Or.inr ⟨6, rfl, rfl⟩
        · exact Or.inr ⟨4, rfl, rfl⟩
      from_u := by
        have hz : aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) *
            (aR 5 6 + aZ 5 rV * aR 5 4)) = aZ 5 rZ := by
          calc aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aR 5 6 + aZ 5 rV * aR 5 4))
              = aZ 5 (algebraMap ℂ RB1 2⁻¹) *
                (aZ 5 rV * aR 5 6 + aZ 5 rV ^ 2 * aR 5 4) := by ring
            _ = aZ 5 (algebraMap ℂ RB1 2⁻¹) * aZ 5 2 * aZ 5 rZ := by
              rw [hy, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
            _ = aZ 5 rZ := by rw [hhalf, aom]
        simp only [phi, mRH2, zt, hP31, map_mul, map_pow, map_add, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aZ 5 rV ^ 3 * aR 5 6 * aR 5 4 * (aZ 5 (algebraMap ℂ RB1 2⁻¹) *
            (aR 5 6 + aZ 5 rV * aR 5 4)) = aZ 5 rU
        calc aZ 5 rV ^ 3 * aR 5 6 * aR 5 4 * (aZ 5 (algebraMap ℂ RB1 2⁻¹) *
                (aR 5 6 + aZ 5 rV * aR 5 4))
            = aZ 5 rV * (aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aR 5 6 + aZ 5 rV * aR 5 4))) *
              (aZ 5 rV * aR 5 6) * aR 5 4 := by ring
          _ = aZ 5 (rV * rZ * rY) * aR 5 4 := by
            rw [hz, hy]; simp only [aZm1]
          _ = aZ 5 rU := hc
      from_v := by simp [phi, mRH3]
      from_z := by
        simp only [phi, mRH1, zt, hP31, map_mul, map_add, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aR 5 6 + aZ 5 rV * aR 5 4)) = aZ 5 rZ
        calc aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aR 5 6 + aZ 5 rV * aR 5 4))
            = aZ 5 (algebraMap ℂ RB1 2⁻¹) *
              (aZ 5 rV * aR 5 6 + aZ 5 rV ^ 2 * aR 5 4) := by ring
          _ = aZ 5 (algebraMap ℂ RB1 2⁻¹) * aZ 5 2 * aZ 5 rZ := by
            rw [hy, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 5 rZ := by rw [hhalf, aom]
      from_w := by
        simp only [phi, mRH, wt, hP31, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aZ 5 rV * aR 5 4 - aR 5 6)) = aZ 5 rW
        calc aZ 5 rV * (aZ 5 (algebraMap ℂ RB1 2⁻¹) * (aZ 5 rV * aR 5 4 - aR 5 6))
            = aZ 5 (algebraMap ℂ RB1 2⁻¹) *
              (aZ 5 rV ^ 2 * aR 5 4 - aZ 5 rV * aR 5 6) := by ring
          _ = aZ 5 (algebraMap ℂ RB1 2⁻¹) * aZ 5 2 * aZ 5 rW := by
            rw [hy, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 5 rW := by rw [hhalf, aom] }
def cS6 : ChartSpec 6 :=
    let zt : P31 := hP31 * (1 + X 0 * X 1 * X 2)
    let wt : P31 := hP31 * (X 0 * X 1 * X 2 - 1)
    let phi := mRH5 (X 0 ^ 3 * X 2 * zt) (X 0 * X 1) (X 0 * zt) (X 0 * wt) (by
      have h2 := tmh
      have hzw : zt ^ 2 - wt ^ 2 = ((2 * hP31) ^ 2) * X 0 * X 1 * X 2 := by
        simp only [zt, wt]; ring
      simp only [h2, one_pow, one_mul] at hzw
      calc (X 0 ^ 3 * X 2 * zt) * (X 0 * X 1)
          = (X 0 * zt) * (X 0 ^ 2 * (X 0 * X 1 * X 2)) := by ring
        _ = (X 0 * zt) * (X 0 ^ 2 * (zt ^ 2 - wt ^ 2)) := by rw [← hzw]
        _ = (X 0 * zt) * ((X 0 * zt) ^ 2 - (X 0 * wt) ^ 2) := by ring)
    have hv : aZ 6 rY * aR 6 5 = aZ 6 rV := aZm 6 5 rY rV (by simp [jGen]; ring)
    have hc : aZ 6 (rZ * rY ^ 2) * aR 6 4 = aZ 6 rU :=
      aZm 6 4 (rZ * rY ^ 2) rU (by simp [jGen]; ring)
    have hzp : aZ 6 rY * aZ 6 rV * aR 6 4 = aZ 6 (rZ + rW) := acz 6 (mul_ne_zero rZn rYn) (by
        calc aZ 6 (rZ * rY) * (aZ 6 rY * aZ 6 rV * aR 6 4)
            = (aZ 6 (rZ * rY ^ 2) * aR 6 4) * aZ 6 rV := by
              simp only [aZm1, aZm4]; ring
          _ = aZ 6 (rZ * rY) * aZ 6 (rZ + rW) := by
            rw [hc, ← aZm1, rUe, ← aZm1]
            congr 1; simp only [rY]; ring)
    have hhalf : aZ 6 (algebraMap ℂ RB1 (2⁻¹ : ℂ)) * aZ 6 2 = 1 := by
      rw [← aZm1, ← map_ofNat (algebraMap ℂ RB1) 2, ← map_mul]; norm_num; exact aZm6 _
    { phi := phi
      phi_alg := mRH4 _ _ _ _ _
      phi_ne := p3n _ ![1, 1, 1] (by
        simp [phi, jGen, rY, mRH1, mRH, zt, wt, hP31])
      rat := ![X 0 ^ 8 * X 2 ^ 5 * zt, X 0 ^ 6 * X 2 ^ 4 * wt, X 0 ^ 3 * X 2 ^ 3,
        X 0 * X 2 ^ 2, X 2, X 1, 1]
      rat_spec := fun j => by
        have h2 := tmh
        have hy_eq : X 0 * zt - X 0 * wt = X 0 := by
          calc X 0 * zt - X 0 * wt = (2 * hP31) * X 0 := by simp only [zt, wt]; ring
            _ = X 0 := by rw [h2, one_mul]
        revert j; refine f7f (P := fun j r => phi (jGen j) = phi (jGen 6) * r)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          simp only [phi, jGen, rY, map_mul, map_pow, map_sub, mRH2, mRH3, mRH1,
            mRH, hy_eq] <;> ring
      vars := ![aZ 6 rY, aR 6 5, aR 6 4]
      vars_spec := fun k => by
        fin_cases k
        · exact Or.inl ⟨rY, rfl, by
            have h2 := tmh
            simp only [phi, rY, map_sub, mRH1, mRH]
            calc X 0 * zt - X 0 * wt = (2 * hP31) * X 0 := by simp only [zt, wt]; ring
              _ = X 0 := by rw [h2, one_mul]⟩
        · exact Or.inr ⟨5, rfl, rfl⟩
        · exact Or.inr ⟨4, rfl, rfl⟩
      from_u := by
        have hz : aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) *
            (1 + aZ 6 rY * aR 6 5 * aR 6 4)) = aZ 6 rZ := by
          calc aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (1 + aZ 6 rY * aR 6 5 * aR 6 4))
              = aZ 6 (algebraMap ℂ RB1 2⁻¹) *
                (aZ 6 rY + aZ 6 rY * (aZ 6 rY * aR 6 5) * aR 6 4) := by ring
            _ = aZ 6 (algebraMap ℂ RB1 2⁻¹) * aZ 6 2 * aZ 6 rZ := by
              rw [hv, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
            _ = aZ 6 rZ := by rw [hhalf, aom]
        simp only [phi, mRH2, zt, hP31, map_mul, map_pow, map_add, map_one, eval₂Hom_C,
          eval₂Hom_X', cv0, cv1, Matrix.cons_val]
        change aZ 6 rY ^ 3 * aR 6 4 * (aZ 6 (algebraMap ℂ RB1 2⁻¹) *
            (1 + aZ 6 rY * aR 6 5 * aR 6 4)) = aZ 6 rU
        calc aZ 6 rY ^ 3 * aR 6 4 * (aZ 6 (algebraMap ℂ RB1 2⁻¹) *
                (1 + aZ 6 rY * aR 6 5 * aR 6 4))
            = (aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (1 + aZ 6 rY * aR 6 5 * aR 6 4))) *
              aZ 6 rY ^ 2 * aR 6 4 := by ring
          _ = aZ 6 (rZ * rY ^ 2) * aR 6 4 := by
            rw [hz, aZm1, aZm4]
          _ = aZ 6 rU := hc
      from_v := by
        simp only [phi, mRH3, map_mul, eval₂Hom_X', cv0, cv1]
        exact aZm 6 5 rY rV (by simp [jGen]; ring)
      from_z := by
        simp only [phi, mRH1, zt, hP31, map_mul, map_add, map_one, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (1 + aZ 6 rY * aR 6 5 * aR 6 4)) = aZ 6 rZ
        calc aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (1 + aZ 6 rY * aR 6 5 * aR 6 4))
            = aZ 6 (algebraMap ℂ RB1 2⁻¹) *
              (aZ 6 rY + aZ 6 rY * (aZ 6 rY * aR 6 5) * aR 6 4) := by ring
          _ = aZ 6 (algebraMap ℂ RB1 2⁻¹) * aZ 6 2 * aZ 6 rZ := by
            rw [hv, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 6 rZ := by rw [hhalf, aom]
      from_w := by
        simp only [phi, mRH, wt, hP31, map_mul, map_sub, map_one, eval₂Hom_C, eval₂Hom_X',
          cv0, cv1, Matrix.cons_val]
        change aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (aZ 6 rY * aR 6 5 * aR 6 4 - 1)) = aZ 6 rW
        calc aZ 6 rY * (aZ 6 (algebraMap ℂ RB1 2⁻¹) * (aZ 6 rY * aR 6 5 * aR 6 4 - 1))
            = aZ 6 (algebraMap ℂ RB1 2⁻¹) *
              (aZ 6 rY * (aZ 6 rY * aR 6 5) * aR 6 4 - aZ 6 rY) := by ring
          _ = aZ 6 (algebraMap ℂ RB1 2⁻¹) * aZ 6 2 * aZ 6 rW := by
            rw [hv, hzp]; simp only [rY, aZm2, aZm3, aZm5]; ring
          _ = aZ 6 rW := by rw [hhalf, aom] }
def cS : ∀ i : Fin 7, ChartSpec i
  | 0 => cS0
  | 1 => cS1
  | 2 => cS2
  | 3 => cS3
  | 4 => cS4
  | 5 => cS5
  | 6 => cS6
def cSI (i : Fin 7) :
    Spec (.of P31) ≅ Spec (.of (HomogeneousLocalization.Away rP (genH i))) where
  hom := Spec.map (ofHom (cS i).toPoly)
  inv := Spec.map (ofHom (cS i).fromPoly)
  hom_inv_id := by
    rw [← sMC, ← oHC]
    have h : (cS i).toPoly.comp (cS i).fromPoly = RingHom.id P31 :=
      RingHom.ext (fun x => (cS i).ringEquiv.apply_symm_apply x)
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by
    rw [← sMC, ← oHC]
    have h : (cS i).fromPoly.comp (cS i).toPoly = RingHom.id _ :=
      RingHom.ext (fun x => (cS i).ringEquiv.symm_apply_apply x)
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
def chartι (i : Fin 7) : Spec (.of P31) ⟶ YS :=
  (cSI i).hom ≫ awayι rP (genH i) (gHm i) Nat.zero_lt_one
instance instIsOpenImmersionChart (i : Fin 7) : IsOpenImmersion (chartι i) :=
  IsOpenImmersion.comp (cSI i).hom
    (awayι rP (genH i) (gHm i) Nat.zero_lt_one)
lemma chartι_opensRange (i : Fin 7) :
    (chartι i).opensRange = Proj.basicOpen rP (genH i) :=
  (Scheme.Hom.opensRange_comp_of_isIso (cSI i).hom
    (awayι rP (genH i) (gHm i) Nat.zero_lt_one)).trans
    (Proj.opensRange_awayι rP (genH i) (gHm i) Nat.zero_lt_one)
lemma iSc : (⨆ i : Fin 7, Proj.basicOpen rP (genH i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' rP genH (fun i => ⟨1, gHm i⟩) agH
lemma cc (y : YS) :
    ∃ (i : Fin 7) (q : PrimeSpectrum P31), (chartι i).base q = y := by
  have hy : y ∈ (⨆ i : Fin 7, Proj.basicOpen rP (genH i)) := by
    rw [iSc]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  rw [← chartι_opensRange i] at hi
  exact ⟨i, hi⟩
lemma chartι_comp_fMor (i : Fin 7) :
    chartι i ≫ fMor = Spec.map (ofHom (cS i).phi) := by
  have h1 : awayι rP (genH i) (gHm i) Nat.zero_lt_one ≫ fMor =
      Spec.map (ofHom (HomogeneousLocalization.fromZeroRingHom rP
        (.powers (genH i)))) ≫ zSI.hom := by
    exact (cAs (awayι rP (genH i) (gHm i) Nat.zero_lt_one)
      (Proj.toSpecZero rP) zSI.hom).symm.trans
      (congrArg (· ≫ zSI.hom) (Proj.awayι_toSpecZero rP (genH i) (gHm i) Nat.zero_lt_one))
  have hc0 : chartι i ≫ fMor = (cSI i).hom ≫
      (Spec.map (ofHom (HomogeneousLocalization.fromZeroRingHom rP
        (.powers (genH i)))) ≫ zSI.hom) :=
    (cAs _ _ _).trans (congrArg _ h1)
  rw [hc0]
  dsimp only [cSI, zSI]
  rw [← sMC, ← sMC, ← oHC, ← oHC]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun r => (cS i).toPoly_awayZero r)))
lemma chartι_comp_pYMor (i : Fin 7) :
    chartι i ≫ pYM = Spec.map (ofHom (algebraMap ℂ P31)) := by
  rw [pYM, ← cAs, chartι_comp_fMor, pXM, ← sMC]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun c => (cS i).phi_alg c)))
lemma chartι_preimage_basicOpen (i j : Fin 7) :
    (chartι i) ⁻¹ᵁ Proj.basicOpen rP (genH j) =
      basicOpen ((cS i).rat j) := by
  ext q
  let r : PrimeSpectrum (HomogeneousLocalization.Away rP (genH i)) := (cSI i).hom.base q
  let eIso := Proj.basicOpenIsoSpec rP (genH i) (gHm i) Nat.zero_lt_one
  let pSub : ↥(Proj.basicOpen rP (genH i)) := eIso.inv.base r
  have hrp : eIso.hom.base pSub = r := by
    change (eIso.inv ≫ eIso.hom).base r = r; rw [Iso.inv_hom_id]; rfl
  have h1 : pSub.1 ∈ Proj.basicOpen rP (genH j) ↔
      r ∈ basicOpen (aR i j) := by
    have hpre := AlgebraicGeometry.ProjIsoSpecTopComponent.toSpec_preimage_basicOpen
      (𝒜 := rP) (f := genH i)
      { deg := 1
        num := ⟨genH j, gHm j⟩
        den := ⟨genH i, gHm i⟩
        den_mem := ⟨1, pow_one _⟩ }
    have hmem := Set.ext_iff.mp hpre pSub
    change pSub.1 ∈ ProjectiveSpectrum.basicOpen rP (genH j) ↔ _
    have hmk : HomogeneousLocalization.mk
        ({ deg := 1
           num := ⟨genH j, gHm j⟩
           den := ⟨genH i, gHm i⟩
           den_mem := ⟨1, pow_one _⟩ } :
          HomogeneousLocalization.NumDenSameDeg rP (.powers (genH i))) =
        aR i j := by
      rw [HomogeneousLocalization.ext_iff_val]
      simp only [aR, HomogeneousLocalization.val_mk,
        hVMk]; congr 1; exact Subtype.ext (pow_one _).symm
    have hL : (pSub ∈ Subtype.val ⁻¹'
        (ProjectiveSpectrum.basicOpen rP (genH j) : Set (ProjectiveSpectrum rP))) ↔
        pSub.1 ∈ ProjectiveSpectrum.basicOpen rP (genH j) := Iff.rfl
    have hR : (pSub ∈ (ProjIsoSpecTopComponent.toSpec rP (genH i)).hom ⁻¹'
        (basicOpen (aR i j)).1) ↔
        r ∈ basicOpen (aR i j) := by
      have hf_eq : Scheme.forgetToLocallyRingedSpace.map
          (Proj.basicOpenToSpec rP (genH i)) =
          ProjectiveSpectrum.Proj.toSpec rP (genH i) := by
        refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
        dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
        simp only [cAs, ← sMC]; rfl
      have hto : (ProjIsoSpecTopComponent.toSpec rP (genH i)).hom pSub = r := by
        rw [← hrp]; dsimp only [eIso]; rw [Proj.basicOpenIsoSpec_hom]
        exact (ProjectiveSpectrum.Proj.toSpec_base_apply_eq rP pSub).symm.trans
          (congrArg (fun φ => φ.base.hom pSub) hf_eq).symm
      exact Iff.of_eq (congrArg (· ∈ (basicOpen (aR i j)).1) hto)
    rw [hmk] at hmem
    exact hL.symm.trans (hmem.symm.trans hR)
  change (chartι i).base q ∈ Proj.basicOpen rP (genH j) ↔ (cS i).rat j ∉ q.asIdeal
  exact h1.trans (not_congr ((cS i).toPoly_awayRatio j ▸ Iff.rfl))
lemma spY : Smooth pYM := by
  let fA : Spec (.of P31) ⟶ Spec (.of ℂ) := Spec.map (ofHom (algebraMap ℂ P31))
  have hsm : Algebra.Smooth ℂ P31 :=
    { formallySmooth := inferInstance
      finitePresentation := inferInstance }
  have hfA : Smooth fA := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.smooth_algebraMap (R := ℂ) (S := P31)).mpr hsm
  let cov : Scheme.OpenCover.{0} YS :=
    { I₀ := Fin 7
      X := fun _ => Spec (.of P31)
      f := chartι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y => by obtain ⟨i, q, hq⟩ := cc y; exact ⟨i, q, hq⟩, inferInstance⟩ }
  exact (HasRingHomProperty.iff_of_source_openCover (P := @AlgebraicGeometry.Smooth.{0}) cov).mpr
    (fun i => (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{0})).mp
      (by change AlgebraicGeometry.Smooth (chartι i ≫ pYM); rw [chartι_comp_pYMor]; exact hfA))
lemma asr (y : YS) :
    IsRegularLocalRing (YS.presheaf.stalk y) := by
  obtain ⟨i, q, rfl⟩ := cc y
  have _ : q.asIdeal.IsPrime := q.isPrime
  have hreg_loc : IsRegularLocalRing (AtPrime q.asIdeal) :=
    (isRegularRing_iff.mp (inferInstance : IsRegularRing P31)) q.asIdeal
  let _ : Algebra P31 ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q) :=
    (StructureSheaf.toStalk P31 q).hom.toAlgebra
  have _ : IsLocalization.AtPrime ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q)
      q.asIdeal := StructureSheaf.IsLocalization.to_stalk P31 q
  let e1 : ((Spec (.of P31)).presheaf.stalk (q : Spec (.of P31))) ≃+*
      AtPrime q.asIdeal :=
    (IsLocalization.algEquiv q.asIdeal.primeCompl
      ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q)
      (AtPrime q.asIdeal)).toRingEquiv
  have _ : IsIso ((chartι i).stalkMap q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (chartι i))).2 q
  let e2 : YS.presheaf.stalk ((chartι i).base q) ≃+*
      (Spec (.of P31)).presheaf.stalk (q : Spec (.of P31)) :=
    (asIso ((chartι i).stalkMap q)).commRingCatIsoToRingEquiv
  exact @IsRegularLocalRing.of_ringEquiv _ _ hreg_loc _ inferInstance (e1.symm.trans e2.symm)
lemma iIY : IsIntegral YS := by
  let genP3 : PrimeSpectrum P31 := ⟨⊥, Ideal.isPrime_bot⟩
  let ηY : YS := (chartι 0).base genP3
  have hrat0_ne : ∀ j : Fin 7, (cS 0).rat j ≠ 0 := fun j => p3n _ ![2, 1, 1] (by
      fin_cases j <;> simp [cS, cS0] <;> norm_num)
  have hη_mem : ∀ j : Fin 7, ηY ∈ Proj.basicOpen rP (genH j) := fun j => by
    change genP3 ∈ (chartι 0) ⁻¹ᵁ Proj.basicOpen rP (genH j)
    rw [chartι_preimage_basicOpen]
    exact hrat0_ne j
  have hirr : IrreducibleSpace YS :=
    { isPreirreducible_univ := fun U V hU hV ⟨yU, hyU⟩ ⟨yV, hyV⟩ => by
        obtain ⟨iU, qU, rfl⟩ := cc yU
        obtain ⟨iV, qV, rfl⟩ := cc yV
        have hgen_mem : ∀ {W : Set (Spec (.of P31))}, IsOpen W → W.Nonempty → genP3 ∈ W := by
          intro W hW ⟨r, hr⟩
          by_contra hng
          exact (((PrimeSpectrum.le_iff_specializes genP3 r).mp
            (bot_le : genP3.asIdeal ≤ r.asIdeal)).mem_closed hW.isClosed_compl hng) hr
        have hq_bot : ∀ (k : Fin 7) (qη : PrimeSpectrum P31),
            (chartι k).base qη = ηY → qη = genP3 := fun k qη hqη =>
          PrimeSpectrum.ext (le_bot_iff.mp (fun f hf => by
            by_contra hf0
            have h0open : IsOpen ((chartι 0).base ⁻¹'
                ((chartι k).base '' (basicOpen f : Set (PrimeSpectrum P31)))) :=
              ((chartι k).isOpenEmbedding.isOpenMap _ (basicOpen f).2).preimage
                (chartι 0).continuous
            have hr0_ne : (cS k).rat 0 ≠ 0 := by
              have hq0 : qη ∈ (chartι k) ⁻¹ᵁ Proj.basicOpen rP (genH 0) := by
                change (chartι k).base qη ∈ Proj.basicOpen rP (genH 0)
                rw [hqη]; exact hη_mem 0
              rw [chartι_preimage_basicOpen] at hq0
              exact fun h => hq0 (h ▸ qη.asIdeal.zero_mem)
            have hne_bo :
                (basicOpen (f * (cS k).rat 0) : Set (PrimeSpectrum P31)).Nonempty :=
              Set.nonempty_iff_ne_empty.mpr fun hb => mul_ne_zero hf0 hr0_ne
                  ((PrimeSpectrum.basicOpen_eq_bot_iff (f * (cS k).rat 0)).mp
                    (SetLike.coe_injective hb)).eq_zero
            rcases hne_bo with ⟨r, hr⟩
            have hrf : r ∈ basicOpen f := fun h => hr (r.asIdeal.mul_mem_right _ h)
            obtain ⟨r', hr'⟩ : (chartι k).base r ∈ (chartι 0).opensRange := by
              rw [chartι_opensRange]; change r ∈ (chartι k) ⁻¹ᵁ Proj.basicOpen rP (genH 0)
              rw [chartι_preimage_basicOpen]; exact fun h => hr (r.asIdeal.mul_mem_left _ h)
            obtain ⟨r₂, hrf₂, heq⟩ := hgen_mem h0open ⟨r', r, hrf, hr'.symm⟩
            exact hrf₂ ((chartι k).isOpenEmbedding.injective (heq.trans hqη.symm) ▸ hf)))
        have hηU : ηY ∈ U := by
          obtain ⟨qη, hqη⟩ : ηY ∈ (chartι iU).opensRange := by
            rw [chartι_opensRange]; exact hη_mem iU
          rw [← hqη, hq_bot iU qη hqη]
          exact hgen_mem (hU.preimage (chartι iU).base.hom.continuous) ⟨qU, hyU.2⟩
        have hηV : ηY ∈ V := by
          obtain ⟨qη, hqη⟩ : ηY ∈ (chartι iV).opensRange := by
            rw [chartι_opensRange]; exact hη_mem iV
          rw [← hqη, hq_bot iV qη hqη]
          exact hgen_mem (hV.preimage (chartι iV).base.hom.continuous) ⟨qV, hyV.2⟩
        exact ⟨ηY, Set.mem_univ ηY, hηU, hηV⟩
      toNonempty := ⟨ηY⟩ }
  have _ : AlgebraicGeometry.IsReduced YS := @isReduced_of_isReduced_stalk YS (fun y => by
      obtain ⟨i, q, rfl⟩ := cc y
      have _ : q.asIdeal.IsPrime := q.isPrime
      let _ : Algebra P31 ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q) :=
        (StructureSheaf.toStalk P31 q).hom.toAlgebra
      have _ : IsLocalization.AtPrime
          ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q) q.asIdeal :=
        StructureSheaf.IsLocalization.to_stalk P31 q
      let e1 : ((Spec (.of P31)).presheaf.stalk (q : Spec (.of P31))) ≃+*
          AtPrime q.asIdeal :=
        (IsLocalization.algEquiv q.asIdeal.primeCompl
          ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q)
          (AtPrime q.asIdeal)).toRingEquiv
      have _ : IsIso ((chartι i).stalkMap q) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (chartι i))).2 q
      let e2 : YS.presheaf.stalk ((chartι i).base q) ≃+*
          (Spec (.of P31)).presheaf.stalk (q : Spec (.of P31)) :=
        (asIso ((chartι i).stalkMap q)).commRingCatIsoToRingEquiv
      have _ : IsDomain (YS.presheaf.stalk ((chartι i).base q)) :=
        MulEquiv.isDomain (AtPrime q.asIdeal) (e2.trans e1).toMulEquiv
      infer_instance)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced YS).mpr ⟨hirr, inferInstance⟩
lemma rBr {T : Type} [CommRing T] (f₁ f₂ : RB1 →+* T)
    (hc : ∀ c : ℂ, f₁ (algebraMap ℂ RB1 c) = f₂ (algebraMap ℂ RB1 c))
    (hu : f₁ rU = f₂ rU) (hv : f₁ rV = f₂ rV) (hz : f₁ rZ = f₂ rZ) (hw : f₁ rW = f₂ rW)
    (r : RB1) : f₁ r = f₂ r := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c => exact hc c
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
  | mul_X a k ha =>
    simp only [map_mul] at ha ⊢; rw [ha]; congr 1
    fin_cases k
    · exact hu
    · exact hv
    · exact hz
    · exact hw
lemma iIf (g : RB1) (hg0 : g ≠ 0) (i : Fin 7)
    (vL : Fin 3 → Away g)
    (hvL_spec : ∀ k : Fin 3, (∃ r : RB1, (cS i).vars k = aZ i r ∧ vL k = algebraMap RB1 _ r) ∨
      (∃ j : Fin 7, (cS i).vars k = aR i j ∧
        algebraMap RB1 _ (jGen i) * vL k = algebraMap RB1 _ (jGen j)))
    (huL : eval₂Hom ((algebraMap RB1 _).comp (algebraMap ℂ RB1)) vL
      ((cS i).phi rU) = algebraMap RB1 _ rU)
    (hvL : eval₂Hom ((algebraMap RB1 _).comp (algebraMap ℂ RB1)) vL
      ((cS i).phi rV) = algebraMap RB1 _ rV)
    (hzL : eval₂Hom ((algebraMap RB1 _).comp (algebraMap ℂ RB1)) vL
      ((cS i).phi rZ) = algebraMap RB1 _ rZ)
    (hwL : eval₂Hom ((algebraMap RB1 _).comp (algebraMap ℂ RB1)) vL
      ((cS i).phi rW) = algebraMap RB1 _ rW) :
    IsIso (fMor ∣_ basicOpen g) := by
  set S := cS i
  let ψ : P31 →+* Away g := eval₂Hom ((algebraMap RB1 _).comp (algebraMap ℂ RB1)) vL
  have hψ_phi : ∀ r : RB1, ψ (S.phi r) = algebraMap RB1 (Away g) r :=
    rBr (ψ.comp S.phi) (algebraMap RB1 (Away g))
      (fun c => by
        change ψ (S.phi (algebraMap ℂ RB1 c)) = algebraMap RB1 _ (algebraMap ℂ RB1 c)
        rw [S.phi_alg c]; exact e2C _ _ c)
      huL hvL hzL hwL
  have hdiv_g : ∀ j : Fin 7, ∃ (m : ℕ) (a : RB1), g ^ m * jGen j = jGen i * a := fun j => by
    have h1 := congr_arg ψ (S.rat_spec j)
    rw [map_mul, hψ_phi, hψ_phi] at h1
    obtain ⟨⟨a, _, m, rfl⟩, ha⟩ := IsLocalization.mk'_surjective (powers g) (S :=
        Away g) (ψ (S.rat j))
    rw [← ha] at h1
    have h2 : algebraMap RB1 (Away g) (g ^ m * jGen j) =
        algebraMap RB1 (Away g) (jGen i * a) := by
      simp only [map_mul]
      rw [h1, mul_left_comm]
      exact congrArg (algebraMap RB1 (Away g) (jGen i) * ·)
        (IsLocalization.mk'_spec' (Away g) a (⟨g ^ m, m, rfl⟩ : powers g))
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (powers g) _).mp h2
    exact ⟨m, a, mul_left_cancel₀ (pow_ne_zero k hg0) (by linear_combination hk)⟩
  have hle_chart : fMor ⁻¹ᵁ basicOpen g ≤ Proj.basicOpen rP (genH i) := by
    intro y hy
    obtain ⟨j, q, rfl⟩ := cc y
    have hgj : (cS j).phi g ∉ q.asIdeal := by
      have hy' : q ∈ (chartι j ≫ fMor) ⁻¹ᵁ basicOpen g := hy
      rw [chartι_comp_fMor] at hy'
      exact hy'
    obtain ⟨m, a, hma⟩ := hdiv_g j
    change q ∈ (chartι j) ⁻¹ᵁ Proj.basicOpen rP (genH i)
    rw [chartι_preimage_basicOpen]
    intro hri
    have hphi := congr_arg (cS j).phi hma
    rw [map_mul, map_pow, map_mul, (cS j).rat_spec i] at hphi
    have hcancel : (cS j).phi g ^ m = (cS j).rat i * (cS j).phi a :=
      mul_left_cancel₀ (cS j).phi_ne (by linear_combination hphi)
    have hmem : (cS j).phi g ^ m ∈ q.asIdeal := hcancel ▸ q.asIdeal.mul_mem_right _ hri
    exact hgj (q.isPrime.mem_of_pow_mem m hmem)
  let toLg : Away (S.phi g) →+* Away g := IsLocalization.Away.lift (S.phi g) (by
      rw [hψ_phi g]; exact IsLocalization.Away.algebraMap_isUnit g)
  have hfrom_u : ∀ y : powers g,
      IsUnit (((algebraMap P31 (Away (S.phi g))).comp S.phi) y) := by
    rintro ⟨_, m, rfl⟩
    simp only [rAp, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S.phi g)
      (S := Away (S.phi g))).pow m
  let fromLg : Away g →+* Away (S.phi g) :=
    IsLocalization.lift (M := powers g) hfrom_u
  have hfrom_eq : ∀ r : RB1, fromLg (algebraMap RB1 (Away g) r) =
      algebraMap P31 (Away (S.phi g)) (S.phi r) := fun r =>
    IsLocalization.lift_eq (M := powers g) hfrom_u r
  have hcomp1 : toLg.comp fromLg = RingHom.id (Away g) := by
    apply IsLocalization.ringHom_ext (powers g)
    refine RingHom.ext fun r => ?_
    simp only [rAp, RingHom.id_apply, hfrom_eq]
    exact (IsLocalization.Away.lift_eq (S.phi g) _ (S.phi r)).trans (hψ_phi r)
  have hcomp2 : fromLg.comp toLg = RingHom.id (Away (S.phi g)) := by
    apply IsLocalization.ringHom_ext (powers (S.phi g))
    apply MvPolynomial.ringHom_ext'
    · ext c
      simp only [rAp, RingHom.id_apply, toLg, IsLocalization.Away.lift_eq, ψ, eval₂Hom_C]
      change fromLg (algebraMap RB1 _ (algebraMap ℂ RB1 c)) = _
      rw [hfrom_eq, S.phi_alg]
    · intro k
      simp only [rAp, RingHom.id_apply, toLg, IsLocalization.Away.lift_eq, ψ, eval₂Hom_X']
      rcases hvL_spec k with ⟨r, hvk, hrk⟩ | ⟨j, hvk, hjk⟩
      · have hXr : S.phi r = X k := by
          have := congr_arg S.toPoly hvk
          rw [S.toPoly_awayZero] at this
          rcases S.vars_spec k with ⟨r', hv', hr'⟩ | ⟨j', hv', hj'⟩
          · rw [← this, hv', S.toPoly_awayZero, hr']
          · rw [← this, hv', S.toPoly_awayRatio, hj']
        rw [hrk]
        change fromLg (algebraMap RB1 _ r) = _
        rw [hfrom_eq, hXr]
      · have hXj : S.rat j = X k := by
          have := congr_arg S.toPoly hvk
          rw [S.toPoly_awayRatio] at this
          rcases S.vars_spec k with ⟨r', hv', hr'⟩ | ⟨j', hv', hj'⟩
          · rw [← this, hv', S.toPoly_awayZero, hr']
          · rw [← this, hv', S.toPoly_awayRatio, hj']
        have hmul_eq := congr_arg fromLg hjk
        rw [map_mul, hfrom_eq, hfrom_eq] at hmul_eq
        rw [S.rat_spec j, hXj, map_mul] at hmul_eq
        have hpg0 : S.phi g ≠ 0 := fun hpg => by
          have h1 : algebraMap RB1 (Away g) g = 0 :=
            (hψ_phi g).symm.trans ((congr_arg ψ hpg).trans ψ.map_zero)
          exact hg0 (IsLocalization.injective (Away g)
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg0))
            (h1.trans (map_zero _).symm))
        have hinj : Function.Injective (algebraMap P31 (Away (S.phi g))) :=
          IsLocalization.injective (Away (S.phi g))
            (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hpg0))
        exact mul_left_cancel₀ (fun h0 => S.phi_ne (hinj (by rwa [map_zero]))) hmul_eq
  have _ : IsIso (Spec.map (ofHom fromLg)) := ⟨Spec.map (ofHom toLg),
      by rw [← sMC, ← oHC, hcomp2]; exact Spec.map_id _,
      by rw [← sMC, ← oHC, hcomp1]; exact Spec.map_id _⟩
  let Ug : XS.Opens := basicOpen g
  have _ : IsIso ((chartι i ≫ fMor) ∣_ Ug) := by
    rw [chartι_comp_fMor]
    let φS := Spec.map (ofHom S.phi)
    have hrange_g : Set.range (Spec.map (ofHom
        (algebraMap RB1 (Away g)))).base = (Ug : Set XS) :=
      PrimeSpectrum.localization_away_comap_range (Away g) g
    let pG : Spec (.of (Away g)) ⟶ (Ug : Scheme.{0}) := IsOpenImmersion.lift Ug.ι
        (Spec.map (ofHom (algebraMap RB1 (Away g))))
        (by rw [Scheme.Opens.range_ι, hrange_g])
    have _ : IsIso pG := (isIso_iff_isOpenImmersion_and_epi_base pG).mpr
        ⟨inferInstance, (TopCat.epi_iff_surjective pG.base).mpr fun ⟨q, hq⟩ => by
          have hq' : q ∈ (Ug : Set XS) := hq
          rw [← hrange_g] at hq'
          rcases hq' with ⟨r, rfl⟩
          exact ⟨r, Subtype.ext (show (pG ≫ Ug.ι).base r = _ by rw [IsOpenImmersion.lift_fac])⟩⟩
    let Vg : (Spec (.of P31)).Opens := φS ⁻¹ᵁ Ug
    have hrange_pg : Set.range (Spec.map (ofHom
        (algebraMap P31 (Away (S.phi g))))).base = (Vg : Set _) :=
      PrimeSpectrum.localization_away_comap_range (Away (S.phi g)) (S.phi g)
    let pPG : Spec (.of (Away (S.phi g))) ⟶ (Vg : Scheme.{0}) := IsOpenImmersion.lift Vg.ι
        (Spec.map (ofHom (algebraMap P31 (Away (S.phi g)))))
        (by rw [Scheme.Opens.range_ι, hrange_pg])
    have _ : IsIso pPG := (isIso_iff_isOpenImmersion_and_epi_base pPG).mpr
        ⟨inferInstance, (TopCat.epi_iff_surjective pPG.base).mpr fun ⟨q, hq⟩ => by
          have hq' : q ∈ (Vg : Set _) := hq
          rw [← hrange_pg] at hq'
          rcases hq' with ⟨r, rfl⟩
          exact ⟨r, Subtype.ext (show (pPG ≫ Vg.ι).base r = _ by rw [IsOpenImmersion.lift_fac])⟩⟩
    have hsq : pPG ≫ (φS ∣_ Ug) = Spec.map (ofHom fromLg) ≫ pG := (cancel_mono Ug.ι).mp (by
        rw [cAs, cAs, morphismRestrict_ι, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac_assoc, ← sMC, ← sMC,
          ← oHC, ← oHC]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => (hfrom_eq r).symm)))
    have _ : IsIso (pPG ≫ (φS ∣_ Ug)) := by rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_left pPG (φS ∣_ Ug)
  have _ : IsIso (chartι i ∣_ (fMor ⁻¹ᵁ Ug)) :=
    (isIso_iff_isOpenImmersion_and_epi_base (chartι i ∣_ (fMor ⁻¹ᵁ Ug))).mpr
      ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr fun ⟨y, hy⟩ => by
        obtain ⟨q, hq⟩ : y ∈ (chartι i).opensRange := by
          rw [chartι_opensRange]; exact hle_chart hy
        have hq_mem : q ∈ (chartι i) ⁻¹ᵁ (fMor ⁻¹ᵁ Ug) := by
          change (chartι i).base q ∈ fMor ⁻¹ᵁ Ug; rwa [hq]
        refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
        change ((chartι i ∣_ (fMor ⁻¹ᵁ Ug)) ≫ (fMor ⁻¹ᵁ Ug).ι).base ⟨q, hq_mem⟩ = y
        rw [morphismRestrict_ι]; exact hq⟩
  let ePre : ((chartι i) ⁻¹ᵁ (fMor ⁻¹ᵁ Ug) : Scheme.{0}) ≅
      ((chartι i ≫ fMor) ⁻¹ᵁ Ug : Scheme.{0}) :=
    (Spec (.of P31)).isoOfEq rfl
  have hcomp_res : (chartι i ∣_ (fMor ⁻¹ᵁ Ug)) ≫ (fMor ∣_ Ug) =
      ePre.hom ≫ ((chartι i ≫ fMor) ∣_ Ug) :=
    (cancel_mono Ug.ι).mp (by
      have he0 : ePre.hom ≫ ((chartι i ≫ fMor) ⁻¹ᵁ Ug).ι =
          ((chartι i) ⁻¹ᵁ (fMor ⁻¹ᵁ Ug)).ι := Scheme.isoOfEq_hom_ι _ _
      rw [cAs, cAs, morphismRestrict_ι, morphismRestrict_ι,
        morphismRestrict_ι_assoc, ← cAs ePre.hom, he0])
  have _ : IsIso ((chartι i ∣_ (fMor ⁻¹ᵁ Ug)) ≫ (fMor ∣_ Ug)) := by
    rw [hcomp_res]; infer_instance
  exact IsIso.of_isIso_comp_left (chartι i ∣_ (fMor ⁻¹ᵁ Ug)) (fMor ∣_ Ug)
def fC : Fin 5 → RB1
  | 0 => rU
  | 1 => rV
  | 2 => rZ * rY
  | 3 => rZ * (rZ + rW)
  | 4 => rW * (rZ ^ 2 - rW ^ 2)
lemma fCc (p : PrimeSpectrum RB1) (hp : p ≠ x0Pt) :
    ∃ m : Fin 5, p ∈ basicOpen (fC m) := by
  by_contra hall
  push Not at hall
  have h0 : rU ∈ p.asIdeal := Classical.not_not.mp (hall 0)
  have h1 : rV ∈ p.asIdeal := Classical.not_not.mp (hall 1)
  have h2 : rZ * (rZ - rW) ∈ p.asIdeal := Classical.not_not.mp (hall 2)
  have h3 : rZ * (rZ + rW) ∈ p.asIdeal := Classical.not_not.mp (hall 3)
  have h4 : rW * (rZ ^ 2 - rW ^ 2) ∈ p.asIdeal := Classical.not_not.mp (hall 4)
  have h2z2 : (2 : RB1) * rZ ^ 2 ∈ p.asIdeal := by
    convert p.asIdeal.add_mem h2 h3 using 1; ring
  have h2u : IsUnit (2 : RB1) := by
    rw [show (2 : RB1) = algebraMap ℂ RB1 2 from (map_ofNat _ 2).symm]
    exact (IsUnit.mk0 (2 : ℂ) (by norm_num)).map _
  have hz : rZ ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 2
    ((p.isPrime.mem_or_mem h2z2).resolve_left (fun h => p.isPrime.ne_top
      (p.asIdeal.eq_top_of_isUnit_mem h h2u)))
  have hw3 : rW ^ 3 ∈ p.asIdeal := by
    have := p.asIdeal.sub_mem (p.asIdeal.mul_mem_left rW (p.asIdeal.pow_mem_of_mem hz 2 (by
      omega))) h4
    convert this using 1; ring
  have hw : rW ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 3 hw3
  have hle : oIR ≤ p.asIdeal := by
    rw [oIR1, Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact h0
    · exact h1
    · exact hz
    · exact hw
  exact hp (PrimeSpectrum.ext (originIdealR_isMaximal.eq_of_le p.isPrime.ne_top hle).symm)
def aMR1 (g r : RB1) (k : ℕ) : Away g := mk' (Away g) r (⟨g ^ k, k, rfl⟩ : powers g)
lemma aMR (g : RB1) (k : ℕ) (r : RB1) :
    algebraMap RB1 (Away g) g ^ k * aMR1 g r k =
      algebraMap RB1 (Away g) r := by
  dsimp only [aMR1]
  have h := IsLocalization.mk'_spec' (Away g) r (⟨g ^ k, k, rfl⟩ : powers g)
  simpa only [map_pow] using h
lemma aMR2 (g : RB1) :
    algebraMap RB1 (Away g) (algebraMap ℂ RB1 (2⁻¹ : ℂ)) *
      algebraMap RB1 (Away g) 2 = 1 := by
  rw [← map_mul, show (2 : RB1) = algebraMap ℂ RB1 2 from (map_ofNat (algebraMap ℂ RB1) 2).symm,
    ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, map_one]
lemma iIf3 :
    IsIso (fMor ∣_ basicOpen (rU : RB1)) := by
  let g := rU
  refine iIf g rUn 0
    ![algebraMap RB1 _ rU, aMR1 g rW 1, aMR1 g rZ 2]
    (fun k => by
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cv0, cv1,
          Matrix.cons_val]
      · exact Or.inl ⟨rU, rfl, rfl⟩
      · exact Or.inr ⟨1, rfl, by
          simp only [jGen, map_pow, map_mul]
          have := aMR g 1 rW
          simp only [g, pow_one] at this
          linear_combination algebraMap RB1 (Away g) rU ^ 4 * this⟩
      · exact Or.inr ⟨2, rfl, by
          simp only [jGen, map_pow, map_mul]
          have := aMR g 2 rZ
          linear_combination algebraMap RB1 (Away g) rU ^ 3 * this⟩)
    (by simp [cS, cS0, mRH2])
    (by
      simp only [cS, cS0, mRH3, map_mul, map_pow, map_sub, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
      have hw := aMR g 1 rW; simp only [g, pow_one] at hw
      have hz := aMR g 2 rZ; simp only [g] at hz
      have huv := congrArg (algebraMap RB1 (Away g)) rUe
      simp only [map_mul, map_sub, map_pow] at huv
      apply (IsLocalization.Away.algebraMap_isUnit g (S := Away g)).mul_right_injective
      dsimp only
      change algebraMap RB1 _ rU * _ = algebraMap RB1 _ rU * algebraMap RB1 _ rV
      rw [huv]
      calc algebraMap RB1 _ rU * (algebraMap RB1 _ rU ^ 3 * aMR1 g rZ 2 *
            (algebraMap RB1 _ rU ^ 2 * aMR1 g rZ 2 ^ 2 -
              aMR1 g rW 1 ^ 2))
          = (algebraMap RB1 _ rU ^ 2 * aMR1 g rZ 2) *
            ((algebraMap RB1 _ rU ^ 2 * aMR1 g rZ 2) ^ 2 -
              (algebraMap RB1 _ rU * aMR1 g rW 1) ^ 2) := by ring
        _ = _ := by rw [hz, hw])
    (by
      simp only [cS, cS0, mRH1, map_mul, map_pow, eval₂Hom_X', cv0, Matrix.cons_val]
      exact aMR g 2 rZ)
    (by
      simp only [cS, cS0, mRH, map_mul, eval₂Hom_X', cv0, cv1]
      simpa [pow_one] using aMR g 1 rW)
lemma iIf4 :
    IsIso (fMor ∣_ basicOpen (rV : RB1)) := by
  let g := rV
  have h1 := aMR g 1 rY; simp only [g, pow_one] at h1
  have h2 := aMR g 2 (rZ + rW); simp only [g] at h2
  have huv : algebraMap RB1 (Away g) rU * algebraMap RB1 (Away g) rV =
      algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY *
        algebraMap RB1 (Away g) (rZ + rW) := by
    simp only [← map_mul]
    exact congrArg (algebraMap RB1 (Away g)) (by rw [rUe]; simp only [rY]; ring)
  have hzt : algebraMap RB1 (Away g) rV * (algebraMap RB1 (Away g) (algebraMap ℂ RB1 2⁻¹) *
        (aMR1 g rY 1 + algebraMap RB1 (Away g) rV * aMR1 g (rZ + rW) 2)) =
      algebraMap RB1 (Away g) rZ := by
    calc _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) * (algebraMap RB1 _ rV * aMR1 g rY 1 +
            algebraMap RB1 _ rV ^ 2 * aMR1 g (rZ + rW) 2) := by ring
      _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) * algebraMap RB1 _ 2 *
          algebraMap RB1 _ rZ := by
        rw [h1, h2]; simp only [rY, map_sub, map_add, map_ofNat]; ring
      _ = _ := by rw [aMR2 g, one_mul]
  have hwt : algebraMap RB1 (Away g) rV * (algebraMap RB1 (Away g) (algebraMap ℂ RB1 2⁻¹) *
        (algebraMap RB1 (Away g) rV * aMR1 g (rZ + rW) 2 -
          aMR1 g rY 1)) =
      algebraMap RB1 (Away g) rW := by
    calc _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) *
          (algebraMap RB1 _ rV ^ 2 * aMR1 g (rZ + rW) 2 -
            algebraMap RB1 _ rV * aMR1 g rY 1) := by ring
      _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) * algebraMap RB1 _ 2 *
          algebraMap RB1 _ rW := by
        rw [h1, h2]; simp only [rY, map_sub, map_add, map_ofNat]; ring
      _ = _ := by rw [aMR2 g, one_mul]
  refine iIf g rVn 5
    ![algebraMap RB1 _ rV, aMR1 g rY 1, aMR1 g (rZ + rW) 2]
    (fun k => by
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cv0, cv1,
          Matrix.cons_val]
      · exact Or.inl ⟨rV, rfl, rfl⟩
      · exact Or.inr ⟨6, rfl, by
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rZ ^ 4 * algebraMap RB1 (Away g) rY ^ 2 * h1⟩
      · exact Or.inr ⟨4, rfl, by
          apply (IsLocalization.Away.algebraMap_isUnit g (S := Away g)).mul_left_injective
          dsimp only
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rZ ^ 4 *
            algebraMap RB1 (Away g) rY ^ 2 * h2 -
            algebraMap RB1 (Away g) rZ ^ 3 *
            algebraMap RB1 (Away g) rY * huv⟩)
    (by
      simp only [cS, cS5, mRH2, hP31, map_mul, map_pow, map_add, eval₂Hom_C, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, rAp]
      apply (IsLocalization.Away.algebraMap_isUnit g (S := Away g)).mul_left_injective
      dsimp only
      linear_combination algebraMap RB1 (Away g) rV ^ 3 * aMR1 g rY 1 * aMR1 g (rZ + rW) 2 * hzt +
        algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rV ^ 2 * aMR1 g (rZ + rW) 2 * h1 +
        algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY * h2 - huv)
    (by simp [cS, cS5, mRH3])
    (by
      simp only [cS, cS5, mRH1, hP31, map_mul, map_add, eval₂Hom_C, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, rAp]
      exact hzt)
    (by
      simp only [cS, cS5, mRH, hP31, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, rAp]
      exact hwt)
lemma iIf5 :
    IsIso (fMor ∣_ basicOpen (rZ * rY : RB1)) := by
  let g : RB1 := rZ * rY
  have hg0 : g ≠ 0 := mul_ne_zero rZn rYn
  let v1 := aMR1 g (rV * rZ) 1
  let v2 := aMR1 g (rU * rZ) 2
  have h1 : algebraMap RB1 (Away g) rY * v1 =
      algebraMap RB1 (Away g) rV := by
    have hm := aMR g 1 (rV * rZ); simp only [g, pow_one, map_mul] at hm
    have hgu : IsUnit (algebraMap RB1 (Away g) rZ *
        algebraMap RB1 (Away g) rY) := by
      rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit g (S := Away g)
    have hz_unit : IsUnit (algebraMap RB1 (Away g) rZ) := isUnit_of_mul_isUnit_left hgu
    exact hz_unit.mul_left_injective (by linear_combination hm)
  have h2 : algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY ^ 2 * v2 =
      algebraMap RB1 (Away g) rU := by
    have hm := aMR g 2 (rU * rZ); simp only [g, map_mul] at hm
    have hz_unit : IsUnit (algebraMap RB1 (Away g) rZ) := isUnit_of_mul_isUnit_left (by
        have hg_u : IsUnit (algebraMap RB1 (Away g) g) :=
          IsLocalization.Away.algebraMap_isUnit g (S := Away g)
        rwa [map_mul] at hg_u)
    exact hz_unit.mul_left_injective (by linear_combination hm)
  have huv : algebraMap RB1 (Away g) rU * algebraMap RB1 (Away g) rV =
      algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY *
        algebraMap RB1 (Away g) (rZ + rW) := by
    simp only [← map_mul]
    exact congrArg (algebraMap RB1 (Away g)) (by rw [rUe]; simp only [rY]; ring)
  have habc : algebraMap RB1 (Away g) rY ^ 2 * v1 * v2 =
      algebraMap RB1 (Away g) (rZ + rW) := by
    apply (IsLocalization.Away.algebraMap_isUnit g (S := Away g)).mul_left_injective
    simp only [g, map_mul]
    linear_combination algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY ^ 2 * v2 * h1 +
      algebraMap RB1 (Away g) rV * h2 + huv
  have hzt : algebraMap RB1 (Away g) rY * (algebraMap RB1 (Away g) (algebraMap ℂ RB1 2⁻¹) *
        (1 + algebraMap RB1 (Away g) rY * v1 * v2)) =
      algebraMap RB1 (Away g) rZ := by
    calc _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) *
          (algebraMap RB1 _ rY + algebraMap RB1 _ rY ^ 2 * v1 * v2) := by ring
      _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) * algebraMap RB1 _ 2 *
          algebraMap RB1 _ rZ := by
        rw [habc]; simp only [rY, map_sub, map_add, map_ofNat]; ring
      _ = _ := by rw [aMR2 g, one_mul]
  have hwt : algebraMap RB1 (Away g) rY * (algebraMap RB1 (Away g) (algebraMap ℂ RB1 2⁻¹) *
        (algebraMap RB1 (Away g) rY * v1 * v2 - 1)) =
      algebraMap RB1 (Away g) rW := by
    calc _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) *
          (algebraMap RB1 _ rY ^ 2 * v1 * v2 - algebraMap RB1 _ rY) := by ring
      _ = algebraMap RB1 _ (algebraMap ℂ RB1 2⁻¹) * algebraMap RB1 _ 2 *
          algebraMap RB1 _ rW := by
        rw [habc]; simp only [rY, map_sub, map_add, map_ofNat]; ring
      _ = _ := by rw [aMR2 g, one_mul]
  refine iIf g hg0 6 ![algebraMap RB1 _ rY, v1, v2]
    (fun k => by
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cv0, cv1,
          Matrix.cons_val]
      · exact Or.inl ⟨rY, rfl, rfl⟩
      · exact Or.inr ⟨5, rfl, by
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rZ ^ 4 * algebraMap RB1 (Away g) rY ^ 2 * h1⟩
      · exact Or.inr ⟨4, rfl, by
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rZ ^ 3 * algebraMap RB1 (Away g) rY * h2⟩)
    (by
      simp only [cS, cS6, mRH2, hP31, map_mul, map_pow, map_add, map_one, eval₂Hom_C,
        eval₂Hom_X', cv0, cv1, Matrix.cons_val,
        rAp]
      linear_combination algebraMap RB1 (Away g) rY ^ 2 * v2 * hzt + h2)
    (by
      simp only [cS, cS6, mRH3, map_mul, eval₂Hom_X', cv0, cv1]
      exact h1)
    (by
      simp only [cS, cS6, mRH1, hP31, map_mul, map_add, map_one, eval₂Hom_C, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, rAp]
      exact hzt)
    (by
      simp only [cS, cS6, mRH, hP31, map_mul, map_sub, map_one, eval₂Hom_C, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, rAp]
      exact hwt)
lemma iIf6 :
    IsIso (fMor ∣_ basicOpen (rZ * (rZ + rW) : RB1)) := by
  let g : RB1 := rZ * (rZ + rW)
  have hzp0 : rZ + rW ≠ 0 := fun h => by
    let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 1, 1, 0])
      (fun _ hp => by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
    have h1 : ev (rZ + rW) = 1 := by simp [ev, rZ, rW, mkR]
    rw [h, map_zero] at h1; exact zero_ne_one h1
  have hg0 : g ≠ 0 := mul_ne_zero rZn hzp0
  let v1 := aMR1 g (rU * (rZ + rW)) 1
  let v2 := aMR1 g (rV * rZ) 1
  have hgu : IsUnit (algebraMap RB1 (Away g) rZ *
      algebraMap RB1 (Away g) (rZ + rW)) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit g
  have h1 : algebraMap RB1 (Away g) rZ * v1 =
      algebraMap RB1 (Away g) rU := by
    have hm := aMR g 1 (rU * (rZ + rW)); simp only [g, pow_one, map_mul] at hm
    exact (isUnit_of_mul_isUnit_right hgu).mul_left_injective (by linear_combination hm)
  have h2 : algebraMap RB1 (Away g) (rZ + rW) * v2 =
      algebraMap RB1 (Away g) rV := by
    have hm := aMR g 1 (rV * rZ); simp only [g, pow_one, map_mul] at hm
    exact (isUnit_of_mul_isUnit_left hgu).mul_left_injective (by linear_combination hm)
  have huv : algebraMap RB1 (Away g) rU * algebraMap RB1 (Away g) rV =
      algebraMap RB1 (Away g) rZ * algebraMap RB1 (Away g) rY *
        algebraMap RB1 (Away g) (rZ + rW) := by
    simp only [← map_mul]
    exact congrArg (algebraMap RB1 (Away g)) (by rw [rUe]; simp only [rY]; ring)
  have hv12 : v1 * v2 = algebraMap RB1 (Away g) rY := hgu.mul_left_injective (by
      linear_combination algebraMap RB1 (Away g) (rZ + rW) * v2 * h1 +
        algebraMap RB1 (Away g) rU * h2 + huv)
  refine iIf g hg0 3 ![algebraMap RB1 _ rZ, v1, v2]
    (fun k => by
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cv0, cv1,
          Matrix.cons_val]
      · exact Or.inl ⟨rZ, rfl, rfl⟩
      · exact Or.inr ⟨2, rfl, by
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rU ^ 2 * algebraMap RB1 (Away g) rZ * h1⟩
      · exact Or.inr ⟨4, rfl, by
          apply (isUnit_of_mul_isUnit_right hgu).mul_left_injective
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rU ^ 2 *
              algebraMap RB1 (Away g) rZ ^ 2 * h2 +
            algebraMap RB1 (Away g) rU * algebraMap RB1 (Away g) rZ ^ 2 * huv⟩)
    (by
      simp only [cS, cS3, mRH2, map_mul, eval₂Hom_X', cv0, cv1]
      exact h1)
    (by
      simp only [cS, cS3, mRH3, map_mul, map_sub, map_ofNat, eval₂Hom_X',
        cv0, cv1, Matrix.cons_val, hv12]
      have hsum : 2 * algebraMap RB1 (Away g) rZ -
          algebraMap RB1 (Away g) rY =
          algebraMap RB1 (Away g) (rZ + rW) := by
        simp only [rY, map_sub, map_add]; ring
      rw [hsum, mul_comm, h2])
    (by simp [cS, cS3, mRH1])
    (by
      simp only [cS, cS3, mRH, map_sub, map_mul, eval₂Hom_X', cv0, cv1, Matrix.cons_val, hv12, rY]
      ring)
lemma iIf7 :
    IsIso (fMor ∣_ basicOpen (rW * (rZ ^ 2 - rW ^ 2) : RB1)) := by
  let g := rW * (rZ ^ 2 - rW ^ 2)
  have hzw0 : rZ ^ 2 - rW ^ 2 ≠ 0 := fun h => by
    let ev : RB1 →+* ℂ := Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 1, 1, 0])
      (fun _ hp => by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [cA21])
    have h1 : ev (rZ ^ 2 - rW ^ 2) = 1 := by simp [ev, rZ, rW, mkR]
    rw [h, map_zero] at h1; exact zero_ne_one h1
  have hg0 : g ≠ 0 := mul_ne_zero rWn hzw0
  let v1 := aMR1 g (rU * (rZ ^ 2 - rW ^ 2)) 1
  let v2 := aMR1 g rV 1
  have hgu : IsUnit (algebraMap RB1 (Away g) rW *
      algebraMap RB1 (Away g) (rZ ^ 2 - rW ^ 2)) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit g
  have h1 : algebraMap RB1 (Away g) rW * v1 =
      algebraMap RB1 (Away g) rU := by
    have hm := aMR g 1 (rU * (rZ ^ 2 - rW ^ 2)); simp only [g, pow_one, map_mul] at hm
    exact (isUnit_of_mul_isUnit_right hgu).mul_left_injective (by linear_combination hm)
  have h2 : algebraMap RB1 (Away g) rW * algebraMap RB1 (Away g) (rZ ^ 2 - rW ^ 2) * v2 =
      algebraMap RB1 (Away g) rV := by
    simpa [g, pow_one, map_mul] using aMR g 1 rV
  have huv := congrArg (algebraMap RB1 (Away g)) rUe; simp only [map_mul, map_sub, map_pow] at huv
  have hz : algebraMap RB1 (Away g) rW ^ 2 * v1 * v2 =
      algebraMap RB1 (Away g) rZ := by
    apply (isUnit_of_mul_isUnit_right hgu).mul_left_injective
    simp only [map_sub, map_pow] at h2 ⊢
    linear_combination algebraMap RB1 (Away g) rW * (algebraMap RB1 (Away g) rZ ^ 2 -
          algebraMap RB1 (Away g) rW ^ 2) * v2 * h1 +
      algebraMap RB1 (Away g) rU * h2 + huv
  refine iIf g hg0 1 ![algebraMap RB1 _ rW, v1, v2]
    (fun k => by
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cv0, cv1,
          Matrix.cons_val]
      · exact Or.inl ⟨rW, rfl, rfl⟩
      · exact Or.inr ⟨0, rfl, by
          simp only [jGen, map_mul, map_pow]
          linear_combination algebraMap RB1 (Away g) rU ^ 4 * h1⟩
      · exact Or.inr ⟨2, rfl, by
          apply (isUnit_of_mul_isUnit_right hgu).mul_left_injective
          simp only [jGen, map_mul, map_pow, map_sub] at h2 ⊢
          linear_combination algebraMap RB1 (Away g) rU ^ 4 * h2 +
            algebraMap RB1 (Away g) rU ^ 3 * huv⟩)
    (by
      simp only [cS, cS1, mRH2, map_mul, eval₂Hom_X', cv0, cv1]
      exact h1)
    (by
      simp only [cS, cS1, mRH3, map_mul, map_pow, map_sub, map_one, eval₂Hom_X', cv0, cv1,
          Matrix.cons_val]
      simp only [map_sub, map_pow] at h2
      linear_combination algebraMap RB1 (Away g) rW * v2 *
        (algebraMap RB1 (Away g) rW ^ 2 * v1 * v2 + algebraMap RB1 (Away g) rZ) * hz + h2)
    (by
      simp only [cS, cS1, mRH1, map_mul, map_pow, eval₂Hom_X', cv0, cv1, Matrix.cons_val]
      exact hz)
    (by simp [cS, cS1, mRH])
lemma iIf2 (m : Fin 5) :
    IsIso (fMor ∣_ basicOpen (fC m)) := by
  fin_cases m
  · exact iIf3
  · exact iIf4
  · exact iIf5
  · exact iIf6
  · exact iIf7
lemma iIr {A B : Scheme.{0}} (g : A ⟶ B) {U V : B.Opens} (h : V ≤ U)
    [IsIso (g ∣_ U)] : IsIso (g ∣_ V) := by
  let W : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  have _ : IsIso ((g ∣_ U) ∣_ W) := inferInstance
  let eT : V.toScheme ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq V.ι (W.ι ≫ U.ι) (by
      ext p; constructor
      · rintro ⟨⟨q, hq⟩, rfl⟩; exact ⟨⟨⟨q, h hq⟩, hq⟩, rfl⟩
      · rintro ⟨⟨⟨q, _⟩, hq⟩, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩)
  have hfb : ∀ z : ↥(g ⁻¹ᵁ U), ((g ∣_ U).base z).1 = g.base z.1 := fun z =>
    congr_arg (fun k : (g ⁻¹ᵁ U).toScheme ⟶ B => k.base z) (morphismRestrict_ι g U)
  let eS : (g ⁻¹ᵁ V).toScheme ≅ ((g ∣_ U) ⁻¹ᵁ W).toScheme :=
    IsOpenImmersion.isoOfRangeEq (g ⁻¹ᵁ V).ι (((g ∣_ U) ⁻¹ᵁ W).ι ≫ (g ⁻¹ᵁ U).ι) (by
      ext y; constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩
        have hzW : (⟨z, h hz⟩ : ↥(g ⁻¹ᵁ U)) ∈ (g ∣_ U) ⁻¹ᵁ W := by
          change ((g ∣_ U).base ⟨z, h hz⟩).1 ∈ V; rwa [hfb]
        exact ⟨⟨⟨z, h hz⟩, hzW⟩, rfl⟩
      · rintro ⟨⟨⟨z, hzU⟩, hzW⟩, rfl⟩
        have hzV : g.base z ∈ V := by
          change ((g ∣_ U).base ⟨z, hzU⟩).1 ∈ V at hzW; rwa [hfb] at hzW
        exact ⟨⟨z, hzV⟩, rfl⟩)
  have hcomm : (g ∣_ V) ≫ eT.hom = eS.hom ≫ ((g ∣_ U) ∣_ W) := by
    rw [← cancel_mono (W.ι ≫ U.ι), cAs, cAs,
      IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι, ← cAs ((g ∣_ U) ∣_ W),
      morphismRestrict_ι, cAs, morphismRestrict_ι, ← cAs ((g ∣_ U) ⁻¹ᵁ W).ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  have _ : IsIso ((g ∣_ V) ≫ eT.hom) := by rw [hcomm]; infer_instance
  exact IsIso.of_isIso_comp_right (g ∣_ V) eT.hom
lemma iIf1 (U : XS.Opens) (hx : (x0Pt : XS) ∉ (U : Set XS)) :
    IsIso (fMor ∣_ U) := by
  let Dm : Fin 5 → XS.Opens := fun m => U ⊓ basicOpen (fC m)
  let Wm : Fin 5 → U.toScheme.Opens := fun m => U.ι ⁻¹ᵁ Dm m
  have htop : (⨆ m : Fin 5, Wm m) = ⊤ := top_le_iff.mp (fun ⟨p, hp⟩ _ => by
    obtain ⟨m, hm⟩ := fCc p (fun h => hx (h ▸ hp))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨m, hp, hm⟩)
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    Wm htop (fun m => ?_)
  have _ : IsIso (fMor ∣_ basicOpen (fC m)) := iIf2 m
  have _ : IsIso (fMor ∣_ Dm m) := iIr fMor inf_le_right
  let eT : (Wm m).toScheme ≅ (Dm m).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((Wm m).ι ≫ U.ι) (Dm m).ι (by
      ext p; constructor
      · rintro ⟨⟨⟨q, _⟩, hqD⟩, rfl⟩; exact ⟨⟨q, hqD⟩, rfl⟩
      · rintro ⟨⟨q, hqD⟩, rfl⟩; exact ⟨⟨⟨q, hqD.1⟩, hqD⟩, rfl⟩)
  have hfb : ∀ z : ↥(fMor ⁻¹ᵁ U), ((fMor ∣_ U).base z).1 = fMor.base z.1 := fun z =>
    congr_arg (fun k : (fMor ⁻¹ᵁ U).toScheme ⟶ XS => k.base z) (morphismRestrict_ι fMor U)
  let eS : ((fMor ∣_ U) ⁻¹ᵁ Wm m).toScheme ≅ (fMor ⁻¹ᵁ Dm m).toScheme :=
    IsOpenImmersion.isoOfRangeEq (((fMor ∣_ U) ⁻¹ᵁ Wm m).ι ≫ (fMor ⁻¹ᵁ U).ι) (fMor ⁻¹ᵁ Dm m).ι (by
      ext y; constructor
      · rintro ⟨⟨⟨z, hzU⟩, hzW⟩, rfl⟩
        have hzD : fMor.base z ∈ Dm m := by
          change ((fMor ∣_ U).base ⟨z, hzU⟩).1 ∈ Dm m at hzW; rwa [hfb] at hzW
        exact ⟨⟨z, hzD⟩, rfl⟩
      · rintro ⟨⟨z, hzD⟩, rfl⟩
        have hzW : (⟨z, hzD.1⟩ : ↥(fMor ⁻¹ᵁ U)) ∈ (fMor ∣_ U) ⁻¹ᵁ Wm m := by
          change ((fMor ∣_ U).base ⟨z, hzD.1⟩).1 ∈ Dm m; rwa [hfb]
        exact ⟨⟨⟨z, hzD.1⟩, hzW⟩, rfl⟩)
  have hcomm : ((fMor ∣_ U) ∣_ Wm m) ≫ eT.hom = eS.hom ≫ (fMor ∣_ Dm m) := by
    rw [← cancel_mono (Dm m).ι, cAs, cAs,
      IsOpenImmersion.isoOfRangeEq_hom_fac, ← cAs ((fMor ∣_ U) ∣_ Wm m),
      morphismRestrict_ι, cAs, morphismRestrict_ι, morphismRestrict_ι,
      IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, cAs]
  have _ : IsIso (((fMor ∣_ U) ∣_ Wm m) ≫ eT.hom) := by rw [hcomm]; infer_instance
  exact IsIso.of_isIso_comp_right ((fMor ∣_ U) ∣_ Wm m) eT.hom
theorem fMi :
    IsResolutionOfSingularities pXM pYM (x0Pt : XS) fMor := by
  have _ : IsIntegral YS := iIY
  have hsurj : Function.Surjective fMor.base := by
    intro p
    by_cases hp : p = (x0Pt : XS)
    · subst hp
      let orig3 : PrimeSpectrum P31 :=
        ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℂ)), RingHom.ker_isPrime _⟩
      refine ⟨(chartι 0).base orig3, ?_⟩
      change (chartι 0 ≫ fMor).base orig3 = x0Pt
      rw [chartι_comp_fMor]
      apply PrimeSpectrum.ext
      change Ideal.comap (cS 0).phi (RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℂ))) = oIR
      have hle : oIR ≤
          Ideal.comap (cS 0).phi (RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℂ))) := by
        rw [oIR1, Ideal.span_le]
        rintro _ (rfl | rfl | rfl | rfl) <;>
          (change (MvPolynomial.eval (0 : Fin 3 → ℂ)) (cS0.phi _) = 0
           simp [cS0, mRH2, mRH3, mRH1, mRH])
      exact (originIdealR_isMaximal.eq_of_le
        ((RingHom.ker_isPrime _).comap (cS 0).phi).ne_top hle).symm
    · let Ux : XS.Opens := ⟨({(x0Pt : XS)} : Set XS)ᶜ,
          ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x0Pt).mpr
            originIdealR_isMaximal).isOpen_compl⟩
      have _ : IsIso (fMor ∣_ Ux) := iIf1 Ux (fun h => h rfl)
      let ySub : ↥(fMor ⁻¹ᵁ Ux) := (inv (fMor ∣_ Ux)).base ⟨p, hp⟩
      refine ⟨ySub.1, ?_⟩
      have h1 : (fMor ∣_ Ux).base ySub = ⟨p, hp⟩ := by
        change ((inv (fMor ∣_ Ux)) ≫ (fMor ∣_ Ux)).base ⟨p, hp⟩ = ⟨p, hp⟩
        rw [IsIso.inv_hom_id]; rfl
      have h2 : ((fMor ∣_ Ux).base ySub).1 = fMor.base ySub.1 :=
        congr_arg (fun k : (fMor ⁻¹ᵁ Ux).toScheme ⟶ XS => k.base ySub)
          (morphismRestrict_ι fMor Ux)
      exact h2.symm.trans (congr_arg Subtype.val h1)
  have hdense : Dense ((fMor.base ⁻¹' ({(x0Pt : XS)} : Set XS))ᶜ) := by
    have hopen : IsOpen ((fMor.base ⁻¹' ({(x0Pt : XS)} : Set XS))ᶜ) :=
      (((PrimeSpectrum.isClosed_singleton_iff_isMaximal x0Pt).mpr
        originIdealR_isMaximal).preimage fMor.base.hom.continuous).isOpen_compl
    have hne : ((fMor.base ⁻¹' ({(x0Pt : XS)} : Set XS))ᶜ).Nonempty := by
      let p1 : PrimeSpectrum RB1 :=
        ⟨RingHom.ker (Ideal.Quotient.lift cA22 (MvPolynomial.eval ![1, 0, 0, 0])
          (fun _ h => by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp h; simp [cA21])),
          RingHom.ker_isPrime _⟩
      obtain ⟨y, hy⟩ := hsurj p1
      refine ⟨y, fun h => ?_⟩
      have heq : (p1 : XS) = (x0Pt : XS) := hy.symm.trans h
      have hu : rU ∈ p1.asIdeal := by
        rw [congr_arg asIdeal heq]
        change rU ∈ oIR; rw [oIR1]
        exact Ideal.subset_span (Or.inl rfl)
      have h10 : (1 : ℂ) = 0 := by simp [p1, rU, mkR] at hu
      exact one_ne_zero h10
    exact dense_iff_inter_open.mpr (fun W hW hWne => by
      obtain ⟨z, _, hz1, hz2⟩ :=
        (IrreducibleSpace.isIrreducible_univ (X := YS)).isPreirreducible
          _ W hopen hW ⟨hne.choose, trivial, hne.choose_spec⟩ ⟨hWne.choose, trivial,
              hWne.choose_spec⟩
      exact ⟨z, hz2, hz1⟩)
  exact ⟨rfl, iIY, spY, asr, inferInstance, hsurj, hdense, iIf1⟩
lemma eLf :
    exceptionalLocus fMor = fMor.base ⁻¹' ({(x0Pt : XS)} : Set XS) := by
  ext y
  simp only [exceptionalLocus, Set.mem_preimage]
  constructor
  · intro hne_iso
    by_contra hy
    let Ux : XS.Opens := ⟨({(x0Pt : XS)} : Set XS)ᶜ,
        ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x0Pt).mpr
          originIdealR_isMaximal).isOpen_compl⟩
    have h1 : IsIso (fMor ∣_ Ux) := iIf1 Ux (fun h => h rfl)
    have heq_res : fMor.resLE Ux (fMor ⁻¹ᵁ Ux) le_rfl = (fMor ∣_ Ux) := by
      rw [← cancel_mono Ux.ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
    have hiso : IsIso (fMor.resLE Ux (fMor ⁻¹ᵁ Ux) le_rfl) := heq_res ▸ h1
    exact hne_iso ⟨fMor ⁻¹ᵁ Ux, Ux, le_rfl, hy, hiso⟩
  · rintro hy ⟨V, U, hVU, hyV, hiso⟩
    have _ : IsIso (fMor.resLE U V hVU) := hiso
    let g := fMor.resLE U V hVU
    let yV : V.toScheme := ⟨y, hyV⟩
    have hgy : (g.base yV).1 = (x0Pt : XS) := by
      have hb : (g.base yV).1 = fMor.base y := by
        change (g ≫ U.ι).base yV = fMor.base y; rw [Scheme.Hom.resLE_comp_ι]; rfl
      exact hb.trans hy
    let eU : XS.presheaf.stalk (g.base yV).1 ≃+* U.toScheme.presheaf.stalk (g.base yV) :=
      (asIso (U.ι.stalkMap (g.base yV))).commRingCatIsoToRingEquiv
    let eG : U.toScheme.presheaf.stalk (g.base yV) ≃+* V.toScheme.presheaf.stalk yV :=
      (asIso (g.stalkMap yV)).commRingCatIsoToRingEquiv
    let eV : YS.presheaf.stalk y ≃+* V.toScheme.presheaf.stalk yV :=
      (asIso (V.ι.stalkMap yV)).commRingCatIsoToRingEquiv
    have hregY : IsRegularLocalRing (YS.presheaf.stalk y) := asr y
    have hregX : IsRegularLocalRing (XS.presheaf.stalk (g.base yV).1) :=
      @IsRegularLocalRing.of_ringEquiv _ _ hregY _ _ (eV.trans (eG.symm.trans eU.symm))
    rw [hgy] at hregX
    exact xSi.2.2.2.2.2.2.2.1 hregX
end Resolution
end SR
end

/-! ### Injective resolutions, flasque acyclicity, and derived pushforward of O_{P1} -/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace FD
noncomputable section Godement
variable (Y : Scheme.{0})
lemma gra (y : Y) (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U) (hy : y ∈ V)
    (m : Γ(M, U)) :
    M.presheaf.germ V y hy (M.presheaf.map (homOfLE h).op m) =
      M.presheaf.germ U y (h hy) m :=
  M.presheaf.germ_res_apply (homOfLE h) y hy m
lemma grr (y : Y) {U V : Y.Opens} (h : V ≤ U) (hy : y ∈ V) (r : Γ(Y, U)) :
    Y.presheaf.germ V y hy (Y.presheaf.map (homOfLE h).op r) =
      Y.presheaf.germ U y (h hy) r :=
  Y.presheaf.germ_res_apply (homOfLE h) y hy r
structure SkyVal {Y : Scheme.{0}} (y : Y) (A : Type) (U : Y.Opens) where
  run : y ∈ U → A
instance instAddCommGroupSkyVal {Y : Scheme.{0}} (y : Y) (A : Type) [AddCommGroup A]
    (U : Y.Opens) : AddCommGroup (SkyVal y A U) where
  zero := ⟨fun _ => 0⟩
  add a b := ⟨fun h => a.run h + b.run h⟩
  neg a := ⟨fun h => -a.run h⟩
  sub a b := ⟨fun h => a.run h - b.run h⟩
  nsmul n a := ⟨fun h => n • a.run h⟩
  zsmul n a := ⟨fun h => n • a.run h⟩
  add_assoc _ _ _ := congrArg SkyVal.mk (funext (fun _ => add_assoc _ _ _))
  zero_add _ := congrArg SkyVal.mk (funext (fun _ => zero_add _))
  add_zero _ := congrArg SkyVal.mk (funext (fun _ => add_zero _))
  add_comm _ _ := congrArg SkyVal.mk (funext (fun _ => add_comm _ _))
  neg_add_cancel _ := congrArg SkyVal.mk (funext (fun _ => neg_add_cancel _))
  sub_eq_add_neg _ _ := congrArg SkyVal.mk (funext (fun _ => sub_eq_add_neg _ _))
  nsmul_zero _ := congrArg SkyVal.mk (funext (fun _ => zero_nsmul _))
  nsmul_succ n _ := congrArg SkyVal.mk (funext (fun _ => succ_nsmul _ n))
  zsmul_zero' _ := congrArg SkyVal.mk (funext (fun _ => zero_zsmul _))
  zsmul_succ' n _ := congrArg SkyVal.mk (funext (fun _ => SubNegMonoid.zsmul_succ' n _))
  zsmul_neg' n _ := congrArg SkyVal.mk (funext (fun _ => SubNegMonoid.zsmul_neg' n _))
instance instModuleSkyVal {Y : Scheme.{0}} (y : Y) (A : ModuleCat.{0} (Y.presheaf.stalk y))
    (U : Y.Opensᵒᵖ) : Module (Y.ringCatSheaf.obj.obj U) (SkyVal y A (unop U)) where
  smul r f := ⟨fun hy => (Y.presheaf.germ (unop U) y hy r) • f.run hy⟩
  one_smul f := congrArg SkyVal.mk (funext (fun hy =>
    (congrArg (· • f.run hy) (Y.presheaf.germ (unop U) y hy).hom.map_one).trans (one_smul _ _)))
  mul_smul r₁ r₂ f := congrArg SkyVal.mk (funext (fun hy =>
    (congrArg (· • f.run hy) ((Y.presheaf.germ (unop U) y hy).hom.map_mul r₁ r₂)).trans
      (mul_smul _ _ _)))
  smul_zero _ := congrArg SkyVal.mk (funext (fun _ => smul_zero _))
  smul_add _ _ _ := congrArg SkyVal.mk (funext (fun _ => smul_add _ _ _))
  add_smul r₁ r₂ f := congrArg SkyVal.mk (funext (fun hy =>
    (congrArg (· • f.run hy) ((Y.presheaf.germ (unop U) y hy).hom.map_add r₁ r₂)).trans
      (add_smul _ _ _)))
  zero_smul f := congrArg SkyVal.mk (funext (fun hy =>
    (congrArg (· • f.run hy) (Y.presheaf.germ (unop U) y hy).hom.map_zero).trans (zero_smul _ _)))
def sO (y : Y) (A : ModuleCat.{0} (Y.presheaf.stalk y)) (U : Y.Opensᵒᵖ) :
    ModuleCat.{0} (Y.ringCatSheaf.obj.obj U) :=
  ModuleCat.of (Y.ringCatSheaf.obj.obj U) (SkyVal y A (unop U))
def sP (y : Y) (A : ModuleCat.{0} (Y.presheaf.stalk y)) :
    PresheafOfModules.{0} Y.ringCatSheaf.obj where
  obj := sO Y y A
  map := fun {U V} f => ModuleCat.ofHom
      (X := sO Y y A U)
      (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
        (sO Y y A V))
      { toFun := fun x =>
          (⟨fun hyV => x.run (f.unop.le hyV)⟩ :
            (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
              (sO Y y A V))
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => congrArg SkyVal.mk (funext (fun hyV =>
          congrArg (· • x.run (f.unop.le hyV))
            (Y.presheaf.germ_res_apply f.unop y hyV r).symm)) }
  map_id := fun _ => by ext x; rfl
  map_comp := fun _ _ => by ext x; rfl
def sM (y : Y) (A : ModuleCat.{0} (Y.presheaf.stalk y)) : Y.Modules where
  val := sP Y y A
  isSheaf := by
    let F : TopCat.Presheaf Ab.{0} Y := (sP Y y A).presheaf
    exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).mpr (fun ι U sf hsf => by
      have hagree : ∀ (i j : ι) (hi : y ∈ U i) (hj : y ∈ U j),
          (sf i : SkyVal y A (U i)).run hi = (sf j : SkyVal y A (U j)).run hj :=
        fun i j hi hj => congr_fun (congrArg SkyVal.run (hsf i j)) ⟨hi, hj⟩
      exact ⟨(⟨fun hy => (sf (TopologicalSpace.Opens.mem_iSup.mp hy).choose : SkyVal y A _).run
            (TopologicalSpace.Opens.mem_iSup.mp hy).choose_spec⟩ : SkyVal y A (⨆ i, U i)),
        fun i => congrArg SkyVal.mk (funext (fun hi => hagree _ i _ hi)),
        fun s hs => congrArg SkyVal.mk (funext (fun hy => by
          obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
          exact (congr_fun (congrArg SkyVal.run (hs i)) hi).trans (hagree i _ hi _)))⟩)
def sTA {Y : Scheme.{0}} {y : Y} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    {U : Y.Opens} (hy : y ∈ U) (x : (sM Y y A).val.obj (op U)) : A :=
  (x : SkyVal y A U).run hy
lemma sTA1 {Y : Scheme.{0}} {y : Y} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    {U : Y.Opens} (hy : y ∈ U) (r : Y.ringCatSheaf.obj.obj (op U))
    (x : (sM Y y A).val.obj (op U)) :
    sTA hy (r • x) = (Y.presheaf.germ U y hy r) • sTA hy x := rfl
structure StalkWrap (Y : Scheme.{0}) (y : Y) (M : Y.Modules) where
  val : M.presheaf.stalk y
instance instAddCommGroupStalkWrap (y : Y) (M : Y.Modules) :
    AddCommGroup (StalkWrap Y y M) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congrArg StalkWrap.mk (add_assoc _ _ _)
  zero_add _ := congrArg StalkWrap.mk (zero_add _)
  add_zero _ := congrArg StalkWrap.mk (add_zero _)
  add_comm _ _ := congrArg StalkWrap.mk (add_comm _ _)
  neg_add_cancel _ := congrArg StalkWrap.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg StalkWrap.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg StalkWrap.mk (zero_nsmul _)
  nsmul_succ n _ := congrArg StalkWrap.mk (succ_nsmul _ n)
  zsmul_zero' _ := congrArg StalkWrap.mk (zero_zsmul _)
  zsmul_succ' n _ := congrArg StalkWrap.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg StalkWrap.mk (SubNegMonoid.zsmul_neg' n _)
instance instModuleStalkWrap (y : Y) (M : Y.Modules) :
    Module (Y.presheaf.stalk y) (StalkWrap Y y M) := by
  let S := TopCat.Presheaf.stalk M.presheaf y
  let R := Y.presheaf.stalk y
  let rawSmul : R → S → S := fun r s =>
    let hr := Y.presheaf.exists_germ_eq (x := y) r
    let hs := M.presheaf.exists_germ_eq (x := y) s
    let W : Y.Opens := hr.choose ⊓ hs.choose
    let rW : Γ(Y, W) := Y.presheaf.map (homOfLE (inf_le_left : W ≤ hr.choose)).op
      hr.choose_spec.choose_spec.choose
    let sW : Γ(M, W) := M.presheaf.map (homOfLE (inf_le_right : W ≤ hs.choose)).op
      hs.choose_spec.choose_spec.choose
    M.presheaf.germ W y ⟨hr.choose_spec.choose, hs.choose_spec.choose⟩ (rW • sW)
  have hwell : ∀ (r : R) (s : S) (U : Y.Opens) (hyU : y ∈ U) (ru : Γ(Y, U)) (su : Γ(M, U)),
      Y.presheaf.germ U y hyU ru = r → M.presheaf.germ U y hyU su = s →
      rawSmul r s = M.presheaf.germ U y hyU (ru • su) := by
    intro r s U hyU ru su hru hsu
    let hr := Y.presheaf.exists_germ_eq (x := y) r
    let hs := M.presheaf.exists_germ_eq (x := y) s
    obtain ⟨Wr, hyWr, ir₁, ir₂, her⟩ := Y.presheaf.germ_eq y hr.choose_spec.choose hyU
      hr.choose_spec.choose_spec.choose ru (hr.choose_spec.choose_spec.choose_spec.trans hru.symm)
    obtain ⟨Ws, hyWs, is₁, is₂, hes⟩ := M.presheaf.germ_eq y hs.choose_spec.choose hyU
      hs.choose_spec.choose_spec.choose su (hs.choose_spec.choose_spec.choose_spec.trans hsu.symm)
    let Z : Y.Opens := Wr ⊓ Ws
    have hyZ : y ∈ Z := ⟨hyWr, hyWs⟩
    have hle₁ : Z ≤ hr.choose ⊓ hs.choose := inf_le_inf ir₁.le is₁.le
    have hle₂ : Z ≤ U := (inf_le_left : Z ≤ Wr).trans ir₂.le
    change M.presheaf.germ (hr.choose ⊓ hs.choose) y _ _ = M.presheaf.germ U y hyU (ru • su)
    rw [← gra Y y M hle₁ hyZ, ← gra Y y M hle₂ hyZ,
      Scheme.Modules.map_smul, Scheme.Modules.map_smul]
    have h1 := congr_arg (Y.presheaf.map (homOfLE (inf_le_left : Z ≤ Wr)).op) her
    have h2 := congr_arg (M.presheaf.map (homOfLE (inf_le_right : Z ≤ Ws)).op) hes
    simp only [← Functor.map_comp_apply] at h1 h2 ⊢
    exact congrArg (M.presheaf.germ Z y hyZ) (congrArg₂ (· • ·) h1 h2)
  have hsmul_germ : ∀ (U : Y.Opens) (hyU : y ∈ U) (ru : Γ(Y, U)) (su : Γ(M, U)),
      rawSmul (Y.presheaf.germ U y hyU ru) (M.presheaf.germ U y hyU su) =
        M.presheaf.germ U y hyU (ru • su) :=
    fun U hyU ru su => hwell _ _ U hyU ru su rfl rfl
  let smulBil : R →+ (S →+ S) :=
    { toFun := fun r =>
        { toFun := rawSmul r
          map_zero' := by
            obtain ⟨U, hyU, ru, hru⟩ := Y.presheaf.exists_germ_eq (x := y) r
            rw [hwell r 0 U hyU ru 0 hru (map_zero _), smul_zero, map_zero]
          map_add' := fun s₁ s₂ => by
            obtain ⟨Ur, hyr, ru, hru⟩ := Y.presheaf.exists_germ_eq (x := y) r
            obtain ⟨U₁, hy₁, v₁, hv₁⟩ := M.presheaf.exists_germ_eq (x := y) s₁
            obtain ⟨U₂, hy₂, v₂, hv₂⟩ := M.presheaf.exists_germ_eq (x := y) s₂
            let U : Y.Opens := (Ur ⊓ U₁) ⊓ U₂
            have hyU : y ∈ U := ⟨⟨hyr, hy₁⟩, hy₂⟩
            let ru' := Y.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : U ≤ Ur)).op ru
            let v₁' := M.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : U ≤ U₁)).op v₁
            let v₂' := M.presheaf.map (homOfLE (inf_le_right : U ≤ U₂)).op v₂
            have hr' : Y.presheaf.germ U y hyU ru' = r :=
                (grr Y y (inf_le_left.trans inf_le_left) hyU ru).trans hru
            have h1' : M.presheaf.germ U y hyU v₁' = s₁ := (gra Y y M _ hyU v₁).trans hv₁
            have h2' : M.presheaf.germ U y hyU v₂' = s₂ := (gra Y y M _ hyU v₂).trans hv₂
            rw [hwell r s₁ U hyU ru' v₁' hr' h1', hwell r s₂ U hyU ru' v₂' hr' h2',
              hwell r (s₁ + s₂) U hyU ru' (v₁' + v₂') hr' (by rw [map_add, h1', h2']),
              smul_add, map_add] }
      map_zero' := AddMonoidHom.ext (fun s => by
        obtain ⟨U, hyU, su, hsu⟩ := M.presheaf.exists_germ_eq (x := y) s
        change rawSmul 0 s = 0
        rw [hwell 0 s U hyU 0 su (map_zero _) hsu, zero_smul, map_zero])
      map_add' := fun r₁ r₂ => AddMonoidHom.ext (fun s => by
        obtain ⟨U₁, hy₁, u₁, hu₁⟩ := Y.presheaf.exists_germ_eq (x := y) r₁
        obtain ⟨U₂, hy₂, u₂, hu₂⟩ := Y.presheaf.exists_germ_eq (x := y) r₂
        obtain ⟨V, hyV, sv, hsv⟩ := M.presheaf.exists_germ_eq (x := y) s
        let U : Y.Opens := (U₁ ⊓ U₂) ⊓ V
        have hyU : y ∈ U := ⟨⟨hy₁, hy₂⟩, hyV⟩
        let u₁' := Y.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : U ≤ U₁)).op u₁
        let u₂' := Y.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : U ≤ U₂)).op u₂
        let sv' := M.presheaf.map (homOfLE (inf_le_right : U ≤ V)).op sv
        have h1' : Y.presheaf.germ U y hyU u₁' = r₁ := (grr Y y _ hyU u₁).trans hu₁
        have h2' : Y.presheaf.germ U y hyU u₂' = r₂ := (grr Y y _ hyU u₂).trans hu₂
        have hs' : M.presheaf.germ U y hyU sv' = s := (gra Y y M _ hyU sv).trans hsv
        change rawSmul (r₁ + r₂) s = rawSmul r₁ s + rawSmul r₂ s
        rw [hwell r₁ s U hyU u₁' sv' h1' hs', hwell r₂ s U hyU u₂' sv' h2' hs',
          hwell (r₁ + r₂) s U hyU (u₁' + u₂') sv' (by rw [map_add, h1', h2']) hs',
          add_smul, map_add]) }
  exact
    { smul := fun r s => ⟨smulBil r s.val⟩
      one_smul := fun ⟨s⟩ => congrArg StalkWrap.mk (by
        obtain ⟨U, hyU, su, rfl⟩ := M.presheaf.exists_germ_eq (x := y) s
        rw [show (1 : R) = Y.presheaf.germ U y hyU 1 from (map_one _).symm]
        exact (hsmul_germ U hyU 1 su).trans (by rw [one_smul]))
      mul_smul := fun r₁ r₂ ⟨s⟩ => congrArg StalkWrap.mk (by
        obtain ⟨U₁, hy₁, u₁, rfl⟩ := Y.presheaf.exists_germ_eq (x := y) r₁
        obtain ⟨U₂, hy₂, u₂, rfl⟩ := Y.presheaf.exists_germ_eq (x := y) r₂
        obtain ⟨V, hyV, sv, rfl⟩ := M.presheaf.exists_germ_eq (x := y) s
        let U : Y.Opens := (U₁ ⊓ U₂) ⊓ V
        have hyU : y ∈ U := ⟨⟨hy₁, hy₂⟩, hyV⟩
        let u₁' := Y.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : U ≤ U₁)).op u₁
        let u₂' := Y.presheaf.map (homOfLE (inf_le_left.trans inf_le_right : U ≤ U₂)).op u₂
        let sv' := M.presheaf.map (homOfLE (inf_le_right : U ≤ V)).op sv
        have e₁ : Y.presheaf.germ U₁ y hy₁ u₁ = Y.presheaf.germ U y hyU u₁' :=
          (grr Y y (inf_le_left.trans inf_le_left) hyU u₁).symm
        have e₂ : Y.presheaf.germ U₂ y hy₂ u₂ = Y.presheaf.germ U y hyU u₂' :=
          (grr Y y (inf_le_left.trans inf_le_right) hyU u₂).symm
        have es : M.presheaf.germ V y hyV sv = M.presheaf.germ U y hyU sv' :=
          (gra Y y M inf_le_right hyU sv).symm
        change rawSmul (Y.presheaf.germ U₁ y hy₁ u₁ * Y.presheaf.germ U₂ y hy₂ u₂)
            (M.presheaf.germ V y hyV sv) =
          rawSmul (Y.presheaf.germ U₁ y hy₁ u₁)
            (rawSmul (Y.presheaf.germ U₂ y hy₂ u₂) (M.presheaf.germ V y hyV sv))
        rw [e₁, e₂, es, ← map_mul, hsmul_germ, hsmul_germ, hsmul_germ, mul_smul])
      smul_zero := fun r => congrArg StalkWrap.mk (smulBil r).map_zero
      smul_add := fun r s₁ s₂ => congrArg StalkWrap.mk ((smulBil r).map_add s₁.val s₂.val)
      add_smul := fun r₁ r₂ s => congrArg StalkWrap.mk (by
        change (smulBil (r₁ + r₂)) s.val = smulBil r₁ s.val + smulBil r₂ s.val
        rw [map_add]; rfl)
      zero_smul := fun s => congrArg StalkWrap.mk (by
        change (smulBil 0) s.val = 0; rw [map_zero]; rfl) }
def sMO (y : Y) (M : Y.Modules) : ModuleCat.{0} (Y.presheaf.stalk y) :=
  ModuleCat.of (Y.presheaf.stalk y) (StalkWrap Y y M)
def gM (y : Y) (M : Y.Modules) (U : Y.Opens) (hy : y ∈ U) (m : Γ(M, U)) :
    StalkWrap Y y M :=
  (⟨M.presheaf.germ U y hy m⟩ : StalkWrap Y y M)
lemma gMa (y : Y) (M : Y.Modules) (U : Y.Opens) (hy : y ∈ U) (m₁ m₂ : Γ(M, U)) :
    gM Y y M U hy (m₁ + m₂) = gM Y y M U hy m₁ + gM Y y M U hy m₂ :=
  congrArg StalkWrap.mk (map_add _ m₁ m₂)
lemma gMr (y : Y) (M : Y.Modules) {U V : Y.Opens} (f : V ⟶ U) (hy : y ∈ V)
    (m : Γ(M, U)) :
    gM Y y M V hy (M.presheaf.map f.op m) = gM Y y M U (f.le hy) m :=
  congrArg StalkWrap.mk (M.presheaf.germ_res_apply f y hy m)
lemma sMg (y : Y) (M : Y.Modules) {U : Y.Opens} (hy : y ∈ U)
    (r : Γ(Y, U)) (m : Γ(M, U)) :
    (Y.presheaf.germ U y hy r) • (gM Y y M U hy m : StalkWrap Y y M) =
      gM Y y M U hy (r • m) := by
  refine congrArg StalkWrap.mk ?_
  let r₀ : Y.presheaf.stalk y := Y.presheaf.germ U y hy r
  let m₀ : M.presheaf.stalk y := M.presheaf.germ U y hy m
  let hr := Y.presheaf.exists_germ_eq (x := y) r₀
  let hs := M.presheaf.exists_germ_eq (x := y) m₀
  let Ur : Y.Opens := hr.choose
  let hyr : y ∈ Ur := hr.choose_spec.choose
  let ru : Γ(Y, Ur) := hr.choose_spec.choose_spec.choose
  have hru : Y.presheaf.germ Ur y hyr ru = r₀ := hr.choose_spec.choose_spec.choose_spec
  let Us : Y.Opens := hs.choose
  let hys : y ∈ Us := hs.choose_spec.choose
  let su : Γ(M, Us) := hs.choose_spec.choose_spec.choose
  have hsu : M.presheaf.germ Us y hys su = m₀ := hs.choose_spec.choose_spec.choose_spec
  obtain ⟨Wr, hyWr, ir₁, ir₂, her⟩ := Y.presheaf.germ_eq y hyr hy ru r hru
  obtain ⟨Ws, hyWs, is₁, is₂, hes⟩ := M.presheaf.germ_eq y hys hy su m hsu
  let Z : Y.Opens := Wr ⊓ Ws
  have hyZ : y ∈ Z := ⟨hyWr, hyWs⟩
  have h1 : Y.presheaf.map (homOfLE (inf_le_left : Z ≤ Wr) ≫ ir₁).op ru =
      Y.presheaf.map (homOfLE (inf_le_left : Z ≤ Wr) ≫ ir₂).op r := by
    rw [op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, her]
  have h2 : M.presheaf.map (homOfLE (inf_le_right : Z ≤ Ws) ≫ is₁).op su =
      M.presheaf.map (homOfLE (inf_le_right : Z ≤ Ws) ≫ is₂).op m := by
    rw [op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, hes]
  let iZU : Z ⟶ U := homOfLE ((inf_le_left : Z ≤ Wr).trans ir₂.le)
  let iZ1 : Z ⟶ Ur ⊓ Us := homOfLE (le_inf ((inf_le_left : Z ≤ Wr).trans ir₁.le)
    ((inf_le_right : Z ≤ Ws).trans is₁.le))
  have hms : ∀ {A B : Y.Opens} (f : A ⟶ B) (ra : Γ(Y, B)) (ma : Γ(M, B)),
      M.presheaf.map f.op (ra • ma) = Y.presheaf.map f.op ra • M.presheaf.map f.op ma :=
    fun f ra ma => (M.val.map f.op).hom.map_smul ra ma
  let ru1 : Γ(Y, Ur ⊓ Us) := Y.presheaf.map (homOfLE (inf_le_left : Ur ⊓ Us ≤ Ur)).op ru
  let su1 : Γ(M, Ur ⊓ Us) := M.presheaf.map (homOfLE (inf_le_right : Ur ⊓ Us ≤ Us)).op su
  change M.presheaf.germ (Ur ⊓ Us) y ⟨hyr, hys⟩ (ru1 • su1) = M.presheaf.germ U y hy (r • m)
  rw [← M.presheaf.germ_res_apply iZ1 y hyZ, ← M.presheaf.germ_res_apply iZU y hyZ,
    hms iZ1 ru1 su1, hms iZU r m]
  have hrZ : Y.presheaf.map iZ1.op (Y.presheaf.map (homOfLE inf_le_left).op ru) =
      Y.presheaf.map iZU.op r := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact h1
  have hmZ : M.presheaf.map iZ1.op (M.presheaf.map (homOfLE inf_le_right).op su) =
      M.presheaf.map iZU.op m := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact h2
  rw [hrZ, hmZ]
def sMM (y : Y) {M N : Y.Modules} (φ : M ⟶ N) :
    sMO Y y M ⟶ sMO Y y N :=
  ModuleCat.ofHom
    { toFun := fun s => (⟨(TopCat.Presheaf.stalkFunctor Ab y).map
          ((Scheme.Modules.toPresheaf Y).map φ) s.val⟩ : StalkWrap Y y N)
      map_add' := fun s₁ s₂ => congrArg StalkWrap.mk (map_add _ s₁.val s₂.val)
      map_smul' := fun r s => by
        obtain ⟨Ur, hyr, ru, hru⟩ := Y.presheaf.exists_germ_eq (x := y) r
        obtain ⟨Us, hys, su, hsu⟩ := M.presheaf.exists_germ_eq (x := y) s.val
        let U : Y.Opens := Ur ⊓ Us
        have hyU : y ∈ U := ⟨hyr, hys⟩
        let ru' := Y.presheaf.map (homOfLE (inf_le_left : U ≤ Ur)).op ru
        let su' := M.presheaf.map (homOfLE (inf_le_right : U ≤ Us)).op su
        have er : r = Y.presheaf.germ U y hyU ru' :=
          hru.symm.trans (grr Y y inf_le_left hyU ru).symm
        have es : s = gM Y y M U hyU su' :=
          show (⟨s.val⟩ : StalkWrap Y y M) = _ from
            congrArg StalkWrap.mk (hsu.symm.trans (gra Y y M inf_le_right hyU su).symm)
        have hg : ∀ (K L : Y.Modules) (ψ : K ⟶ L) (x : Γ(K, U)),
            (⟨(TopCat.Presheaf.stalkFunctor Ab y).map
              ((Scheme.Modules.toPresheaf Y).map ψ) (K.presheaf.germ U y hyU x)⟩ :
              StalkWrap Y y L) = gM Y y L U hyU (ψ.val.app (op U) x) :=
          fun K L ψ x => congrArg StalkWrap.mk
            (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hyU
              ((Scheme.Modules.toPresheaf Y).map ψ) x)
        rw [er, es, sMg]
        let rU : Γ(Y, U) := ru'
        let sU : Γ(M, U) := su'
        let tU : Γ(N, U) := φ.val.app (op U) sU
        have hmap_sm : (φ.val.app (op U) (rU • sU) : Γ(N, U)) = rU • tU :=
          (φ.val.app (op U)).hom.map_smul rU sU
        exact (hg M N φ (rU • sU)).trans
          ((congrArg (gM Y y N U hyU) hmap_sm).trans
            ((sMg Y y N hyU rU tU).symm.trans
              (congrArg (Y.presheaf.germ U y hyU rU • ·) (hg M N φ sU).symm))) }
lemma sMM1 (y : Y) {M N : Y.Modules} (φ : M ⟶ N) {U : Y.Opens} (hy : y ∈ U)
    (m : Γ(M, U)) :
    sMM Y y φ (gM Y y M U hy m) = gM Y y N U hy (φ.val.app (op U) m) :=
  congrArg StalkWrap.mk (TopCat.Presheaf.stalkFunctor_map_germ_apply U y hy
    ((Scheme.Modules.toPresheaf Y).map φ) m)
def tS1 (y : Y) {M : Y.Modules} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    (α : sMO Y y M ⟶ A) : M ⟶ sM Y y A where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun m => (⟨fun hy => α (gM Y y M (unop U) hy m)⟩ : SkyVal y A (unop U))
          map_add' := fun m₁ m₂ => congrArg SkyVal.mk (funext (fun hy =>
            (congrArg α (gMa Y y M (unop U) hy m₁ m₂)).trans (map_add α.hom _ _)))
          map_smul' := fun r m => congrArg SkyVal.mk (funext (fun hy =>
            (congrArg α (sMg Y y M hy r m).symm).trans (α.hom.map_smul _ _))) }
      naturality := fun f => ModuleCat.hom_ext (LinearMap.ext (fun m =>
        congrArg SkyVal.mk (funext (fun hyV => congrArg α (gMr Y y M f.unop hyV m))))) }
def fSP (y : Y) {M : Y.Modules} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    (β : M ⟶ sM Y y A) :
    {f : sMO Y y M ⟶ A //
      ∀ (U : Y.Opens) (hy : y ∈ U) (m : Γ(M, U)),
        f (gM Y y M U hy m) = sTA hy (β.val.app (op U) m)} := by
  let cocone : Cocone ((TopologicalSpace.OpenNhds.inclusion y).op ⋙ M.presheaf) :=
    { pt := AddCommGrpCat.of A
      ι :=
        { app := fun W => AddCommGrpCat.ofHom
            { toFun := fun m => sTA (unop W).2 (β.val.app (op (unop W).1) m)
              map_zero' := by
                change sTA (unop W).2 (β.val.app (op (unop W).1) 0) = 0
                rw [(β.val.app (op (unop W).1)).hom.map_zero]; rfl
              map_add' := fun m₁ m₂ =>
                congrArg (sTA (unop W).2) ((β.val.app (op (unop W).1)).hom.map_add m₁ m₂) }
          naturality := fun {U V} f => AddCommGrpCat.ext (fun m => congrArg (sTA (unop V).2)
              (cgH (β.val.naturality (homOfLE f.unop.le).op) m)) } }
  let d : M.presheaf.stalk y ⟶ AddCommGrpCat.of A := colimit.desc _ cocone
  have hd : ∀ (U : Y.Opens) (hy : y ∈ U) (m : Γ(M, U)),
      d (M.presheaf.germ U y hy m) = sTA hy (β.val.app (op U) m) := fun U hy m =>
    cgH
      (colimit.ι_desc cocone (op (⟨U, hy⟩ : TopologicalSpace.OpenNhds y))) m
  refine ⟨ModuleCat.ofHom
    { toFun := fun s => d s.val
      map_add' := fun s₁ s₂ => map_add d.hom s₁.val s₂.val
      map_smul' := fun r s => by
        obtain ⟨Ur, hyr, ru, hru⟩ := Y.presheaf.exists_germ_eq (x := y) r
        obtain ⟨Us, hys, su, hsu⟩ := M.presheaf.exists_germ_eq (x := y) s.val
        let U : Y.Opens := Ur ⊓ Us
        have hyU : y ∈ U := ⟨hyr, hys⟩
        let ru' := Y.presheaf.map (homOfLE (inf_le_left : U ≤ Ur)).op ru
        let su' := M.presheaf.map (homOfLE (inf_le_right : U ≤ Us)).op su
        have er : r = Y.presheaf.germ U y hyU ru' :=
          hru.symm.trans (grr Y y inf_le_left hyU ru).symm
        have es : s = gM Y y M U hyU su' :=
          congrArg StalkWrap.mk (hsu.symm.trans (gra Y y M inf_le_right hyU su).symm)
        have h1 : (r • s).val = (gM Y y M U hyU (ru' • su')).val :=
          congrArg StalkWrap.val (by rw [er, es, sMg])
        change d (r • s).val = r • d s.val
        let rU : Γ(Y, U) := ru'
        let sU : Γ(M, U) := su'
        let tU : Γ(sM Y y A, U) := β.val.app (op U) sU
        have hb_sm : (β.val.app (op U) (rU • sU) : Γ(sM Y y A, U)) = rU • tU :=
          (β.val.app (op U)).hom.map_smul rU sU
        have h2 : s.val = M.presheaf.germ U y hyU sU := congrArg StalkWrap.val es
        exact (congrArg d h1).trans ((hd U hyU (rU • sU)).trans
          ((congrArg (sTA hyU) hb_sm).trans
            ((sTA1 hyU rU tU).trans
              (by rw [← er]; exact congrArg (r • ·) ((hd U hyU sU).symm.trans (congrArg d
                  h2.symm)))))) }, hd⟩
def fS (y : Y) {M : Y.Modules} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    (β : M ⟶ sM Y y A) : sMO Y y M ⟶ A :=
  (fSP Y y β).1
lemma fSg (y : Y) {M : Y.Modules} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    (β : M ⟶ sM Y y A) {U : Y.Opens} (hy : y ∈ U) (m : Γ(M, U)) :
    fS Y y β (gM Y y M U hy m) =
      sTA hy (β.val.app (op U) m) :=
  (fSP Y y β).2 U hy m
lemma tSf (y : Y) {M : Y.Modules}
    {A : ModuleCat.{0} (Y.presheaf.stalk y)} (β : M ⟶ sM Y y A) :
    tS1 Y y (fS Y y β) = β :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun _ =>
    ModuleCat.hom_ext (LinearMap.ext (fun m =>
      congrArg SkyVal.mk (funext (fun hy => fSg Y y β hy m))))))
lemma tSc (y : Y) {M N : Y.Modules} {A : ModuleCat.{0} (Y.presheaf.stalk y)}
    (φ : M ⟶ N) (α : sMO Y y N ⟶ A) :
    φ ≫ tS1 Y y α = tS1 Y y (sMM Y y φ ≫ α) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun _ =>
    ModuleCat.hom_ext (LinearMap.ext (fun m => congrArg SkyVal.mk (funext (fun hy =>
      congrArg α (sMM1 Y y φ hy m).symm))))))
lemma tSz (y : Y) (M : Y.Modules) (A : ModuleCat.{0} (Y.presheaf.stalk y)) :
    tS1 Y y (0 : sMO Y y M ⟶ A) = 0 :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun _ =>
    ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))))
lemma mao {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ⟶ N) [Mono φ] (U : Y.Opens) :
    Function.Injective (φ.val.app (op U)) := by
  have _ : Mono ((Scheme.Modules.toPresheaf Y).map φ) := inferInstance
  have _ : Mono (((Scheme.Modules.toPresheaf Y).map φ).app (op U)) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective
    (((Scheme.Modules.toPresheaf Y).map φ).app (op U))).mp inferInstance
lemma msM (y : Y) {M N : Y.Modules} (φ : M ⟶ N) [Mono φ] :
    Mono (sMM Y y φ) := by
  rw [ModuleCat.mono_iff_injective]
  intro s₁ s₂ h
  have h0 : sMM Y y φ (s₁ - s₂) = 0 := by rw [map_sub, h, sub_self]
  refine sub_eq_zero.mp ?_
  obtain ⟨U, hyU, m, hm⟩ := M.presheaf.exists_germ_eq (x := y) (s₁ - s₂).val
  have hs : s₁ - s₂ = gM Y y M U hyU m := congrArg StalkWrap.mk hm.symm
  have h0' : gM Y y N U hyU (φ.val.app (op U) m) = 0 := (sMM1 Y y φ hyU m).symm.trans (hs ▸ h0)
  clear h0; rename' h0' => h0
  obtain ⟨W, hyW, i₁, _, heq⟩ := N.presheaf.germ_eq y hyU hyU (φ.val.app (op U) m) 0
    ((congrArg StalkWrap.val h0).trans (map_zero _).symm)
  simp only [map_zero] at heq
  have hnat : φ.val.app (op W) (M.val.map i₁.op m) = N.presheaf.map i₁.op (φ.val.app (op U) m) :=
    cgH (φ.val.naturality i₁.op) m
  have hmW : M.presheaf.map i₁.op m = 0 := mao φ W ((hnat.trans heq).trans (map_zero _).symm)
  rw [hs, ← gMr Y y M i₁ hyW m]
  change gM Y y M W hyW (M.val.map i₁.op m) = 0
  exact (congrArg (gM Y y M W hyW) hmW).trans (congrArg StalkWrap.mk (map_zero _))
lemma isM (y : Y) (I : ModuleCat.{0} (Y.presheaf.stalk y)) [Injective I] :
    Injective (sM Y y I) where
  factors g f _ := by
    have _ : Mono (sMM Y y f) := msM Y y f
    refine ⟨tS1 Y y (Injective.factorThru (fS Y y g) (sMM Y y f)), ?_⟩
    rw [tSc, Injective.comp_factorThru, tSf]
instance instEnoughInjectivesSchemeModules : EnoughInjectives Y.Modules where
  presentation M := by
    let Iy : ∀ y : Y, ModuleCat.{0} (Y.presheaf.stalk y) := fun y => Injective.under (sMO Y y M)
    let ιy : ∀ y : Y, sMO Y y M ⟶ Iy y := fun y => Injective.ι (sMO Y y M)
    let G : Y → Y.Modules := fun y => sM Y y (Iy y)
    have hInjG : ∀ y : Y, Injective (G y) := fun y => isM Y y (Iy y)
    have hInjProd : Injective (∏ᶜ G) :=
      { factors := fun g f _ =>
          ⟨Pi.lift (fun y => by have _ := hInjG y; exact Injective.factorThru (g ≫ Pi.π G y) f),
            Limits.Pi.hom_ext _ _ (fun y => by
              have _ := hInjG y; rw [cAs, Pi.lift_π, Injective.comp_factorThru])⟩ }
    let emb : M ⟶ ∏ᶜ G := Pi.lift (fun y => tS1 Y y (ιy y))
    have hMono : Mono emb := by
      refine ⟨fun {K} a b hab => ?_⟩
      have hdiff : (a - b) ≫ emb = 0 := by rw [Preadditive.sub_comp, hab, sub_self]
      refine sub_eq_zero.mp (SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ?_)))
      ext k
      let s : Γ(M, unop U) := (a - b).val.app U k
      change s = 0
      have hstalk0 : ∀ (y : Y) (hy : y ∈ unop U), M.presheaf.germ (unop U) y hy s = 0 := by
        intro y hy
        have hy0 : (a - b) ≫ tS1 Y y (ιy y) = 0 := by
          have := hdiff =≫ Pi.π G y
          simpa only [emb, cAs, Pi.lift_π, zero_comp] using this
        have happ := cgH
          (congr_arg (fun φ : K ⟶ G y => φ.val.app U) hy0) k
        have hto := congr_arg (sTA hy) happ
        change _ = (0 : _) at hto
        have hl : sTA hy (((a - b) ≫ tS1 Y y (ιy y)).val.app U k) =
            ιy y (gM Y y M (unop U) hy s) := rfl
        rw [hl] at hto
        exact congrArg StalkWrap.val (((ModuleCat.mono_iff_injective (ιy y)).mp inferInstance)
            (hto.trans (map_zero _).symm))
      exact TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ (unop U) s 0
        (fun y hy => (hstalk0 y hy).trans (map_zero _).symm)
    exact ⟨{ J := ∏ᶜ G, injective := hInjProd, f := emb, mono := hMono }⟩
def IFM {Y : Scheme.{0}} (G : Y.Modules) : Prop :=
  ∀ ⦃U V : Y.Opens⦄ (h : V ≤ U), Function.Surjective (G.presheaf.map (homOfLE h).op)
lemma iFM3 (y : Y) (A : ModuleCat.{0} (Y.presheaf.stalk y)) :
    IFM (sM Y y A) := by
  classical
  intro U V h s
  exact ⟨(⟨fun _ => if hyV : y ∈ V then (s : SkyVal y A V).run hyV else 0⟩ : SkyVal y A U),
    congrArg SkyVal.mk (funext (fun hyV => dif_pos hyV))⟩
lemma iFM5 {Y : Scheme.{0}} {ι : Type} (G : ι → Y.Modules)
    (hG : ∀ i, IFM (G i)) : IFM (∏ᶜ G) := by
  intro U V h s
  let ev : ∀ W : Y.Opens, Y.Modules ⥤ Ab.{0} := fun W =>
    Scheme.Modules.toPresheaf Y ⋙ (evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W)
  have hpr : ∀ W : Y.Opens, PreservesLimit (Discrete.functor G) (ev W) := fun W => by
    have _ : PreservesLimit (Discrete.functor G) (Scheme.Modules.toPresheaf Y) := inferInstance
    let _ : PreservesLimitsOfSize.{0, 0} ((evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W)) := inferInstance
    exact Limits.comp_preservesLimit (F := Scheme.Modules.toPresheaf Y)
      (G := (evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W))
  let cU : LimitCone (Discrete.functor G ⋙ ev U) :=
    ⟨(ev U).mapCone (limit.cone (Discrete.functor G)),
      by let _ := hpr U; exact isLimitOfPreserves (ev U) (limit.isLimit _)⟩
  let cV : LimitCone (Discrete.functor G ⋙ ev V) :=
    ⟨(ev V).mapCone (limit.cone (Discrete.functor G)),
      by let _ := hpr V; exact isLimitOfPreserves (ev V) (limit.isLimit _)⟩
  let ti : ∀ i : ι, Γ(G i, U) := fun i => (hG i h ((Pi.π G i).val.app (op V) s)).choose
  have hti : ∀ i : ι, (G i).presheaf.map (homOfLE h).op (ti i) = (Pi.π G i).val.app (op V) s :=
    fun i => (hG i h ((Pi.π G i).val.app (op V) s)).choose_spec
  let eU := Types.isLimitEquivSections (isLimitOfPreserves (forget Ab.{0}) cU.2)
  let eV := Types.isLimitEquivSections (isLimitOfPreserves (forget Ab.{0}) cV.2)
  obtain ⟨t, ht⟩ := eU.surjective ⟨fun ⟨i⟩ => ti i, fun {a b} f => by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    have hab : a = b := Discrete.eq_of_hom f; subst hab
    have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
    exact cgH (((Discrete.functor G ⋙ ev U) ⋙ forget Ab.{0}).map_id (Discrete.mk a)) (ti a)⟩
  refine ⟨t, eV.injective (Subtype.ext (funext (fun ⟨i⟩ => ?_)))⟩
  have ht_i : (Pi.π G i).val.app (op U) t = ti i := congr_fun (congr_arg Subtype.val ht) ⟨i⟩
  change (Pi.π G i).val.app (op V) ((∏ᶜ G).presheaf.map (homOfLE h).op t) =
    (Pi.π G i).val.app (op V) s
  have hnat := cgH ((Pi.π G i).val.naturality (homOfLE h).op) t
  change (Pi.π G i).val.app (op V) ((∏ᶜ G).val.map (homOfLE h).op t) =
    (G i).presheaf.map (homOfLE h).op ((Pi.π G i).val.app (op U) t) at hnat
  rw [← hti i, ← ht_i]; exact hnat
lemma iFM4 {Y : Scheme.{0}} {M G : Y.Modules}
    (i : M ⟶ G) (r : G ⟶ M) (hir : i ≫ r = 𝟙 M) (hG : IFM G) :
    IFM M := by
  intro U V h s
  obtain ⟨t, ht⟩ := hG h (i.val.app (op V) s)
  refine ⟨r.val.app (op U) t, ?_⟩
  have hnat := cgH (r.val.naturality (homOfLE h).op) t
  change r.val.app (op V) (G.presheaf.map (homOfLE h).op t) =
    M.presheaf.map (homOfLE h).op (r.val.app (op U) t) at hnat
  rw [← hnat, ht]
  exact cgH (congr_arg (fun φ : M ⟶ M => φ.val.app (op V)) hir) s
lemma iFM1 {Y : Scheme.{0}} (I : Y.Modules) [Injective I] :
    IFM I := by
  let Iy : ∀ y : Y, ModuleCat.{0} (Y.presheaf.stalk y) := fun y => Injective.under (sMO Y y I)
  let G : Y → Y.Modules := fun y => sM Y y (Iy y)
  let emb : I ⟶ ∏ᶜ G := Pi.lift (fun y => tS1 Y y (Injective.ι (sMO Y y I)))
  have hMono : Mono emb := by
    refine ⟨fun {K} a b hab => ?_⟩
    have hdiff : (a - b) ≫ emb = 0 := by rw [Preadditive.sub_comp, hab, sub_self]
    refine sub_eq_zero.mp (SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ?_)))
    ext k
    let s : Γ(I, unop U) := (a - b).val.app U k
    have hstalk0 : ∀ (y : Y) (hy : y ∈ unop U), I.presheaf.germ (unop U) y hy s = 0 := by
      intro y hy
      have hy0 : (a - b) ≫ tS1 Y y (Injective.ι (sMO Y y I)) = 0 := by
        simpa only [emb, cAs, Pi.lift_π, zero_comp] using (hdiff =≫ Pi.π G y)
      have hto := congr_arg (sTA hy)
        (cgH (congr_arg (fun φ : K ⟶ _ => φ.val.app U) hy0) k)
      change _ = (0 : _) at hto
      have hl : sTA hy
          (((a - b) ≫ tS1 Y y (Injective.ι (sMO Y y I))).val.app U k) =
          Injective.ι (sMO Y y I) (gM Y y I (unop U) hy s) := rfl
      rw [hl] at hto
      exact congrArg StalkWrap.val (((ModuleCat.mono_iff_injective (Injective.ι (sMO Y y I))).mp
          inferInstance) (hto.trans (map_zero _).symm))
    exact TopCat.Presheaf.section_ext ⟨I.presheaf, I.isSheaf⟩ (unop U) s 0
      (fun y hy => (hstalk0 y hy).trans (map_zero _).symm)
  exact iFM4 emb (Injective.factorThru (𝟙 I) emb)
    (Injective.comp_factorThru (𝟙 I) emb)
    (iFM5 G (fun y => iFM3 Y y (Iy y)))
lemma iFM2 {Z Y : Scheme.{0}} (k : Z ⟶ Y) {G : Z.Modules}
    (hG : IFM G) : IFM ((Scheme.Modules.pushforward k).obj G) :=
  fun _ _ h => hG (fun _ hz => h hz)
def SSE {Y : Scheme.{0}} (S : ShortComplex Y.Modules) : Prop := ∀ U : Y.Opens,
    Function.Injective (S.f.val.app (op U)) ∧
    Function.Exact (S.f.val.app (op U)) (S.g.val.app (op U)) ∧
    Function.Surjective (S.g.val.app (op U))
lemma sectionwiseShortExact_pushforward {X Y : Scheme.{0}} (f : Y ⟶ X)
    {S : ShortComplex Y.Modules} (hS : SSE S) :
    SSE (S.map (Scheme.Modules.pushforward f)) :=
  fun U => hS (f ⁻¹ᵁ U)
lemma sEo {X : Scheme.{0}} {S : ShortComplex X.Modules}
    (hS : SSE S) : S.ShortExact := by
  have hzero : S.f ≫ S.g = 0 := SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => by
      ext x; exact (hS (unop U)).2.1.apply_apply_eq_zero x))
  have hMono : Mono S.f :=
    ⟨fun a b hab => SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => by
      ext x; exact (hS (unop U)).1
        (cgH (congr_arg (fun φ => SheafOfModules.Hom.val φ |>.app U) hab) x)))⟩
  have hEpi : Epi S.g := by
    refine ⟨fun {Z} a b hab => SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => ?_))⟩
    ext x
    obtain ⟨y, rfl⟩ := (hS (unop U)).2.2 x
    exact cgH (congr_arg (fun φ => SheafOfModules.Hom.val φ |>.app U) hab) y
  have hlift : ∀ (U : X.Opens) (y : S.X₂.val.obj (op U)), S.g.val.app (op U) y = 0 →
      {x : S.X₁.val.obj (op U) // S.f.val.app (op U) x = y} := fun U y hy =>
    ⟨(((hS U).2.1 y).mp hy).choose, (((hS U).2.1 y).mp hy).choose_spec⟩
  have hfk0 : ∀ (fk : KernelFork S.g) (U : X.Opens) (z : fk.pt.val.obj (op U)),
      S.g.val.app (op U) (fk.ι.val.app (op U) z) = 0 := fun fk U z =>
    cgH
      (congr_arg (fun φ : fk.pt ⟶ S.X₃ => φ.val.app (op U)) fk.condition) z
  have hker : IsLimit (KernelFork.ofι S.f hzero) := Fork.IsLimit.mk _
      (fun fk =>
        { val :=
            { app := fun U => ModuleCat.ofHom
                { toFun := fun z => (hlift (unop U) (fk.ι.val.app U z) (hfk0 fk (unop U) z)).1
                  map_add' := fun z₁ z₂ => (hS (unop U)).1 (by
                    rw [(S.f.val.app U).hom.map_add, (hlift _ _ _).2, (hlift _ _ _).2,
                        (fk.ι.val.app U).hom.map_add, (hlift _ _ _).2])
                  map_smul' := fun r z => (hS (unop U)).1 (by
                    rw [(S.f.val.app U).hom.map_smul, (hlift _ _ _).2, (hlift _ _ _).2]
                    exact (fk.ι.val.app U).hom.map_smul r z) }
              naturality := fun {U V} i => by
                ext z
                refine (hS (unop V)).1 ?_
                have hV := (hlift (unop V) (fk.ι.val.app V (fk.pt.val.map i z))
                  (hfk0 fk (unop V) _)).2
                have hU := (hlift (unop U) (fk.ι.val.app U z) (hfk0 fk (unop U) z)).2
                have hn1 := cgH (S.f.val.naturality i)
                  (hlift (unop U) (fk.ι.val.app U z) (hfk0 fk (unop U) z)).1
                have hn2 := cgH (fk.ι.val.naturality i) z
                have h1 : S.f.val.app V (hlift (unop V) _ _).1 =
                    fk.ι.val.app V (fk.pt.val.map i z) := hV
                have h2 : S.f.val.app V (S.X₁.presheaf.map i (hlift (unop U) _ _).1) =
                    S.X₂.presheaf.map i (S.f.val.app U (hlift (unop U) _ _).1) := hn1
                exact h1.trans (hn2.trans ((congrArg (S.X₂.presheaf.map i) hU.symm).trans h2.symm))
                    } })
      (fun fk => SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => by
        ext z; exact (hlift (unop U) (fk.ι.val.app U z) (hfk0 fk (unop U) z)).2)))
      (fun fk m hm => SheafOfModules.hom_ext (PresheafOfModules.hom_ext (fun U => by
        ext z; refine (hS (unop U)).1 ?_
        have h1 := cgH
          (congr_arg (fun φ : fk.pt ⟶ S.X₂ => φ.val.app U) hm) z
        exact h1.trans (hlift (unop U) (fk.ι.val.app U z) (hfk0 fk (unop U) z)).2.symm)))
  exact
    { exact := (ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hker) hMono hEpi).exact
      mono_f := hMono
      epi_g := hEpi }
lemma sla {Y : Scheme.{0}} {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) :
    (∀ W : Y.Opens, Function.Injective (S.f.val.app (op W)) ∧
      Function.Exact (S.f.val.app (op W)) (S.g.val.app (op W))) ∧
    (∀ (W : Y.Opens) (s : Γ(S.X₃, W)) (y : Y) (_hy : y ∈ W),
      ∃ (V : Y.Opens) (hVW : V ≤ W) (_ : y ∈ V) (t : Γ(S.X₂, V)),
        S.g.val.app (op V) t = S.X₃.presheaf.map (homOfLE hVW).op s) := by
  have _ : Mono S.f := hS.mono_f
  have _ : Epi S.g := hS.epi_g
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := hS.fIsKernel
  have hleft : ∀ W : Y.Opens, Function.Injective (S.f.val.app (op W)) ∧
      Function.Exact (S.f.val.app (op W)) (S.g.val.app (op W)) := fun W => by
    let evW : Y.Modules ⥤ Ab.{0} :=
      Scheme.Modules.toPresheaf Y ⋙ (evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W)
    have hinj : Function.Injective (S.f.val.app (op W)) := mao S.f W
    have hex : Function.Exact (S.f.val.app (op W)) (S.g.val.app (op W)) := fun x => ⟨fun hx => by
      have _ : Functor.PreservesZeroMorphisms evW :=
        { map_zero := fun X Z => AddCommGrpCat.ext (fun _ => rfl) }
      let _ : PreservesLimitsOfSize.{0, 0} ((evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W)) :=
        inferInstance
      have _ : PreservesLimit (parallelPair S.g 0) (Scheme.Modules.toPresheaf Y) := inferInstance
      let _ : PreservesLimit (parallelPair S.g 0) evW :=
        Limits.comp_preservesLimit (F := Scheme.Modules.toPresheaf Y)
          (G := (evaluation Y.Opensᵒᵖ Ab.{0}).obj (op W))
      let hlimW : IsLimit (KernelFork.ofι (evW.map S.f)
          (by rw [← evW.map_comp, S.zero, evW.map_zero])) :=
        KernelFork.mapIsLimit _ hker evW
      let ιx : AddCommGrpCat.of ℤ ⟶ evW.obj S.X₂ :=
        AddCommGrpCat.ofHom (zmultiplesHom (Γ(S.X₂, W)) x)
      have hcond : ιx ≫ evW.map S.g = 0 := AddCommGrpCat.ext (fun n => by
        change S.g.val.app (op W) (n • x) = 0
        rw [map_zsmul, hx, smul_zero])
      let fkW := KernelFork.ofι ιx hcond
      let liftMap : AddCommGrpCat.of ℤ ⟶ evW.obj S.X₁ := hlimW.lift fkW
      refine ⟨liftMap (1 : ℤ), ?_⟩
      have hfac := cgH (hlimW.fac fkW WalkingParallelPair.zero) (1 : ℤ)
      exact hfac.trans (one_zsmul x),
      fun ⟨u, hu⟩ => by
        rw [← hu]
        exact cgH
          (congr_arg (fun φ => φ.val.app (op W)) S.zero) u⟩
    exact ⟨hinj, hex⟩
  have hloc_surj : ∀ (W : Y.Opens) (s : Γ(S.X₃, W)) (y : Y) (hy : y ∈ W),
      ∃ (V : Y.Opens) (hVW : V ≤ W) (_ : y ∈ V) (t : Γ(S.X₂, V)),
        S.g.val.app (op V) t = S.X₃.presheaf.map (homOfLE hVW).op s := by
    intro W s y hy
    by_contra hno
    let rangeSub : Submodule (Y.presheaf.stalk y) (StalkWrap Y y S.X₃) :=
      LinearMap.range (sMM Y y S.g).hom
    let QMod : ModuleCat.{0} (Y.presheaf.stalk y) :=
      ModuleCat.of (Y.presheaf.stalk y) (StalkWrap Y y S.X₃ ⧸ rangeSub)
    let πQ : sMO Y y S.X₃ ⟶ QMod := ModuleCat.ofHom (Submodule.mkQ rangeSub)
    have hcomp0 : S.g ≫ tS1 Y y πQ = 0 := by
      rw [tSc]
      have h0 : sMM Y y S.g ≫ πQ = 0 := ModuleCat.hom_ext (LinearMap.ext (fun z =>
        (Submodule.Quotient.mk_eq_zero rangeSub).mpr ⟨z, rfl⟩))
      rw [h0]; exact tSz Y y S.X₂ QMod
    have hπ0 : tS1 Y y πQ = 0 := (cancel_epi S.g).mp (by rwa [comp_zero])
    have happ : Submodule.mkQ rangeSub (gM Y y S.X₃ W hy s) = 0 := by
      have h1 : sTA hy ((tS1 Y y πQ).val.app (op W) s) =
          sTA hy ((0 : S.X₃ ⟶ sM Y y QMod).val.app (op W) s) :=
        congrArg (sTA hy) (cgH
          (congr_arg (fun φ : S.X₃ ⟶ sM Y y QMod => φ.val.app (op W)) hπ0) s)
      exact h1
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero rangeSub).mp happ
    obtain ⟨U', hyU', t', ht'⟩ := S.X₂.presheaf.exists_germ_eq (x := y) z.val
    have hz' : z = gM Y y S.X₂ U' hyU' t' := congrArg StalkWrap.mk ht'.symm
    have hz2 : gM Y y S.X₃ U' hyU' (S.g.val.app (op U') t') = gM Y y S.X₃ W hy s :=
      (sMM1 Y y S.g hyU' t').symm.trans (hz' ▸ hz)
    clear hz; rename' hz2 => hz
    obtain ⟨V, hyV, i₁, i₂, heq⟩ := S.X₃.presheaf.germ_eq y hyU' hy _ s
      (congrArg StalkWrap.val hz)
    have hnat := cgH (S.g.val.naturality i₁.op) t'
    exact hno ⟨V, i₂.le, hyV, S.X₂.presheaf.map i₁.op t', hnat.trans heq⟩
  exact ⟨hleft, hloc_surj⟩
lemma rra {Y : Scheme.{0}} (M : Y.Modules) {U V W : Y.Opens}
    (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U) (x : Γ(M, U)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op x) =
      M.presheaf.map (homOfLE h₃).op x := by
  rw [← Functor.map_comp_apply, ← op_comp]; rfl
lemma nra {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens}
    (h : V ≤ U) (x : Γ(M, U)) :
    φ.val.app (op V) (M.presheaf.map (homOfLE h).op x) =
      N.presheaf.map (homOfLE h).op (φ.val.app (op U) x) :=
  cgH (φ.val.naturality (homOfLE h).op) x
lemma sg {Y : Scheme.{0}} (M : Y.Modules) {ι : Type} (V : ι → Y.Opens)
    (sf : ∀ i, Γ(M, V i))
    (hcompat : ∀ i j, M.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sf i) =
      M.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sf j)) :
    ∃ t : Γ(M, ⨆ i, V i), ∀ i, M.presheaf.map (homOfLE (le_iSup V i)).op t = sf i := by
  obtain ⟨t, ht, _⟩ := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp
    M.isSheaf V sf hcompat
  exact ⟨t, ht⟩
lemma gle {Y : Scheme.{0}} (S : ShortComplex Y.Modules) {U W : Y.Opens}
    (hWU : W ≤ U) (s : Γ(S.X₃, U)) (t : Γ(S.X₂, W)) {ι : Type} (V : ι → Y.Opens)
    (hVW : ∀ i, V i ≤ W) (hW : ∀ y ∈ W, ∃ i, y ∈ V i)
    (v : ∀ i, Γ(S.X₂, V i)) (ht : ∀ i, S.X₂.presheaf.map (homOfLE (hVW i)).op t = v i)
    (hv : ∀ i, S.g.val.app (op (V i)) (v i) =
      S.X₃.presheaf.map (homOfLE ((hVW i).trans hWU)).op s) :
    S.g.val.app (op W) t = S.X₃.presheaf.map (homOfLE hWU).op s :=
  TopCat.Presheaf.section_ext ⟨S.X₃.presheaf, S.X₃.isSheaf⟩ W _ _ (fun y hy => by
    obtain ⟨i, hi⟩ := hW y hy
    have hloc : S.X₃.presheaf.map (homOfLE (hVW i)).op (S.g.val.app (op W) t) =
        S.X₃.presheaf.map (homOfLE (hVW i)).op (S.X₃.presheaf.map (homOfLE hWU).op s) :=
      (nra S.g (hVW i) t).symm.trans
        ((congrArg (S.g.val.app (op (V i))) (ht i)).trans
          ((hv i).trans (rra S.X₃ (hVW i) hWU ((hVW i).trans hWU) s).symm))
    exact (S.X₃.presheaf.germ_res_apply (homOfLE (hVW i)) y hi (S.g.val.app (op W) t)).symm.trans
      ((congrArg (S.X₃.presheaf.germ (V i) y hi) hloc).trans
        (S.X₃.presheaf.germ_res_apply (homOfLE (hVW i)) y hi
          (S.X₃.presheaf.map (homOfLE hWU).op s))))
lemma gfl {Y : Scheme.{0}} (S : ShortComplex Y.Modules) {U : Y.Opens}
    (s : Γ(S.X₃, U)) {ι : Type} (V : ι → Y.Opens) (hVU : ∀ i, V i ≤ U)
    (sf : ∀ i, Γ(S.X₂, V i))
    (hsf : ∀ i, S.g.val.app (op (V i)) (sf i) = S.X₃.presheaf.map (homOfLE (hVU i)).op s)
    (hcompat : ∀ i j, S.X₂.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sf i) =
      S.X₂.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sf j)) :
    ∃ t : Γ(S.X₂, ⨆ i, V i),
      S.g.val.app (op (⨆ i, V i)) t = S.X₃.presheaf.map (homOfLE (iSup_le hVU)).op s ∧
      ∀ i, S.X₂.presheaf.map (homOfLE (le_iSup V i)).op t = sf i := by
  obtain ⟨t, ht⟩ := sg S.X₂ V sf hcompat
  exact ⟨t, gle S (iSup_le hVU) s t V (le_iSup V)
    (fun _ hy => TopologicalSpace.Opens.mem_iSup.mp hy) sf ht hsf, ht⟩
structure PartialLift {Y : Scheme.{0}} (S : ShortComplex Y.Modules) (U : Y.Opens)
    (s : Γ(S.X₃, U)) where
  W : Y.Opens
  t : Γ(S.X₂, W)
  hWU : W ≤ U
  hgt : S.g.val.app (op W) t = S.X₃.presheaf.map (homOfLE hWU).op s
lemma sSE {Y : Scheme.{0}} {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (hG : IFM S.X₁) : SSE S := by
  obtain ⟨hleft, hloc_surj⟩ := sla hS
  intro U
  refine ⟨(hleft U).1, (hleft U).2, fun (s : Γ(S.X₃, U)) => ?_⟩
  let rel : PartialLift S U s → PartialLift S U s → Prop := fun a b =>
    ∃ h : a.W ≤ b.W, S.X₂.presheaf.map (homOfLE h).op b.t = a.t
  have hzorn : ∃ m : PartialLift S U s, ∀ a : PartialLift S U s, rel m a → rel a m := by
    let _ : Preorder (PartialLift S U s) :=
      { le := rel
        le_refl := fun a => ⟨le_rfl, by
          exact cgH (S.X₂.presheaf.map_id (op a.W)) a.t⟩
        le_trans := fun a b c ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
          ⟨h₁.trans h₂, (rra S.X₂ h₁ h₂ (h₁.trans h₂) c.t).symm.trans
            ((congrArg _ e₂).trans e₁)⟩ }
    obtain ⟨m, _, hm⟩ := zorn_le₀ (Set.univ : Set (PartialLift S U s)) (fun c _ hc => by
      have hcompat : ∀ a b : c,
          S.X₂.presheaf.map (homOfLE (inf_le_left : a.1.W ⊓ b.1.W ≤ a.1.W)).op a.1.t =
          S.X₂.presheaf.map (homOfLE (inf_le_right : a.1.W ⊓ b.1.W ≤ b.1.W)).op b.1.t :=
        fun a b => (hc.total a.2 b.2).elim
          (fun ⟨h, e⟩ => by rw [← e]; exact rra S.X₂ inf_le_left h inf_le_right b.1.t)
          (fun ⟨h, e⟩ => by rw [← e]; exact (rra S.X₂ inf_le_right h inf_le_left a.1.t).symm)
      obtain ⟨t, hgt, ht⟩ := gfl S s (fun a : c => a.1.W)
        (fun a => a.1.hWU) (fun a => a.1.t) (fun a => a.1.hgt) hcompat
      exact ⟨⟨⨆ a : c, a.1.W, t, iSup_le (fun a : c => a.1.hWU), hgt⟩, Set.mem_univ _,
        fun a ha => ⟨le_iSup (fun b : c => b.1.W) ⟨a, ha⟩, ht ⟨a, ha⟩⟩⟩)
    exact ⟨m, fun a hma => hm (Set.mem_univ a) hma⟩
  rcases hzorn with ⟨⟨W, t, hWU, hgt⟩, hmax⟩
  have hEq : W = U := le_antisymm hWU (fun y hyU => by
    by_contra hyW
    obtain ⟨V, hVU, hyV, tV, hgtV⟩ := hloc_surj U s y hyU
    let I : Y.Opens := W ⊓ V
    let dI : Γ(S.X₂, I) := S.X₂.presheaf.map (homOfLE (inf_le_left : I ≤ W)).op t -
      S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV
    have hdI : S.g.val.app (op I) dI = 0 := by
      have hsub : S.g.val.app (op I) dI =
          S.g.val.app (op I) (S.X₂.presheaf.map (homOfLE (inf_le_left : I ≤ W)).op t) -
          S.g.val.app (op I) (S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV) :=
        map_sub (S.g.val.app (op I)).hom _ _
      rw [hsub, nra S.g inf_le_left t, nra S.g inf_le_right tV,
        hgt, hgtV, rra S.X₃ inf_le_left hWU (inf_le_left.trans hWU) s,
        rra S.X₃ inf_le_right hVU (inf_le_left.trans hWU) s]
      exact sub_self _
    obtain ⟨aI, haI⟩ := ((hleft I).2 dI).mp hdI
    obtain ⟨aV, haV⟩ := hG (inf_le_right : I ≤ V) aI
    let faV : Γ(S.X₂, V) := S.f.val.app (op V) aV
    let tV' : Γ(S.X₂, V) := tV + faV
    have hgtV' : S.g.val.app (op V) tV' = S.X₃.presheaf.map (homOfLE hVU).op s := by
      have hadd : (S.g.val.app (op V) tV' : Γ(S.X₃, V)) =
          S.g.val.app (op V) tV + S.g.val.app (op V) faV :=
        map_add (S.g.val.app (op V)).hom tV faV
      have hgf : (S.g.val.app (op V) faV : Γ(S.X₃, V)) = 0 := ((hleft V).2 faV).mpr ⟨aV, rfl⟩
      exact hadd.trans ((congrArg _ hgf).trans ((add_zero _).trans hgtV))
    have hagree : S.X₂.presheaf.map (homOfLE (inf_le_left : I ≤ W)).op t =
        S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV' := by
      have hadd : S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV' =
          S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV +
          S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op faV :=
        map_add (S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op).hom tV faV
      have hfa : S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op faV = dI :=
        (nra S.f inf_le_right aV).symm.trans ((congrArg _ haV).trans haI)
      rw [hadd, hfa]
      exact (add_sub_cancel _ _).symm
    let fam : Bool → Y.Opens := fun b => bif b then W else V
    let hfamU : ∀ b, fam b ≤ U := fun b => by cases b; exact hVU; exact hWU
    let sec : ∀ b, Γ(S.X₂, fam b) := fun b => by cases b; exact tV'; exact t
    have hsec : ∀ b, S.g.val.app (op (fam b)) (sec b) =
        S.X₃.presheaf.map (homOfLE (hfamU b)).op s := fun b => by
      cases b; exact hgtV'; exact hgt
    have hcomp2 : ∀ b₁ b₂,
        S.X₂.presheaf.map (homOfLE (inf_le_left : fam b₁ ⊓ fam b₂ ≤ fam b₁)).op (sec b₁) =
        S.X₂.presheaf.map (homOfLE (inf_le_right : fam b₁ ⊓ fam b₂ ≤ fam b₂)).op (sec b₂) := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · change S.X₂.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op tV' =
          S.X₂.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op t
        have heqI : ∀ (hVW : V ⊓ W ≤ I), S.X₂.presheaf.map (homOfLE hVW).op
              (S.X₂.presheaf.map (homOfLE (inf_le_left : I ≤ W)).op t) =
            S.X₂.presheaf.map (homOfLE hVW).op
              (S.X₂.presheaf.map (homOfLE (inf_le_right : I ≤ V)).op tV') :=
          fun hVW => congrArg _ hagree
        have hVW : V ⊓ W ≤ I := le_inf inf_le_right inf_le_left
        exact ((rra S.X₂ hVW inf_le_right inf_le_left tV').symm.trans (heqI hVW).symm).trans
          (rra S.X₂ hVW inf_le_left inf_le_right t)
      · exact hagree
      · rfl
    obtain ⟨tWV, hgtWV, htWV⟩ := gfl S s fam hfamU sec hsec hcomp2
    have hle : ⨆ b, fam b ≤ W :=
      (hmax ⟨⨆ b, fam b, tWV, iSup_le hfamU, hgtWV⟩ ⟨le_iSup fam true, htWV true⟩).1
    exact hyW (hle (TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hyV⟩)))
  subst hEq
  refine ⟨t, hgt.trans ?_⟩
  exact cgH (S.X₃.presheaf.map_id (op W)) s
lemma iFM {Y : Scheme.{0}} {S : ShortComplex Y.Modules}
    (hS : S.ShortExact) (h₁ : IFM S.X₁) (h₂ : IFM S.X₂) :
    IFM S.X₃ := by
  have hsec := sSE hS h₁
  intro U V h s
  obtain ⟨tV, rfl⟩ := (hsec V).2.2 s
  obtain ⟨tU, rfl⟩ := h₂ h tV
  refine ⟨S.g.val.app (op U) tU, ?_⟩
  exact (cgH (S.g.val.naturality (homOfLE h).op) tU).symm
lemma psE {X Y : Scheme.{0}} (f : Y ⟶ X)
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) (h₁ : IFM S.X₁) :
    (S.map (Scheme.Modules.pushforward f)).ShortExact :=
  sEo
    (sectionwiseShortExact_pushforward f (sSE hS h₁))
end Godement
end FD
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped ZeroObject
noncomputable section
namespace CD
noncomputable section MappingCone
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
structure RightResData (C : Type*) [Category* C] [Abelian C] (M : C) where
  X : ℕ → C
  ι : M ⟶ X 0
  d : ∀ n : ℕ, X n ⟶ X (n + 1)
  ι_d : ι ≫ d 0 = 0
  d_d : ∀ n : ℕ, d n ≫ d (n + 1) = 0
structure RightResData.IsExact {M : C} (R : RightResData C M) : Prop where
  mono_ι : Mono R.ι
  exact_zero : (ShortComplex.mk R.ι (R.d 0) R.ι_d).Exact
  exact_succ : ∀ n : ℕ, (ShortComplex.mk (R.d n) (R.d (n + 1)) (R.d_d n)).Exact
def RightResData.map (F : C ⥤ D) [F.Additive] {M : C} (R : RightResData C M) :
    RightResData D (F.obj M) where
  X n := F.obj (R.X n)
  ι := F.map R.ι
  d n := F.map (R.d n)
  ι_d := by rw [← F.map_comp, R.ι_d, F.map_zero]
  d_d n := by rw [← F.map_comp, R.d_d n, F.map_zero]
def HFE (F : C ⥤ D) [F.Additive] (M : C) : Prop :=
  ∃ R : RightResData C M, (∀ n : ℕ, Injective (R.X n)) ∧ R.IsExact ∧ (R.map F).IsExact
lemma exact_comp_mono' {S : ShortComplex C} (hS : S.Exact) {Z : C} (m : S.X₃ ⟶ Z) [Mono m] :
    (ShortComplex.mk S.f (S.g ≫ m) (by rw [← cAs, S.zero, zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T u hu
  exact hS.exact_up_to_refinements u ((cancel_mono m).mp (by simpa [cAs] using hu))
lemma exact_epi_comp' {S : ShortComplex C} (hS : S.Exact) {W : C} (e : W ⟶ S.X₁) [Epi e] :
    (ShortComplex.mk (e ≫ S.f) S.g (by rw [cAs, S.zero, comp_zero])).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T u hu
  obtain ⟨T₁, π₁, hπ₁, x, hx⟩ := hS.exact_up_to_refinements u hu
  refine ⟨pullback x e, pullback.fst x e ≫ π₁,
      @epi_comp _ _ _ _ _ (pullback.fst x e) inferInstance _ hπ₁,
    pullback.snd x e, by
      exact (cAs (pullback.fst x e) π₁ u).trans
        ((congrArg _ hx).trans ((cAs _ x S.f).symm.trans
          ((congrArg (· ≫ S.f) pullback.condition).trans (cAs _ e S.f))))⟩
lemma sCe {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃}
    (hf : f = f') (hg : g = g') {h : f ≫ g = 0} {h' : f' ≫ g' = 0}
    (hex : (ShortComplex.mk f' g' h').Exact) : (ShortComplex.mk f g h).Exact := by
  subst hf; subst hg; exact hex
lemma hFE3 [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (P : C → Prop)
    (hP_inj : ∀ I : C, Injective I → P I)
    (hP_coker : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hP_map : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    {G : C} (hG : P G) : HFE F G := by
  let step : ∀ Z : {X : C // P X}, {X : C // P X} := fun ⟨Z, hZ⟩ =>
    let I := Injective.under Z
    let j : Z ⟶ I := Injective.ι Z
    let S : ShortComplex C := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j
        mono_f := inferInstance
        epi_g := inferInstance }
    ⟨cokernel j, hP_coker hS hZ (hP_inj I inferInstance)⟩
  let ZP : ℕ → {X : C // P X} := fun n => Nat.rec ⟨G, hG⟩ (fun _ z => step z) n
  let Z : ℕ → C := fun n => (ZP n).1
  let I : ℕ → C := fun n => Injective.under (Z n)
  let j : ∀ n, Z n ⟶ I n := fun n => Injective.ι (Z n)
  let p : ∀ n, I n ⟶ Z (n + 1) := fun n => cokernel.π (j n)
  have hS : ∀ n, (ShortComplex.mk (j n) (p n) (cokernel.condition (j n))).ShortExact := fun n =>
    { exact := ShortComplex.exact_cokernel (j n)
      mono_f := inferInstance
      epi_g := inferInstance }
  have hFS : ∀ n, ((ShortComplex.mk (j n) (p n) (cokernel.condition (j n))).map F).ShortExact :=
    fun n => hP_map (hS n) (ZP n).2
  let R : RightResData C G :=
    { X := I
      ι := j 0
      d := fun n => p n ≫ j (n + 1)
      ι_d := by rw [← cAs, cokernel.condition, zero_comp]
      d_d := fun n => by
        rw [cAs, ← cAs (j (n + 1)), cokernel.condition, zero_comp, comp_zero] }
  have hexC : R.IsExact :=
    { mono_ι := (hS 0).mono_f
      exact_zero := exact_comp_mono' (hS 0).exact (j 1)
      exact_succ := fun n => by
        have _ : Epi (p n) := (hS n).epi_g
        have _ : Mono (j (n + 2)) := (hS (n + 2)).mono_f
        exact exact_epi_comp' (exact_comp_mono' (hS (n + 1)).exact (j (n + 2))) (p n) }
  have hexD : (R.map F).IsExact :=
    { mono_ι := (hFS 0).mono_f
      exact_zero := by
        have hm : Mono (F.map (j 1)) := (hFS 1).mono_f
        exact sCe rfl (F.map_comp (p 0) (j 1))
          (@exact_comp_mono' _ _ _ _ (hFS 0).exact _ (F.map (j 1)) hm)
      exact_succ := fun n => by
        have he : Epi (F.map (p n)) := (hFS n).epi_g
        have hm : Mono (F.map (j (n + 2))) := (hFS (n + 2)).mono_f
        exact sCe (F.map_comp _ _) (F.map_comp _ _)
          (@exact_epi_comp' _ _ _ _
            (@exact_comp_mono' _ _ _ _ (hFS (n + 1)).exact _ (F.map (j (n + 2))) hm)
            _ (F.map (p n)) he) }
  exact ⟨R, fun n => inferInstance, hexC, hexD⟩
lemma ecl {B K : C} (RB : RightResData C B) (RK : RightResData C K)
    (hB : RB.IsExact) (hInjK : ∀ n, Injective (RK.X n)) (g : B ⟶ K) :
    ∃ φ : ∀ n : ℕ, RB.X n ⟶ RK.X n, RB.ι ≫ φ 0 = g ≫ RK.ι ∧
      ∀ n : ℕ, RB.d n ≫ φ (n + 1) = φ n ≫ RK.d n := by
  have _ : Mono RB.ι := hB.mono_ι
  have _ : Injective (RK.X 0) := hInjK 0
  let φ0 : RB.X 0 ⟶ RK.X 0 := Injective.factorThru (g ≫ RK.ι) RB.ι
  have hφ0 : RB.ι ≫ φ0 = g ≫ RK.ι := Injective.comp_factorThru _ _
  have hstep : ∀ (n : ℕ) (φn : RB.X n ⟶ RK.X n), (match n with
        | 0 => RB.ι ≫ φn = g ≫ RK.ι
        | m + 1 => ∃ φm : RB.X m ⟶ RK.X m, RB.d m ≫ φn = φm ≫ RK.d m) →
      {φs : RB.X (n + 1) ⟶ RK.X (n + 1) // RB.d n ≫ φs = φn ≫ RK.d n} := by
    intro n φn hprev
    have hstep_sc : ∀ (X₁ : C) (f : X₁ ⟶ RB.X n) (hf0 : f ≫ RB.d n = 0),
        (ShortComplex.mk f (RB.d n) hf0).Exact → f ≫ (φn ≫ RK.d n) = 0 →
        {φs : RB.X (n + 1) ⟶ RK.X (n + 1) // RB.d n ≫ φs = φn ≫ RK.d n} := by
      intro X₁ f hf0 hSex hkill
      let descCok : cokernel f ⟶ RK.X (n + 1) := cokernel.desc f (φn ≫ RK.d n) hkill
      let barG : cokernel f ⟶ RB.X (n + 1) := cokernel.desc f (RB.d n) hf0
      have _ : Mono barG := hSex.mono_cokernelDesc
      have _ : Injective (RK.X (n + 1)) := hInjK (n + 1)
      refine ⟨Injective.factorThru descCok barG, ?_⟩
      have h1 : cokernel.π f ≫ barG = RB.d n := cokernel.π_desc _ _ _
      have h2 : cokernel.π f ≫ descCok = φn ≫ RK.d n := cokernel.π_desc _ _ _
      rw [← h1, cAs, Injective.comp_factorThru, h2]
    cases n with
    | zero =>
      exact hstep_sc _ RB.ι RB.ι_d hB.exact_zero
        (by rw [← cAs, hprev, cAs, RK.ι_d, comp_zero])
    | succ m =>
      exact hstep_sc _ (RB.d m) (RB.d_d m) (hB.exact_succ m)
        (by rcases hprev with ⟨φm, hφm⟩
            rw [← cAs, hφm, cAs, RK.d_d m, comp_zero])
  let pkg : ∀ n : ℕ, Σ' (φn : RB.X n ⟶ RK.X n), (match n with
        | 0 => RB.ι ≫ φn = g ≫ RK.ι
        | m + 1 => ∃ φm : RB.X m ⟶ RK.X m, RB.d m ≫ φn = φm ≫ RK.d m) :=
    fun n => Nat.rec ⟨φ0, hφ0⟩
      (fun m p => ⟨(hstep m p.1 p.2).1, ⟨p.1, (hstep m p.1 p.2).2⟩⟩) n
  exact ⟨fun n => (pkg n).1, (pkg 0).2, fun n => (hstep n (pkg n).1 (pkg n).2).2⟩
def cRR {S : ShortComplex C} (RB : RightResData C S.X₂) (RK : RightResData C S.X₃)
    (φ : ∀ n : ℕ, RB.X n ⟶ RK.X n) (hφ0 : RB.ι ≫ φ 0 = S.g ≫ RK.ι)
    (hφ : ∀ n : ℕ, RB.d n ≫ φ (n + 1) = φ n ≫ RK.d n)
    (W : ℕ → C) (i₁ : ∀ n, RB.X (n + 1) ⟶ W n) (i₂ : ∀ n, RK.X n ⟶ W n)
    (p₁ : ∀ n, W n ⟶ RB.X (n + 1)) (p₂ : ∀ n, W n ⟶ RK.X n)
    (h11 : ∀ n, i₁ n ≫ p₁ n = 𝟙 _) (h22 : ∀ n, i₂ n ≫ p₂ n = 𝟙 _)
    (h12 : ∀ n, i₁ n ≫ p₂ n = 0) (h21 : ∀ n, i₂ n ≫ p₁ n = 0) :
    RightResData C S.X₁ :=
  RightResData.mk
    (fun n => Nat.casesOn n (RB.X 0) W)
    (S.f ≫ RB.ι)
    (fun n => match n with
      | 0 => RB.d 0 ≫ i₁ 0 + φ 0 ≫ i₂ 0
      | m + 1 => p₁ m ≫ RB.d (m + 1) ≫ i₁ (m + 1) +
          (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) ≫ i₂ (m + 1))
    (by
      change (S.f ≫ RB.ι) ≫ (RB.d 0 ≫ i₁ 0 + φ 0 ≫ i₂ 0) = 0
      rw [Preadditive.comp_add, cAs, ← cAs RB.ι, RB.ι_d, zero_comp,
        comp_zero, zero_add, cAs, ← cAs RB.ι, hφ0,
        ← cAs S.f, ← cAs S.f, S.zero, zero_comp, zero_comp])
    (fun n => by
      have hcomp : ∀ (m : ℕ) {T : C} (a : T ⟶ RB.X (m + 1)) (b : T ⟶ RK.X m),
          (a ≫ i₁ m + b ≫ i₂ m) ≫ (p₁ m ≫ RB.d (m + 1) ≫ i₁ (m + 1) +
              (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) ≫ i₂ (m + 1)) =
          (a ≫ RB.d (m + 1)) ≫ i₁ (m + 1) + (a ≫ φ (m + 1) - b ≫ RK.d m) ≫ i₂ (m + 1) := by
        intro m T a b
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_sub,
          Preadditive.sub_comp, cAs,
          ← cAs (i₁ m), ← cAs (i₂ m),
          h11, h22, h12, h21, Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]
      cases n with
      | zero =>
        change (RB.d 0 ≫ i₁ 0 + φ 0 ≫ i₂ 0) ≫ _ = 0
        rw [hcomp, RB.d_d 0, hφ 0, sub_self, zero_comp, zero_comp, add_zero]
      | succ m =>
        change (p₁ m ≫ RB.d (m + 1) ≫ i₁ (m + 1) +
          (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) ≫ i₂ (m + 1)) ≫ _ = 0
        rw [← cAs (p₁ m) (RB.d (m + 1)), hcomp]
        have t1 : (p₁ m ≫ RB.d (m + 1)) ≫ RB.d (m + 1 + 1) = 0 := by
          rw [cAs, RB.d_d, comp_zero]
        have t2 : (p₁ m ≫ RB.d (m + 1)) ≫ φ (m + 1 + 1) -
            (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) ≫ RK.d (m + 1) = 0 := by
          rw [Preadditive.sub_comp, cAs (p₁ m) (RB.d (m + 1)), hφ,
            ← cAs (p₁ m) (φ (m + 1)), cAs (p₂ m), RK.d_d,
            comp_zero, sub_zero, sub_self]
        rw [t1, t2, zero_comp, zero_comp, add_zero])
lemma crR {S : ShortComplex C} (hS : S.ShortExact)
    (RB : RightResData C S.X₂) (RK : RightResData C S.X₃)
    (hB : RB.IsExact) (hK : RK.IsExact)
    (φ : ∀ n : ℕ, RB.X n ⟶ RK.X n)
    (hφ0 : RB.ι ≫ φ 0 = S.g ≫ RK.ι)
    (hφ : ∀ n : ℕ, RB.d n ≫ φ (n + 1) = φ n ≫ RK.d n)
    (W : ℕ → C)
    (i₁ : ∀ n, RB.X (n + 1) ⟶ W n) (i₂ : ∀ n, RK.X n ⟶ W n)
    (p₁ : ∀ n, W n ⟶ RB.X (n + 1)) (p₂ : ∀ n, W n ⟶ RK.X n)
    (h11 : ∀ n, i₁ n ≫ p₁ n = 𝟙 _) (h22 : ∀ n, i₂ n ≫ p₂ n = 𝟙 _)
    (h12 : ∀ n, i₁ n ≫ p₂ n = 0) (h21 : ∀ n, i₂ n ≫ p₁ n = 0)
    (hid : ∀ n, p₁ n ≫ i₁ n + p₂ n ≫ i₂ n = 𝟙 (W n)) :
    (cRR RB RK φ hφ0 hφ W i₁ i₂ p₁ p₂ h11 h22 h12 h21).IsExact := by
  have _ : Mono S.f := hS.mono_f
  have _ : Epi S.g := hS.epi_g
  have _ : Mono RB.ι := hB.mono_ι
  have _ : Mono RK.ι := hK.mono_ι
  refine
    { mono_ι := mono_comp S.f RB.ι
      exact_zero := ?_
      exact_succ := fun n => ?_ }
  ·
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T (u : T ⟶ RB.X 0) hu
    change u ≫ (RB.d 0 ≫ i₁ 0 + φ 0 ≫ i₂ 0) = 0 at hu
    have hu1 : u ≫ RB.d 0 = 0 := by
      have := hu =≫ p₁ 0
      simpa only [Preadditive.comp_add, Preadditive.add_comp, cAs,
        h11, h21, Category.comp_id, comp_zero, add_zero, zero_comp] using this
    have hu2 : u ≫ φ 0 = 0 := by
      have := hu =≫ p₂ 0
      simpa only [Preadditive.comp_add, Preadditive.add_comp, cAs,
        h12, h22, Category.comp_id, comp_zero, zero_add, zero_comp] using this
    obtain ⟨T₁, π₁, hπ₁, v, hv⟩ := hB.exact_zero.exact_up_to_refinements u hu1
    have hvg : v ≫ S.g = 0 := (cancel_mono RK.ι).mp (by
      rw [zero_comp, cAs, ← hφ0, ← cAs, ← hv, cAs, hu2, comp_zero])
    obtain ⟨T₂, π₂, hπ₂, a, ha⟩ := hS.exact.exact_up_to_refinements v hvg
    refine ⟨T₂, π₂ ≫ π₁, @epi_comp _ _ _ _ _ π₂ hπ₂ _ hπ₁, a, ?_⟩
    change (π₂ ≫ π₁) ≫ u = a ≫ S.f ≫ RB.ι
    have hv' : π₁ ≫ u = v ≫ RB.ι := hv
    rw [cAs, hv', ← cAs π₂, ha, cAs]
  ·
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T (u : T ⟶ W n) hu
    let u₁ : T ⟶ RB.X (n + 1) := u ≫ p₁ n
    let u₂ : T ⟶ RK.X n := u ≫ p₂ n
    have hu_eq : u = u₁ ≫ i₁ n + u₂ ≫ i₂ n := by
      simp only [u₁, u₂, cAs, ← Preadditive.comp_add, hid, Category.comp_id]
    change u ≫ (p₁ n ≫ RB.d (n + 1) ≫ i₁ (n + 1) +
      (p₁ n ≫ φ (n + 1) - p₂ n ≫ RK.d n) ≫ i₂ (n + 1)) = 0 at hu
    have hu1 : u₁ ≫ RB.d (n + 1) = 0 := by
      have := hu =≫ p₁ (n + 1)
      simpa only [u₁, u₂, Preadditive.comp_add, Preadditive.add_comp, Preadditive.sub_comp,
        cAs, h11, h21, Category.comp_id, comp_zero, add_zero, zero_comp, sub_zero]
        using this
    have hu2 : u₁ ≫ φ (n + 1) - u₂ ≫ RK.d n = 0 := by
      have := hu =≫ p₂ (n + 1)
      simpa only [u₁, u₂, Preadditive.comp_add, Preadditive.add_comp, Preadditive.sub_comp,
        cAs, h12, h22, Category.comp_id, comp_zero, zero_add, zero_comp,
        Preadditive.comp_sub] using this
    obtain ⟨T₁, π₁, hπ₁, x, hx⟩ := (hB.exact_succ n).exact_up_to_refinements u₁ hu1
    have hdiff_d : (π₁ ≫ u₂ - x ≫ φ n) ≫ RK.d n = 0 := by
      have hx' : x ≫ RB.d n = π₁ ≫ u₁ := hx.symm
      have hu2' : u₁ ≫ φ (n + 1) = u₂ ≫ RK.d n := sub_eq_zero.mp hu2
      rw [Preadditive.sub_comp, cAs π₁, cAs x, ← hφ n, ← cAs x, hx', cAs π₁, hu2', sub_self]
    cases n with
    | zero =>
      obtain ⟨T₂, π₂, hπ₂, k, hk⟩ := hK.exact_zero.exact_up_to_refinements _ hdiff_d
      let T₃ := pullback k S.g
      let π₃ : T₃ ⟶ T₂ := pullback.fst k S.g
      have hπ₃ : Epi π₃ := inferInstance
      let b : T₃ ⟶ S.X₂ := pullback.snd k S.g
      have hb : b ≫ S.g = π₃ ≫ k := pullback.condition.symm
      have hbd : (π₃ ≫ π₂ ≫ x + b ≫ RB.ι) ≫ RB.d 0 =
          (π₃ ≫ π₂ ≫ π₁) ≫ u₁ := by
        have hx' : x ≫ RB.d 0 = π₁ ≫ u₁ := hx.symm
        rw [Preadditive.add_comp, cAs b, RB.ι_d, comp_zero, add_zero,
          cAs π₃, cAs π₂, hx', ← cAs π₂, ← cAs π₃]
      have hbφ : (π₃ ≫ π₂ ≫ x + b ≫ RB.ι) ≫ φ 0 =
          (π₃ ≫ π₂ ≫ π₁) ≫ u₂ := by
        have hk' : k ≫ RK.ι = π₂ ≫ (π₁ ≫ u₂ - x ≫ φ 0) := hk.symm
        rw [Preadditive.add_comp, cAs b, hφ0, ← cAs b, hb,
          cAs π₃ k, hk', Preadditive.comp_sub, Preadditive.comp_sub,
          cAs π₃ (π₂ ≫ x), cAs π₂ x, add_sub_cancel,
          ← cAs π₂, ← cAs π₃]
      refine ⟨T₃, (π₃ ≫ π₂) ≫ π₁,
        @epi_comp _ _ _ _ _ (π₃ ≫ π₂) (@epi_comp _ _ _ _ _ π₃ hπ₃ _ hπ₂) _ hπ₁,
        π₃ ≫ π₂ ≫ x + b ≫ RB.ι, ?_⟩
      change ((π₃ ≫ π₂) ≫ π₁) ≫ u = (π₃ ≫ π₂ ≫ x + b ≫ RB.ι) ≫ (RB.d 0 ≫ i₁ 0 + φ 0 ≫ i₂ 0)
      rw [Preadditive.comp_add, ← cAs _ _ (i₁ 0), ← cAs _ _ (i₂ 0), hbd, hbφ, ← cAs π₃ π₂ π₁]
      nth_rw 1 [hu_eq]
      simp only [Preadditive.comp_add, cAs]
    | succ m =>
      obtain ⟨T₂, π₂, hπ₂, y, hy⟩ := (hK.exact_succ m).exact_up_to_refinements _ hdiff_d
      let w : T₂ ⟶ W m := (π₂ ≫ x) ≫ i₁ m + (-y) ≫ i₂ m
      have hw1 : w ≫ p₁ m = π₂ ≫ x := by
        simp only [w, Preadditive.add_comp, cAs, h11, h21, Category.comp_id, comp_zero, add_zero]
      have hw2 : w ≫ p₂ m = -y := by
        simp only [w, Preadditive.add_comp, cAs, h12, h22, Category.comp_id, comp_zero, zero_add]
      refine ⟨T₂, π₂ ≫ π₁, @epi_comp _ _ _ _ _ π₂ hπ₂ _ hπ₁, w, ?_⟩
      change (π₂ ≫ π₁) ≫ u = w ≫ (p₁ m ≫ RB.d (m + 1) ≫ i₁ (m + 1) +
        (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) ≫ i₂ (m + 1))
      have hx' : x ≫ RB.d (m + 1) = π₁ ≫ u₁ := hx.symm
      have hy' : y ≫ RK.d m = π₂ ≫ (π₁ ≫ u₂ - x ≫ φ (m + 1)) := hy.symm
      have ht1 : w ≫ p₁ m ≫ RB.d (m + 1) = (π₂ ≫ π₁) ≫ u₁ := by
        rw [← cAs, hw1, cAs, hx', cAs]
      have ht2 : w ≫ (p₁ m ≫ φ (m + 1) - p₂ m ≫ RK.d m) = (π₂ ≫ π₁) ≫ u₂ := by
        rw [Preadditive.comp_sub, ← cAs w (p₁ m), hw1,
          ← cAs w (p₂ m), hw2, Preadditive.neg_comp, sub_neg_eq_add,
          hy', Preadditive.comp_sub, cAs π₂ x, add_sub_cancel, cAs]
      have ht1' : w ≫ (p₁ m ≫ RB.d (m + 1)) = (π₂ ≫ π₁) ≫ u₁ := by simpa [cAs] using ht1
      rw [Preadditive.comp_add, ← cAs (p₁ m) (RB.d (m + 1)) (i₁ (m + 1)), ← cAs w _ (i₁ (m + 1)),
          ht1',
        ← cAs _ _ (i₂ (m + 1)), ht2]
      nth_rw 1 [hu_eq]
      simp only [Preadditive.comp_add, cAs]
lemma hFE2 (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (hFS : (S.map F).ShortExact)
    (hB : HFE F S.X₂) (hK : HFE F S.X₃) :
    HFE F S.X₁ := by
  rcases hB with ⟨RB, hInjB, hexB, hexFB⟩
  rcases hK with ⟨RK, hInjK, hexK, hexFK⟩
  obtain ⟨φ, hφ0, hφ⟩ := ecl RB RK hexB hInjK S.g
  let W : ℕ → C := fun n => RB.X (n + 1) ⊞ RK.X n
  let RA : RightResData C S.X₁ := cRR RB RK φ hφ0 hφ W (fun _ => biprod.inl) (fun _ => biprod.inr)
      (fun _ => biprod.fst) (fun _ => biprod.snd) (fun _ => biprod.inl_fst)
      (fun _ => biprod.inr_snd) (fun _ => biprod.inl_snd) (fun _ => biprod.inr_fst)
  have hInjA : ∀ n : ℕ, Injective (RA.X n) := fun n => by
    cases n with
    | zero => exact hInjB 0
    | succ m =>
      have _ : Injective (RB.X (m + 1)) := hInjB (m + 1)
      have _ : Injective (RK.X m) := hInjK m
      change Injective (RB.X (m + 1) ⊞ RK.X m)
      exact
        { factors := fun g f _ =>
            ⟨biprod.lift (Injective.factorThru (g ≫ biprod.fst) f)
                (Injective.factorThru (g ≫ biprod.snd) f), by
              apply biprod.hom_ext
              · rw [cAs, biprod.lift_fst, Injective.comp_factorThru]
              · rw [cAs, biprod.lift_snd, Injective.comp_factorThru]⟩ }
  have hexA : RA.IsExact := crR hS RB RK hexB hexK φ hφ0 hφ W
      (fun _ => biprod.inl) (fun _ => biprod.inr) (fun _ => biprod.fst) (fun _ => biprod.snd)
      (fun _ => biprod.inl_fst) (fun _ => biprod.inr_snd)
      (fun _ => biprod.inl_snd) (fun _ => biprod.inr_fst) (fun _ => biprod.total)
  let SF : ShortComplex D := ShortComplex.mk (F.map S.f) (F.map S.g)
    (by rw [← F.map_comp, S.zero, F.map_zero])
  have hSF : SF.ShortExact :=
    { exact := sCe rfl rfl hFS.exact
      mono_f := hFS.mono_f
      epi_g := hFS.epi_g }
  have hexFA_raw :=
    crR (S := SF) hSF (RB.map F) (RK.map F) hexFB hexFK
      (fun n => F.map (φ n))
      ((F.map_comp RB.ι (φ 0)).symm.trans ((congrArg F.map hφ0).trans (F.map_comp S.g RK.ι)))
      (fun n => (F.map_comp (RB.d n) (φ (n + 1))).symm.trans
        ((congrArg F.map (hφ n)).trans (F.map_comp (φ n) (RK.d n))))
      (fun n => F.obj (W n))
      (fun n => F.map (biprod.inl : RB.X (n + 1) ⟶ W n))
      (fun n => F.map (biprod.inr : RK.X n ⟶ W n))
      (fun n => F.map (biprod.fst : W n ⟶ RB.X (n + 1)))
      (fun n => F.map (biprod.snd : W n ⟶ RK.X n))
      (fun _ =>
          (F.map_comp biprod.inl biprod.fst).symm.trans ((congrArg F.map biprod.inl_fst).trans
              (F.map_id _)))
      (fun _ =>
          (F.map_comp biprod.inr biprod.snd).symm.trans ((congrArg F.map biprod.inr_snd).trans
              (F.map_id _)))
      (fun n => by
        change F.map (biprod.inl : RB.X (n + 1) ⟶ W n) ≫ F.map biprod.snd = 0
        rw [← F.map_comp, biprod.inl_snd, F.map_zero])
      (fun n => by
        change F.map (biprod.inr : RK.X n ⟶ W n) ≫ F.map biprod.fst = 0
        rw [← F.map_comp, biprod.inr_fst, F.map_zero])
      (fun n => by
        change F.map (biprod.fst : W n ⟶ _) ≫ F.map biprod.inl +
          F.map (biprod.snd : W n ⟶ _) ≫ F.map biprod.inr = 𝟙 (F.obj (W n))
        rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id])
  have hd_eq : ∀ n, (RA.map F).d n = (match n with
        | 0 => F.map (RB.d 0) ≫ F.map biprod.inl + F.map (φ 0) ≫ F.map biprod.inr
        | m + 1 => F.map biprod.fst ≫ F.map (RB.d (m + 1)) ≫ F.map biprod.inl +
            (F.map biprod.fst ≫ F.map (φ (m + 1)) - F.map biprod.snd ≫ F.map (RK.d m)) ≫
              F.map biprod.inr) := fun n => by
    cases n <;> simp [RA, cRR, RightResData.map]
  have hexFA : (RA.map F).IsExact :=
    { mono_ι := by
        have h1 : (RA.map F).ι = F.map S.f ≫ F.map RB.ι := F.map_comp _ _
        rw [h1]; exact hexFA_raw.mono_ι
      exact_zero := by
        have h := hexFA_raw.exact_zero
        refine (ShortComplex.exact_iff_of_iso ?_).mpr h
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [cRR, RightResData.map, RA, SF])
          (by simp [cRR, RightResData.map, RA])
      exact_succ := fun n => by
        cases n with
        | zero =>
          have h := hexFA_raw.exact_succ 0
          refine (ShortComplex.exact_iff_of_iso ?_).mpr h
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [cRR, RightResData.map, RA])
            (by simp [cRR, RightResData.map, RA, Preadditive.sub_comp])
        | succ m =>
          have h := hexFA_raw.exact_succ (m + 1)
          refine (ShortComplex.exact_iff_of_iso ?_).mpr h
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simp [cRR, RightResData.map, RA, Preadditive.sub_comp])
            (by simp [cRR, RightResData.map, RA, Preadditive.sub_comp]) }
  exact ⟨RA, hInjA, hexA, hexFA⟩
def RightResData.toCochain {M : C} (R : RightResData C M) : CochainComplex C ℤ where
  X i := match i with
    | Int.ofNat n => R.X n
    | Int.negSucc _ => 0
  d i j := match i, j with
    | Int.ofNat n, Int.ofNat m => if h : n + 1 = m then R.d n ≫ eqToHom (by subst h; rfl) else 0
    | _, _ => 0
  shape i j hij := by
    change ¬ (i + 1 = j) at hij
    cases i with
    | negSucc _ => rfl
    | ofNat n => cases j with
      | negSucc _ => rfl
      | ofNat m =>
        dsimp only
        exact dif_neg (fun h => hij (by simp only [Int.ofNat_eq_natCast]; omega))
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    cases i with
    | negSucc _ => exact zero_comp
    | ofNat n => cases j with
      | negSucc _ => simp only [Int.ofNat_eq_natCast] at hij; omega
      | ofNat m => cases k with
        | negSucc _ => simp only [Int.ofNat_eq_natCast] at hjk; omega
        | ofNat l =>
          simp only [Int.ofNat_eq_natCast] at hij hjk
          have hm : n + 1 = m := by omega
          have hl : m + 1 = l := by omega
          subst hm; subst hl
          dsimp only
          simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, R.d_d]
def RightResData.aug {M : C} (R : RightResData C M) :
    (CochainComplex.singleFunctor C 0).obj M ⟶ R.toCochain where
  f i := if hi : i = 0 then
    eqToHom (by subst hi; rfl) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫
      R.ι ≫ eqToHom (show R.X 0 = R.toCochain.X i by subst hi; rfl)
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : i = 0
    · have hj : j = 1 := by omega
      subst hi; subst hj
      have h10 : ¬ ((1 : ℤ) = 0) := by omega
      have hd0 : R.toCochain.d 0 1 = R.d 0 := by
        change (if h : 0 + 1 = 1 then R.d 0 ≫ eqToHom _ else 0) = R.d 0; simp
      rw [dif_neg h10, comp_zero, dif_pos rfl, hd0]
      exact (congrArg (· ≫
          R.d 0) ((Category.id_comp _).trans (congrArg _ (Category.comp_id _)))).trans ((cAs _ _
              _).trans ((congrArg _ R.ι_d).trans comp_zero))
    · simp only [dif_neg hi, zero_comp]
      by_cases hj : j = 0
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
      · simp only [dif_neg hj, comp_zero]
lemma RightResData.quasiIso_aug {M : C} (R : RightResData C M) (hR : R.IsExact) :
    QuasiIso R.aug := by
  have _ : Mono R.ι := hR.mono_ι
  rw [quasiIso_iff]
  intro i
  cases i with
  | negSucc k =>
    rw [quasiIsoAt_iff_exactAt R.aug (Int.negSucc k)
      (HomologicalComplex.ExactAt.of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)))]
    exact HomologicalComplex.ExactAt.of_isZero (isZero_zero C)
  | ofNat n => cases n with
    | zero =>
      change QuasiIsoAt R.aug (0 : ℤ)
      rw [quasiIsoAt_iff' R.aug (-1) 0 1 (ComplexShape.prev_eq' (ComplexShape.up ℤ) (show (-1 : ℤ) +
          1 = 0 by omega)) (ComplexShape.next_eq' (ComplexShape.up ℤ) (show (0 : ℤ) + 1 =
              1 by omega))]
      have hd0 : R.toCochain.d 0 1 = R.d 0 := by
        change (if h : 0 + 1 = 1 then R.d 0 ≫ eqToHom _ else 0) = R.d 0; simp
      have hS1_f : IsZero ((R.toCochain.sc' (-1) 0 1).X₁) := isZero_zero C
      have hS0_f : IsZero (((CochainComplex.singleFunctor C 0).obj M).sc' (-1) 0 1).X₁ := by
        change IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M).X (-1))
        exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      have hS0_g : IsZero (((CochainComplex.singleFunctor C 0).obj M).sc' (-1) 0 1).X₃ := by
        change IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M).X 1)
        exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
      let S₁ := ((CochainComplex.singleFunctor C 0).obj M).sc' (-1) 0 1
      let S₂ := R.toCochain.sc' (-1) 0 1
      let ψ : S₁ ⟶ S₂ :=
          HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) (-1) 0 1 |>.map R.aug
      change ShortComplex.QuasiIso ψ
      have _ : IsIso S₁.iCycles := S₁.isIso_iCycles (hS0_g.eq_of_tgt _ _)
      have _ : IsIso S₁.homologyπ := S₁.isIso_homologyπ (hS0_f.eq_of_src _ _)
      have _ : IsIso S₂.homologyπ := S₂.isIso_homologyπ (hS1_f.eq_of_src _ _)
      have hker_R : IsLimit (KernelFork.ofι R.ι R.ι_d) := hR.exact_zero.fIsKernel
      let eM : S₁.X₂ ≅ M := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M
      have haug0 : R.aug.f 0 = eM.hom ≫ R.ι := by
        dsimp only [RightResData.aug]; rw [dif_pos rfl]
        exact (Category.id_comp _).trans (congrArg _ (Category.comp_id _))
      have hsc_g : S₂.iCycles ≫ R.d 0 = 0 := by rw [← hd0]; exact S₂.iCycles_g
      let fk1 : S₂.cycles ⟶ M := hker_R.lift (KernelFork.ofι S₂.iCycles hsc_g)
      have hfk2 : fk1 ≫ R.ι = S₂.iCycles := hker_R.fac _ WalkingParallelPair.zero
      let iS1 : S₁.X₂ ⟶ S₁.cycles := @CategoryTheory.inv _ _ _ _ S₁.iCycles ‹_›
      have hiS1_r : iS1 ≫ S₁.iCycles = 𝟙 S₁.X₂ := @IsIso.inv_hom_id _ _ _ _ S₁.iCycles ‹_›
      let invCyc : S₂.cycles ⟶ S₁.cycles := fk1 ≫ eM.inv ≫ iS1
      have hcyc_comp : ShortComplex.cyclesMap ψ ≫ S₂.iCycles = S₁.iCycles ≫ R.aug.f 0 :=
        ShortComplex.cyclesMap_i ψ
      have h1 : invCyc ≫ S₁.iCycles = fk1 ≫ eM.inv := (cAs fk1 (eM.inv ≫ iS1) S₁.iCycles).trans
          (congrArg (fk1 ≫ ·) ((cAs eM.inv iS1 S₁.iCycles).trans
            ((congrArg (eM.inv ≫ ·) hiS1_r).trans (Category.comp_id eM.inv))))
      have h3 : ShortComplex.cyclesMap ψ ≫ fk1 = S₁.iCycles ≫ eM.hom := (cancel_mono R.ι).mp
          ((cAs (ShortComplex.cyclesMap ψ) fk1 R.ι).trans
            ((congrArg (ShortComplex.cyclesMap ψ ≫ ·) hfk2).trans
              (hcyc_comp.trans ((congrArg (S₁.iCycles ≫ ·) haug0).trans
                (cAs S₁.iCycles eM.hom R.ι).symm))))
      have hl : ShortComplex.cyclesMap ψ ≫ invCyc = 𝟙 S₁.cycles := (cancel_mono S₁.iCycles).mp
          ((cAs (ShortComplex.cyclesMap ψ) invCyc S₁.iCycles).trans
            ((congrArg (ShortComplex.cyclesMap ψ ≫ ·) h1).trans
              ((cAs (ShortComplex.cyclesMap ψ) fk1 eM.inv).symm.trans
                (((congrArg (· ≫ eM.inv) h3).trans
                  ((cAs S₁.iCycles eM.hom eM.inv).trans
                    ((congrArg (S₁.iCycles ≫ ·) eM.hom_inv_id).trans
                      (Category.comp_id S₁.iCycles)))).trans
                  (Category.id_comp S₁.iCycles).symm))))
      have hr : invCyc ≫ ShortComplex.cyclesMap ψ = 𝟙 S₂.cycles := (cancel_mono S₂.iCycles).mp
          ((cAs invCyc (ShortComplex.cyclesMap ψ) S₂.iCycles).trans
            ((congrArg (invCyc ≫ ·) (hcyc_comp.trans (congrArg (S₁.iCycles ≫ ·) haug0))).trans
              ((cAs fk1 (eM.inv ≫ iS1) (S₁.iCycles ≫ eM.hom ≫ R.ι)).trans
                ((congrArg (fk1 ≫ ·)
                  ((cAs eM.inv iS1 (S₁.iCycles ≫ eM.hom ≫ R.ι)).trans
                    ((congrArg (eM.inv ≫ ·)
                      ((cAs iS1 S₁.iCycles (eM.hom ≫ R.ι)).symm.trans
                        ((congrArg (· ≫ (eM.hom ≫ R.ι)) hiS1_r).trans
                          (Category.id_comp (eM.hom ≫ R.ι))))).trans
                      ((cAs eM.inv eM.hom R.ι).symm.trans
                        ((congrArg (· ≫ R.ι) eM.inv_hom_id).trans (Category.id_comp R.ι)))))).trans
                  (hfk2.trans (Category.id_comp S₂.iCycles).symm)))))
      have _ : IsIso (ShortComplex.cyclesMap ψ) := ⟨⟨invCyc, hl, hr⟩⟩
      rw [ShortComplex.quasiIso_iff]
      have hhom : S₁.homologyπ ≫ ShortComplex.homologyMap ψ =
          ShortComplex.cyclesMap ψ ≫ S₂.homologyπ := ShortComplex.homologyπ_naturality ψ
      have _ : IsIso (S₁.homologyπ ≫ ShortComplex.homologyMap ψ) := by rw [hhom]; infer_instance
      exact IsIso.of_isIso_comp_left S₁.homologyπ _
    | succ m =>
      rw [quasiIsoAt_iff_exactAt R.aug (Int.ofNat (m + 1))
        (HomologicalComplex.ExactAt.of_isZero
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by
            simp only [Int.ofNat_eq_natCast]; omega)))]
      rw [HomologicalComplex.exactAt_iff' _ (Int.ofNat m) (Int.ofNat (m + 1)) (Int.ofNat (m + 2))
        ((ComplexShape.up ℤ).prev_eq' (show (Int.ofNat m : ℤ) + 1 = Int.ofNat (m +
            1) by simp only [Int.ofNat_eq_natCast]; omega))
        ((ComplexShape.up ℤ).next_eq' (show (Int.ofNat (m + 1) : ℤ) + 1 = Int.ofNat (m +
            2) by simp only [Int.ofNat_eq_natCast]; omega))]
      refine sCe ?_ ?_ (hR.exact_succ m)
      · change (if h : m + 1 = m + 1 then R.d m ≫ eqToHom _ else 0) = R.d m; simp
      · change (if h : m + 1 + 1 = m + 2 then R.d (m + 1) ≫ eqToHom _ else 0) = R.d (m + 1); simp
theorem rDF
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] {A : C} (hA : HFE F A) :
    Nonempty (DerivedCategory.Plus.ι.obj
      (F.rightDerivedFunctorPlus.obj ((singleFunctor C 0).obj A)) ≅
      (DerivedCategory.singleFunctor D 0).obj (F.obj A)) := by
  rcases hA with ⟨R, hInj, hexC, hexD⟩
  have hInj0 : Injective (0 : C) :=
    { factors := fun g _ _ => ⟨0, (isZero_zero C).eq_of_tgt _ _⟩ }
  let K : CochainComplex (InjectiveObject C) ℤ :=
    { X := fun i => ⟨R.toCochain.X i, by cases i with
        | ofNat n => exact hInj n
        | negSucc _ => exact hInj0⟩
      d := fun i j => ObjectProperty.homMk (R.toCochain.d i j)
      shape := fun i j hij => ObjectProperty.hom_ext _ (R.toCochain.shape i j hij)
      d_comp_d' := fun i j k hij hjk =>
        ObjectProperty.hom_ext _ (R.toCochain.d_comp_d' i j k hij hjk) }
  have hK_ge : K.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    cases i with
    | ofNat n => simp only [Int.ofNat_eq_natCast] at hi; omega
    | negSucc k =>
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _ ((isZero_zero C).eq_of_src _ _)
  let Kplus : CochainComplex.Plus (InjectiveObject C) := ⟨K, 0, hK_ge⟩
  let A0 : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj A
  let Aplus : CochainComplex.Plus C := ⟨A0, 0, inferInstance⟩
  let IKplus : CochainComplex.Plus C := (InjectiveObject.ι C).mapCochainComplexPlus.obj Kplus
  let augPlus : Aplus ⟶ IKplus := ObjectProperty.homMk (R.aug : A0 ⟶ R.toCochain)
  have _ : QuasiIso R.aug := R.quasiIso_aug hexC
  let eS : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor C 0).obj A) ≅
      (CochainComplex.singleFunctor D 0).obj (F.obj A) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i => if hi : i = 0 then
        F.mapIso (eqToIso (show ((CochainComplex.singleFunctor C 0).obj A).X i =
            ((CochainComplex.singleFunctor C 0).obj A).X 0 by rw [hi]) ≪≫
          HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A) ≪≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).symm ≪≫
          eqToIso (show ((CochainComplex.singleFunctor D 0).obj (F.obj A)).X 0 =
            ((CochainComplex.singleFunctor D 0).obj (F.obj A)).X i by rw [hi])
        else
          (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).iso
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi))
      (fun i j _ => by
        by_cases hi : i = 0
        · have hj : j ≠ 0 := by subst hi; rintro rfl; simp at *
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
        · exact (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).eq_of_src _ _)
  have _ : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.aug) := by
    let eK : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.toCochain ≅
        (R.map F).toCochain :=
      HomologicalComplex.Hom.isoOfComponents
        (fun i => match i with
          | Int.ofNat _ => Iso.refl _
          | Int.negSucc _ => F.mapZeroObject)
        (fun i j hij => by
          change i + 1 = j at hij
          cases i with
          | negSucc _ => exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
          | ofNat n => cases j with
            | negSucc _ => simp only [Int.ofNat_eq_natCast] at hij; omega
            | ofNat m =>
              have hm : m = n + 1 := by change (n : ℤ) + 1 = (m : ℤ) at hij; omega
              subst hm
              change 𝟙 _ ≫ (R.map F).toCochain.d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
                F.map (R.toCochain.d (n : ℤ) ((n + 1 : ℕ) : ℤ)) ≫ 𝟙 _
              have h1 : R.toCochain.d (Int.ofNat n) (Int.ofNat (n + 1)) = R.d n := by
                dsimp only [RightResData.toCochain]
                rw [dif_pos rfl]; exact Category.comp_id _
              have h2 : (R.map F).toCochain.d (Int.ofNat n) (Int.ofNat (n + 1)) = F.map (R.d n) :=
                  by
                dsimp only [RightResData.toCochain, RightResData.map]
                rw [dif_pos rfl]; exact Category.comp_id _
              exact (Category.id_comp _).trans (h2.trans
                ((congrArg F.map h1.symm).trans (Category.comp_id _).symm)))
    have hcomm : eS.inv ≫ (F.mapHomologicalComplex _).map R.aug ≫ eK.hom = (R.map F).aug := by
      ext i
      by_cases hi : i = 0
      · subst hi
        change eS.inv.f 0 ≫ F.map (R.aug.f 0) ≫ eK.hom.f 0 = (R.map F).aug.f 0
        have ha1 : R.aug.f 0 =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ R.ι := by
          dsimp only [RightResData.aug]; rw [dif_pos rfl]
          exact (Category.id_comp _).trans (congrArg _ (Category.comp_id _))
        have ha2 : (R.map F).aug.f 0 =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).hom ≫ F.map R.ι :=
                by
          dsimp only [RightResData.aug]; rw [dif_pos rfl]
          exact (Category.id_comp _).trans (congrArg _ (Category.comp_id _))
        have heS0 : eS.inv.f 0 =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).hom ≫
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv := by
          let uA := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A
          let uFA := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)
          have he0 : eS.hom.f 0 = F.map uA.hom ≫ uFA.inv :=
            (HomologicalComplex.Hom.isoOfComponents_hom_f _ _ (0 : ℤ)).trans
              (congrArg₂ (· ≫ ·) (congrArg F.map (Category.id_comp uA.hom))
                (Category.comp_id uFA.inv))
          have hinv : (uFA.hom ≫ F.map uA.inv) ≫ (F.map uA.hom ≫ uFA.inv) = 𝟙 _ := by
            rw [cAs, ← cAs (F.map uA.inv), ← F.map_comp,
              uA.inv_hom_id, F.map_id, Category.id_comp, uFA.hom_inv_id]
          have h1 : eS.inv.f 0 ≫ eS.hom.f 0 = 𝟙 _ := HomologicalComplex.congr_hom eS.inv_hom_id 0
          have _ : IsIso (eS.hom.f 0) := ⟨⟨eS.inv.f 0, HomologicalComplex.congr_hom eS.hom_inv_id 0,
              h1⟩⟩
          exact (cancel_mono (eS.hom.f 0)).mp (h1.trans (hinv.symm.trans (congrArg _ he0.symm)))
        have heK0 : (F.map (R.aug.f 0) ≫ eK.hom.f 0 : F.obj _ ⟶ F.obj (R.X 0)) =
            F.map (R.aug.f 0) := Category.comp_id _
        have hmid : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).hom ≫
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv) ≫
            F.map ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ R.ι) =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj A)).hom ≫ F.map R.ι :=
                by
          rw [F.map_comp, cAs, ← cAs (F.map _), ← F.map_comp,
            Iso.inv_hom_id, F.map_id, Category.id_comp]
        exact ((congrArg₂ (· ≫ ·) heS0 (heK0.trans (congrArg F.map ha1))).trans hmid).trans
          ha2.symm
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
    have _ : QuasiIso (R.map F).aug := (R.map F).quasiIso_aug hexD
    have _ : QuasiIso (eS.inv ≫ (F.mapHomologicalComplex _).map R.aug ≫ eK.hom) := by
      rw [hcomm]; infer_instance
    have heq : (F.mapHomologicalComplex _).map R.aug =
        eS.hom ≫ (eS.inv ≫ (F.mapHomologicalComplex _).map R.aug ≫ eK.hom) ≫ eK.inv := by simp
    rw [heq]; infer_instance
  let qH : (HomotopyCategory.Plus.quotient C).obj Aplus ⟶
      (HomotopyCategory.Plus.quotient C).obj IKplus :=
    (HomotopyCategory.Plus.quotient C).map augPlus
  have _ : IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj IKplus)) := inferInstance
  have hqH_qi : HomotopyCategory.Plus.quasiIso C qH := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.mem_quasiIso_iff]
    intro n
    have _ : IsIso ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map R.aug) :=
      (quasiIsoAt_iff_isIso_homologyMap R.aug n).mp (inferInstance : QuasiIsoAt R.aug n)
    exact NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n)
      R.aug |>.mpr inferInstance
  have _ : IsIso (DerivedCategory.Plus.Qh.map qH) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) qH hqH_qi
  have hFqH_qi : HomotopyCategory.Plus.quasiIso D (F.mapHomotopyCategoryPlus.map qH) := by
    rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.mem_quasiIso_iff]
    intro n
    let fD := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map R.aug
    have _ : IsIso ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map fD) :=
      (quasiIsoAt_iff_isIso_homologyMap fD n).mp (inferInstance : QuasiIsoAt fD n)
    exact (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℤ) n)
      fD).mpr inferInstance
  have _ : IsIso (DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map qH)) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D) _ hFqH_qi
  let isoPlus : F.rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj Aplus)) ≅
      DerivedCategory.Plus.Qh.obj
        (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj Aplus)) :=
    (asIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map qH))) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient C).obj IKplus))).symm ≪≫
      (asIso (DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map qH))).symm
  let isoSrc : (singleFunctor C 0).obj A ≅
      DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj Aplus) :=
    DerivedCategory.Plus.ι.preimageIso
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app A ≪≫
        (DerivedCategory.quotientCompQhIso C).app A0)
  let isoTgt : DerivedCategory.Plus.ι.obj
      (DerivedCategory.Plus.Qh.obj
        (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj Aplus))) ≅
      (DerivedCategory.singleFunctor D 0).obj (F.obj A) :=
    ((DerivedCategory.quotientCompQhIso D).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A0)).symm ≪≫
      DerivedCategory.Q.mapIso eS ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ D 0).app (F.obj A)).symm
  exact ⟨DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso isoSrc ≪≫ isoPlus) ≪≫
    isoTgt⟩
end MappingCone
end CD
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ZeroObject
noncomputable section
namespace FD
noncomputable section PIDFlasque
lemma poe {B : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (W : (Spec (.of B)).Opens) : ∃ b : B, W = basicOpen b := by
  let Ws : Set (PrimeSpectrum B) := W.1
  let I : Ideal B := PrimeSpectrum.vanishingIdeal Wsᶜ
  obtain ⟨b, hb⟩ := IsPrincipalIdealRing.principal I
  refine ⟨b, ?_⟩
  ext p
  change p ∈ Ws ↔ b ∉ p.asIdeal
  have hcl : PrimeSpectrum.zeroLocus (I : Set B) = Wsᶜ :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Wsᶜ).trans W.2.isClosed_compl.closure_eq
  have hzb : PrimeSpectrum.zeroLocus (I : Set B) = PrimeSpectrum.zeroLocus ({b} : Set B) := by
    rw [← PrimeSpectrum.zeroLocus_span ({b} : Set B), ← Ideal.submodule_span_eq, ← hb]
  have hcompl : (PrimeSpectrum.zeroLocus ({b} : Set B))ᶜ = Ws := by
    rw [← hzb, hcl, compl_compl]
  rw [← hcompl]; exact (Set.singleton_subset_iff (a := b) (s := (p.asIdeal : Set B))).not
lemma id1 {B : Type} [CommRing B] [IsDomain B]
    (J : ModuleCat.{0} B) [Injective J] (b : B) (hb : b ≠ 0) (m : J) :
    ∃ x : J, b • x = m := by
  let mulB : ModuleCat.of B B ⟶ ModuleCat.of B B := ModuleCat.ofHom (LinearMap.lsmul B B b)
  have _ : Mono mulB := (ModuleCat.mono_iff_injective mulB).mpr (fun r₁ r₂ h =>
    mul_left_cancel₀ hb h)
  let g : ModuleCat.of B B ⟶ J := ModuleCat.ofHom (LinearMap.toSpanSingleton B J m)
  let f : ModuleCat.of B B ⟶ J := Injective.factorThru g mulB
  refine ⟨f (1 : B), ?_⟩
  have h1 : f (mulB (1 : B)) = g (1 : B) := cgH (Injective.comp_factorThru g mulB) (1 : B)
  have hmul : mulB (1 : B) = b • (1 : B) := by change b * 1 = b • 1; simp
  rw [hmul, f.hom.map_smul] at h1
  simpa [g] using h1
lemma pio {B : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (Q : ModuleCat.{0} B) (hdiv : ∀ (b : B), b ≠ 0 → ∀ q : Q, ∃ x : Q, b • x = q) :
    Injective Q := by
  have hbaer : Module.Baer B Q := fun I g => by
    obtain ⟨b, hb⟩ := IsPrincipalIdealRing.principal I
    by_cases hb0 : b = 0
    · refine ⟨0, fun r hr => ?_⟩
      have hrI : r ∈ I := hr
      have hr0 : r = 0 := by
        rw [hb, hb0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.mpr rfl] at hr
        exact hr
      subst hr0
      have h0 : (⟨0, hrI⟩ : I) = 0 := rfl
      rw [h0, g.map_zero]; rfl
    · have hbI : b ∈ I := by rw [hb]; exact Ideal.subset_span (Set.mem_singleton b)
      obtain ⟨x, hx⟩ := hdiv b hb0 (g ⟨b, hbI⟩)
      refine ⟨LinearMap.toSpanSingleton B Q x, fun r hr => ?_⟩
      have hrI : r ∈ I := hr
      rw [hb] at hr
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      have hcb : (⟨c * b, hrI⟩ : I) = c • ⟨b, hbI⟩ := Subtype.ext (smul_eq_mul c b).symm
      rw [hcb, g.map_smul]
      change (c * b) • x = c • g ⟨b, hbI⟩
      rw [mul_smul, hx]
  exact (Module.injective_iff_injective_object B Q).mp (Module.Baer.injective hbaer)
lemma ttO {B : Type} [CommRing B] (M : ModuleCat.{0} B) (b : B) :
    IsLocalizedModule (.powers b)
      (AlgebraicGeometry.tilde.toOpen (R := .of B) M (basicOpen b)).hom :=
  IsLocalizedModule.of_linearEquiv (.powers b)
    (StructureSheaf.toOpenₗ B M (basicOpen b))
    ((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R := .of B) M).app
      (op (basicOpen b))).toLinearEquiv.symm
lemma piF {B : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (J : ModuleCat.{0} B) [Injective J] ⦃U V : (Spec (.of B)).Opens⦄ (h : V ≤ U) :
    Function.Surjective ((AlgebraicGeometry.tilde (R := .of B) J).presheaf.map (homOfLE h).op) := by
  obtain ⟨b, rfl⟩ := poe V
  let Sb : Submonoid B := .powers b
  let toV := AlgebraicGeometry.tilde.toOpen (R := .of B) J (basicOpen b)
  let toU := AlgebraicGeometry.tilde.toOpen (R := .of B) J U
  have _ : IsLocalizedModule Sb toV.hom := ttO J b
  intro s
  obtain ⟨ms, hmk⟩ := IsLocalizedModule.mk'_surjective Sb toV.hom s
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b ^ k = (ms.2 : B) := ms.2.2
  have hres_to : ∀ x : J,
      (AlgebraicGeometry.tilde (R := .of B) J).presheaf.map (homOfLE h).op (toU x) = toV x :=
    fun x => cgH
      (AlgebraicGeometry.tilde.toOpen_res (R := .of B) J U (basicOpen b)
        (homOfLE h)) x
  by_cases hb0 : b = 0
  · refine ⟨0, ?_⟩
    rw [map_zero]
    have h0mem : (0 : B) ∈ Sb := ⟨1, by change b ^ 1 = 0; rw [pow_one, hb0]⟩
    have h0 : IsLocalizedModule.mk' toV.hom ms.1 ms.2 = 0 :=
      (IsLocalizedModule.mk'_eq_zero' (f := toV.hom) ms.2).mpr ⟨⟨0, h0mem⟩, zero_smul B ms.1⟩
    exact hmk.symm.trans h0 |>.symm
  · obtain ⟨x, hx⟩ := id1 J (b ^ k) (pow_ne_zero k hb0) ms.1
    refine ⟨toU x, ?_⟩
    rw [hres_to]
    have hmk' : IsLocalizedModule.mk' toV.hom ms.1 ms.2 = toV.hom x := by
      rw [IsLocalizedModule.mk'_eq_iff]
      change toV.hom ms.1 = (ms.2 : B) • toV.hom x
      rw [← hk, ← toV.hom.map_smul, hx]
    exact hmk'.symm.trans hmk
lemma lsE {B : Type} [CommRing B] (Sb : Submonoid B)
    {M0 M1 M2 N0 N1 N2 : Type}
    [AddCommGroup M0] [Module B M0] [AddCommGroup M1] [Module B M1] [AddCommGroup M2] [Module B M2]
    [AddCommGroup N0] [Module B N0] [AddCommGroup N1] [Module B N1] [AddCommGroup N2] [Module B N2]
    (t0 : M0 →ₗ[B] N0) [IsLocalizedModule Sb t0]
    (t1 : M1 →ₗ[B] N1) [IsLocalizedModule Sb t1]
    (t2 : M2 →ₗ[B] N2) [IsLocalizedModule Sb t2]
    (ι : M0 →ₗ[B] M1) (π : M1 →ₗ[B] M2) (hιπ : ∀ r, π (ι r) = 0)
    (h_inj : Function.Injective ι) (h_ex : Function.Exact ι π) (h_surj : Function.Surjective π)
    (aF : N0 →ₗ[B] N1) (aG : N1 →ₗ[B] N2)
    (hF : ∀ r, aF (t0 r) = t1 (ι r)) (hG : ∀ m, aG (t1 m) = t2 (π m)) :
    Function.Injective aF ∧ Function.Exact aF aG ∧ Function.Surjective aG := by
  have hF_mk : ∀ (r : M0) (s : Sb),
      aF (IsLocalizedModule.mk' t0 r s) = IsLocalizedModule.mk' t1 (ι r) s := fun r s =>
    Eq.symm ((IsLocalizedModule.mk'_eq_iff (S := Sb) (f := t1)).mpr (by
      change t1 (ι r) = (s : B) • aF (IsLocalizedModule.mk' t0 r s)
      rw [← aF.map_smul, ← hF]; congr 1
      exact (IsLocalizedModule.mk'_cancel' t0 r s).symm))
  have hG_mk : ∀ (m : M1) (s : Sb),
      aG (IsLocalizedModule.mk' t1 m s) = IsLocalizedModule.mk' t2 (π m) s := fun m s =>
    Eq.symm ((IsLocalizedModule.mk'_eq_iff (S := Sb) (f := t2)).mpr (by
      change t2 (π m) = (s : B) • aG (IsLocalizedModule.mk' t1 m s)
      rw [← aG.map_smul, ← hG]; congr 1
      exact (IsLocalizedModule.mk'_cancel' t1 m s).symm))
  refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨fun hy => ?_, fun ⟨x, hx⟩ => ?_⟩, fun z => ?_⟩
  · obtain ⟨rs₁, rfl⟩ := IsLocalizedModule.mk'_surjective Sb t0 x₁
    obtain ⟨rs₂, rfl⟩ := IsLocalizedModule.mk'_surjective Sb t0 x₂
    obtain ⟨c, hc⟩ := (IsLocalizedModule.mk'_eq_mk'_iff t1 _ _ _ _).mp
      ((hF_mk rs₁.1 rs₁.2).symm.trans (hx.trans (hF_mk rs₂.1 rs₂.2)))
    refine (IsLocalizedModule.mk'_eq_mk'_iff t0 _ _ _ _).mpr ⟨c, h_inj ?_⟩
    change ι ((c : B) • (rs₁.2 : B) • rs₂.1) = ι ((c : B) • (rs₂.2 : B) • rs₁.1)
    rw [map_smul, map_smul, map_smul, map_smul]; exact hc
  · obtain ⟨ms, rfl⟩ := IsLocalizedModule.mk'_surjective Sb t1 y
    obtain ⟨c, hc⟩ := (IsLocalizedModule.mk'_eq_zero' t2 ms.2).mp ((hG_mk ms.1 ms.2).symm.trans hy)
    have hc' : π ((c : B) • ms.1) = 0 := by rw [map_smul]; exact hc
    obtain ⟨r, hr⟩ := (h_ex ((c : B) • ms.1)).mp hc'
    refine ⟨IsLocalizedModule.mk' t0 r (c * ms.2), (hF_mk r (c * ms.2)).trans ?_⟩
    refine (IsLocalizedModule.mk'_eq_mk'_iff t1 _ _ _ _).mpr ⟨1, ?_⟩
    simp only [one_smul]
    change ((c * ms.2 : Sb) : B) • ms.1 = (ms.2 : B) • ι r
    rw [hr, Submonoid.coe_mul, mul_comm (c : B) (ms.2 : B), mul_smul]
  · obtain ⟨rs, rfl⟩ := IsLocalizedModule.mk'_surjective Sb t0 x
    rw [← hx]; change aG (aF (IsLocalizedModule.mk' t0 rs.1 rs.2)) = 0
    rw [hF_mk, hG_mk, hιπ, IsLocalizedModule.mk'_zero]
  · obtain ⟨qs, rfl⟩ := IsLocalizedModule.mk'_surjective Sb t2 z
    obtain ⟨m, hm⟩ := h_surj qs.1
    exact ⟨IsLocalizedModule.mk' t1 m qs.2, (hG_mk m qs.2).trans (congrArg (fun q =>
        IsLocalizedModule.mk' t2 q qs.2) hm)⟩
lemma tmcL {B : Type} [CommRing B] {M N : ModuleCat.{0} B} (φ : M ⟶ N) (b : B) :
    ∃ (a : ↑((structurePresheafInModuleCat (CommRingCat.of B) M).obj (op (basicOpen b)))
        →ₗ[B] ↑((structurePresheafInModuleCat (CommRingCat.of B) N).obj (op (basicOpen b)))),
      (∀ x : M, a (StructureSheaf.toOpenₗ B M (basicOpen b) x) =
        StructureSheaf.toOpenₗ B N (basicOpen b) (φ.hom x)) ∧
      (∀ u, (((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R := .of B) N).app
          (op (basicOpen b))).inv)
          (a (((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R := .of B) M).app
            (op (basicOpen b))).hom u)) =
        ((AlgebraicGeometry.tilde.map (R := .of B) φ).val.app (op (basicOpen b))) u) := by
  let Db : Opens (PrimeSpectrum.Top B) := basicOpen b
  let eM := (AlgebraicGeometry.tilde.modulesSpecToSheafIso (R := .of B) M).app (op Db)
  let eN := (AlgebraicGeometry.tilde.modulesSpecToSheafIso (R := .of B) N).app (op Db)
  let mφ := (modulesSpecToSheaf.map (AlgebraicGeometry.tilde.map (R := .of B) φ)).1.app (op Db)
  refine ⟨(eM.inv ≫ mφ ≫ eN.hom).hom, fun x => ?_, fun u => ?_⟩
  · have h1 := cgH (AlgebraicGeometry.tilde.toOpen_map_app (R := .of B) φ Db) x
    exact (congrArg eN.hom h1).trans (cgH eN.inv_hom_id _)
  · have h1 : (eM.hom ≫ (eM.inv ≫ mφ ≫ eN.hom) ≫ eN.inv) = mφ := by simp
    exact cgH h1 u
lemma tpe {B : Type} [CommRing B] {M0 M1 M2 : ModuleCat.{0} B}
    (ι : M0 ⟶ M1) (π : M1 ⟶ M2) (hιπ : ι ≫ π = 0)
    (hi0 : Function.Injective ι) (he0 : Function.Exact ι π) (hs0 : Function.Surjective π)
    (b : B) :
    Function.Injective ((AlgebraicGeometry.tilde.map (R := .of B) ι).val.app
      (op (basicOpen b))) ∧
    Function.Exact
      ((AlgebraicGeometry.tilde.map (R := .of B) ι).val.app (op (basicOpen b)))
      ((AlgebraicGeometry.tilde.map (R := .of B) π).val.app (op (basicOpen b))) ∧
    Function.Surjective ((AlgebraicGeometry.tilde.map (R := .of B) π).val.app
      (op (basicOpen b))) := by
  obtain ⟨aF, hcF, hmF⟩ := tmcL ι b
  obtain ⟨aG, hcG, hmG⟩ := tmcL π b
  let Db : Opens (PrimeSpectrum.Top B) := basicOpen b
  let e0 := ((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R :=
      .of B) M0).app (op Db)).toLinearEquiv
  let e1 := ((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R :=
      .of B) M1).app (op Db)).toLinearEquiv
  let e2 := ((AlgebraicGeometry.tilde.modulesSpecToSheafIso (R :=
      .of B) M2).app (op Db)).toLinearEquiv
  obtain ⟨hi, he, hs⟩ := lsE (.powers b)
    (StructureSheaf.toOpenₗ B M0 Db) (StructureSheaf.toOpenₗ B M1 Db)
    (StructureSheaf.toOpenₗ B M2 Db)
    ι.hom π.hom (fun r => cgH hιπ r) hi0 he0 hs0 aF aG hcF hcG
  exact ⟨fun x₁ x₂ h => e0.injective (hi (e1.symm.injective
      ((hmF x₁).trans (h.trans (hmF x₂).symm)))),
    fun y => ⟨fun h => by
        obtain ⟨u, hu⟩ := (he (e1 y)).mp
          (e2.symm.injective ((hmG y).trans (h.trans e2.symm.map_zero.symm)))
        exact ⟨e0.symm u, (hmF (e0.symm u)).symm.trans
          ((congrArg e1.symm ((congrArg aF (e0.apply_symm_apply u)).trans hu)).trans
            (e1.symm_apply_apply y))⟩,
      fun ⟨x, hx⟩ => (hmG y).symm.trans (by
        have h1 : aF (e0 x) = e1 y := e1.symm.injective
          ((hmF x).trans (hx.trans (e1.symm_apply_apply y).symm))
        exact (congrArg e2.symm ((he (e1 y)).mpr ⟨e0 x, h1⟩)).trans e2.symm.map_zero)⟩,
    fun z => by
      obtain ⟨v, hv⟩ := hs (e2 z)
      exact ⟨e1.symm v, (hmG (e1.symm v)).symm.trans
        ((congrArg e2.symm ((congrArg aG (e1.apply_symm_apply v)).trans hv)).trans
          (e2.symm_apply_apply z))⟩⟩
lemma pet (B : Type) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] :
    ∃ (S : ShortComplex (Spec (.of B)).Modules),
      Nonempty (S.X₁ ≅ SheafOfModules.unit (Spec (.of B)).ringCatSheaf) ∧
      (∀ ⦃U V : (Spec (.of B)).Opens⦄ (h : V ≤ U),
        Function.Surjective (S.X₂.presheaf.map (homOfLE h).op)) ∧
      (∀ ⦃U V : (Spec (.of B)).Opens⦄ (h : V ≤ U),
        Function.Surjective (S.X₃.presheaf.map (homOfLE h).op)) ∧
      (∀ W : (Spec (.of B)).Opens, Function.Injective (S.f.val.app (op W)) ∧
        Function.Exact (S.f.val.app (op W)) (S.g.val.app (op W)) ∧
        Function.Surjective (S.g.val.app (op W))) := by
  let RB : ModuleCat.{0} B := ModuleCat.of B B
  let J0 : ModuleCat.{0} B := Injective.under RB
  let ι : RB ⟶ J0 := Injective.ι RB
  let J1 : ModuleCat.{0} B := cokernel ι
  let π : J0 ⟶ J1 := cokernel.π ι
  have hπ_surj : Function.Surjective π := (ModuleCat.epi_iff_surjective π).mp inferInstance
  have _ : Injective J1 := pio J1 (fun b hb q => by
    obtain ⟨m, rfl⟩ := hπ_surj q
    obtain ⟨x, hx⟩ := id1 J0 b hb m
    exact ⟨π x, by rw [← π.hom.map_smul, hx]⟩)
  let G0 : (Spec (.of B)).Modules := AlgebraicGeometry.tilde (R := .of B) J0
  let G1 : (Spec (.of B)).Modules := AlgebraicGeometry.tilde (R := .of B) J1
  let f0 : AlgebraicGeometry.tilde (R := .of B) RB ⟶ G0 := AlgebraicGeometry.tilde.map ι
  let g0 : G0 ⟶ G1 := AlgebraicGeometry.tilde.map π
  have hfg0 : f0 ≫ g0 = 0 := by
    rw [← AlgebraicGeometry.tilde.map_comp, cokernel.condition, AlgebraicGeometry.tilde.map_zero]
  have hM_inj : Function.Injective ι := (ModuleCat.mono_iff_injective ι).mp inferInstance
  have hM_ex : Function.Exact ι π := fun m => ⟨fun hm => by
      let projQ : J0 ⟶ ModuleCat.of B (J0 ⧸ LinearMap.range ι.hom) :=
        ModuleCat.ofHom (Submodule.mkQ (LinearMap.range ι.hom))
      have hproj0 : ι ≫ projQ = 0 := ModuleCat.hom_ext (LinearMap.ext (fun r =>
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨r, rfl⟩))
      let qMap : J1 ⟶ ModuleCat.of B (J0 ⧸ LinearMap.range ι.hom) := cokernel.desc ι projQ hproj0
      have hqm : Submodule.mkQ (LinearMap.range ι.hom) m = qMap (π m) :=
        (cgH (cokernel.π_desc ι projQ hproj0) m).symm
      rw [hm, map_zero] at hqm
      exact (Submodule.Quotient.mk_eq_zero _).mp hqm,
     fun ⟨r, hr⟩ => by rw [← hr]; exact cgH (cokernel.condition ι) r⟩
  refine ⟨ShortComplex.mk f0 g0 hfg0, ⟨AlgebraicGeometry.tildeSelf (R := .of B)⟩, piF J0, piF J1,
    fun W => ?_⟩
  obtain ⟨b, rfl⟩ := poe W
  exact tpe ι π (cokernel.condition ι) hM_inj hM_ex hπ_surj b
end PIDFlasque
noncomputable section FinitePres
lemma iFP {R : Type} [CommRing R] {n : ℕ} (gen : Fin n → R) :
    SheafOfModules.IsFinitePresentation.{0}
      (AlgebraicGeometry.tilde (R := .of R)
        (ModuleCat.of R (R ⧸ Ideal.span (Set.range gen)))) := by
  let I : Ideal R := Ideal.span (Set.range gen)
  let M : ModuleCat.{0} R := ModuleCat.of R (R ⧸ I)
  let oneM : M := Ideal.Quotient.mk I 1
  let s : Set M := {oneM}
  have hs : Submodule.span R s = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : (Ideal.Quotient.mk I r : M) = r • oneM := by
      change Ideal.Quotient.mk I r = Ideal.Quotient.mk I (r * 1)
      rw [mul_one]
    rw [hr]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton oneM))
  let sPt : s := ⟨oneM, Set.mem_singleton oneM⟩
  let t : Set (s →₀ R) := Set.range (fun k : Fin n => Finsupp.single sPt (gen k))
  have ht : Submodule.span R t =
      LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M)) := by
    ext f
    simp only [LinearMap.mem_ker]
    have hf_eq : f = Finsupp.single sPt (f sPt) := Finsupp.ext (fun ⟨x, hx⟩ => by
      have hxs : (⟨x, hx⟩ : s) = sPt := Subtype.ext hx
      rw [hxs, Finsupp.single_eq_same])
    have hlc : Finsupp.linearCombination R ((↑) : s → M) f = Ideal.Quotient.mk I (f sPt) := by
      nth_rw 1 [hf_eq]
      rw [Finsupp.linearCombination_single]
      change Ideal.Quotient.mk I (f sPt * 1) = Ideal.Quotient.mk I (f sPt)
      rw [mul_one]
    rw [hlc, qEZ]
    constructor
    · intro hmem
      have happ : ∀ g ∈ Submodule.span R t, g sPt ∈ I := fun g hg => Submodule.span_induction
          (fun _ ⟨k, hk⟩ => by
            rw [← hk, Finsupp.single_eq_same]; exact Ideal.subset_span ⟨k, rfl⟩)
          (by simp)
          (fun a b _ _ ha hb => by simp only [Finsupp.add_apply]; exact I.add_mem ha hb)
          (fun c a _ ha => by
            simp only [Finsupp.smul_apply, smul_eq_mul]; exact I.mul_mem_left c ha)
          hg
      exact happ f hmem
    · intro hfI
      rw [hf_eq]
      refine Submodule.span_induction
        (p := fun r _ => Finsupp.single sPt r ∈ Submodule.span R t)
        (fun r hr => by rcases hr with ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩)
        (by rw [Finsupp.single_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [Finsupp.single_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          rw [← Finsupp.smul_single]; exact Submodule.smul_mem _ c ha)
        hfI
  let P := AlgebraicGeometry.presentationTilde.{0} (R := .of R) (M := M) s hs t ht
  have hs_fin : Finite s := Set.finite_singleton oneM
  have ht_fin : Finite t := Set.finite_range _
  have _ : P.quasicoherentData.IsFinitePresentation :=
    { isFinite_presentation := fun _ =>
        { isFiniteType_generators := ⟨hs_fin⟩
          isFiniteType_relations := ⟨ht_fin⟩ } }
  exact ⟨P.quasicoherentData, inferInstance⟩
lemma iFP1 {R : Type} [CommRing R]
    (N : (Spec (.of R)).Modules) (hN : IsZero N) :
    SheafOfModules.IsFinitePresentation.{0} N := by
  let Z0 : ModuleCat.{0} R := ModuleCat.of R (R ⧸ Ideal.span (Set.range (![1] : Fin 1 → R)))
  have hfp0 : SheafOfModules.IsFinitePresentation.{0}
      (AlgebraicGeometry.tilde (R := .of R) Z0) :=
    iFP (![1] : Fin 1 → R)
  have hid0 : 𝟙 Z0 = 0 := ModuleCat.hom_ext (LinearMap.ext (fun q => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ r = 0
    rw [qEZ]
    have h1 : (1 : R) ∈ Ideal.span (Set.range (![1] : Fin 1 → R)) := Ideal.subset_span ⟨0, rfl⟩
    have hr1 := Ideal.mul_mem_left _ r h1; rwa [mul_one] at hr1))
  have hZ : IsZero (AlgebraicGeometry.tilde (R := .of R) Z0) := by
    rw [IsZero.iff_id_eq_zero, ← AlgebraicGeometry.tilde.map_id, hid0,
      AlgebraicGeometry.tilde.map_zero]
  obtain ⟨σ, hσ⟩ := hfp0
  let e : AlgebraicGeometry.tilde (R := .of R) Z0 ≅ N := hZ.iso hN
  let _ : SheafOfModules.QuasicoherentData.IsFinitePresentation σ := hσ
  exact (ObjectProperty.IsClosedUnderIsomorphisms.of_iso
    (P := SheafOfModules.isFinitePresentation (Spec (.of R)).ringCatSheaf) e) ⟨σ, hσ⟩
end FinitePres
end FD
end
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ZeroObject
noncomputable section
namespace PG
abbrev P21 : Type := MvPolynomial (Fin 2) ℂ
abbrev p1P : ℕ → Submodule ℂ P21 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
instance instGradedAlgebraP1 : GradedAlgebra p1P :=
  MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℂ)
abbrev P1S : Scheme.{0} := Proj p1P
lemma p1X (j : Fin 2) : (MvPolynomial.X j : P21) ∈ p1P 1 := isHomogeneous_X ℂ j
lemma p1X1 (j : Fin 2) : (MvPolynomial.X j : P21) ≠ 0 := MvPolynomial.X_ne_zero j
def p1P1 : p1P 0 ≃+* ℂ :=
  { toFun := fun x => MvPolynomial.eval 0 x.1
    invFun := fun c => ⟨MvPolynomial.C c, isHomogeneous_C (Fin 2) c⟩
    left_inv := fun ⟨p, hp⟩ => Subtype.ext (by
      change MvPolynomial.C (MvPolynomial.eval 0 p) = p
      have h1 : (MvPolynomial.C (MvPolynomial.eval 0 p) : P21) =
          ∑ d ∈ p.support, (MvPolynomial.C (MvPolynomial.eval 0
            (MvPolynomial.monomial d (p.coeff d))) : P21) := by
        have hp_ev : MvPolynomial.eval 0 p =
            ∑ d ∈ p.support, MvPolynomial.eval 0 (MvPolynomial.monomial d (p.coeff d)) := by
          conv_lhs => rw [p.as_sum]
          exact map_sum (MvPolynomial.eval 0) _ _
        rw [hp_ev, map_sum]
      rw [h1]
      refine (Finset.sum_congr rfl (fun d hd => ?_)).trans p.as_sum.symm
      have hd0 : d = 0 := Finsupp.ext (fun k => by
        have h1 : ∑ i : Fin 2, d i = 0 := by
          simpa [Finsupp.weight_apply,
              Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hd)
        change d k = 0; fin_cases k <;> simp [Fin.sum_univ_two] at h1 ⊢ <;> omega)
      subst hd0; simp)
    right_inv := fun c => by simp
    map_mul' := fun a b => map_mul (MvPolynomial.eval (0 : Fin 2 → ℂ)) a.1 b.1
    map_add' := fun a b => map_add (MvPolynomial.eval (0 : Fin 2 → ℂ)) a.1 b.1 }
def p1T : P1S ⟶ Spec (.of ℂ) := Proj.toSpecZero p1P ≫ Spec.map (ofHom p1P1.symm.toRingHom)
def p1E (j : Fin 2) : P21 →+* Polynomial ℂ := (eval₂Hom Polynomial.C
    (fun k : Fin 2 => if k = j then (1 : Polynomial ℂ) else Polynomial.X) :
    P21 →+* Polynomial ℂ)
lemma p1E1 (j : Fin 2) : p1E j (MvPolynomial.X j) = 1 := by
  simp [p1E]
lemma p1E2 (j : Fin 2) : p1E j (MvPolynomial.X (1 - j)) = Polynomial.X := by
  fin_cases j <;> simp [p1E]
lemma p1E3 (j : Fin 2) (c : ℂ) : p1E j (MvPolynomial.C c) = Polynomial.C c := by
  simp [p1E]
def p1H (j : Fin 2) (n : ℕ) (f : Polynomial ℂ) : P21 := ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C (f.coeff k) * MvPolynomial.X j ^ (n - k) * MvPolynomial.X (1 - j) ^ k
lemma p1H2 (j : Fin 2) (n : ℕ) (f : Polynomial ℂ) : p1H j n f ∈ p1P n := by
  refine Submodule.sum_mem _ (fun k hk => ?_)
  have hkn : k ≤ n := by simp only [Finset.mem_range] at hk; omega
  have h1 := (isHomogeneous_C (Fin 2) (f.coeff k)).mul
    ((p1X j).pow (n - k))
  have h2 := h1.mul ((p1X (1 - j)).pow k)
  change MvPolynomial.IsHomogeneous _ n
  simpa only [zero_add, one_mul, Nat.sub_add_cancel hkn] using h2
lemma p1E4 (j : Fin 2) (n : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ n) :
    p1E j (p1H j n f) = f := by
  simp only [p1H, map_sum, map_mul, map_pow, p1E3, p1E1, p1E2, one_pow, mul_one]
  simpa only [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range' f (n +
      1) (Nat.lt_succ_of_le hf)).symm
lemma p1H1 (j : Fin 2) {n : ℕ} {p : P21} (hp : p ∈ p1P n) :
    p1H j n (p1E j p) = p := by
  classical
  have hlin : ∀ a b, p1H j n (a + b) = p1H j n a + p1H j n b := fun a b => by
    simp only [p1H, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]
  have h0 : p1H j n 0 = 0 := by simp [p1H]
  rw [p.as_sum, map_sum]
  have hsum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → Polynomial ℂ),
      p1H j n (∑ d ∈ s, g d) = ∑ d ∈ s, p1H j n (g d) := fun s g =>
    Finset.induction_on s h0 (fun a s ha ih => by rw [Finset.sum_insert ha, hlin, ih,
      Finset.sum_insert ha])
  rw [hsum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdeg : d j + d (1 - j) = n := by
    have h1 : ∑ k : Fin 2, d k = n := by
      simpa [Finsupp.weight_apply,
          Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hd)
    fin_cases j <;> simpa [Fin.sum_univ_two, add_comm] using h1
  have hterm : p1E j (MvPolynomial.monomial d (p.coeff d)) =
      Polynomial.C (p.coeff d) * Polynomial.X ^ d (1 - j) := by
    rw [MvPolynomial.monomial_eq, map_mul, p1E3, Finsupp.prod, map_prod,
      Finset.prod_subset (Finset.subset_univ d.support) (fun k _ hk => by
        rw [Finsupp.notMem_support_iff.mp hk, pow_zero, map_one])]
    fin_cases j <;> simp [Fin.prod_univ_two, p1E]
  rw [hterm]
  have hmem : d (1 - j) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  simp only [p1H, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (d (1 - j))
    (fun k _ hk => by rw [if_neg hk, map_zero, zero_mul, zero_mul])
    (fun h => absurd hmem h)]
  rw [if_pos rfl, show n - d (1 - j) = d j by omega, MvPolynomial.monomial_eq, Finsupp.prod,
    Finset.prod_subset (Finset.subset_univ d.support) (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero])]
  fin_cases j <;> simp [Fin.prod_univ_two] <;> ring
def p1T3 (j : Fin 2) :
    HomogeneousLocalization.Away p1P (MvPolynomial.X j) →+* Polynomial ℂ where
  toFun x := p1E j x.num
  map_one' := by
    let o : HomogeneousLocalization.Away p1P (MvPolynomial.X j) := 1
    have heq : Localization.mk o.num ⟨o.den, o.den_mem⟩ = Localization.mk 1 1 :=
      (HomogeneousLocalization.eq_num_div_den o).symm.trans (HomogeneousLocalization.val_one.trans
          Localization.mk_one.symm)
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp heq)
    obtain ⟨k, hk⟩ := (1 : HomogeneousLocalization.Away p1P (MvPolynomial.X j)).den_mem
    have hc' : (c : P21) * (1 * (1 : HomogeneousLocalization.Away p1P (MvPolynomial.X j)).num) =
        (c : P21) * ((1 : HomogeneousLocalization.Away p1P (MvPolynomial.X j)).den * 1) := hc
    have hce := congrArg (p1E j) (mul_left_cancel₀ (by
      obtain ⟨m, hm⟩ := c.2; rw [← hm]; exact pow_ne_zero m (p1X1 j)) hc')
    simp only [one_mul, mul_one, ← hk, map_pow, p1E1, one_pow] at hce
    exact hce
  map_zero' := by
    let o : HomogeneousLocalization.Away p1P (MvPolynomial.X j) := 0
    have heq : Localization.mk o.num ⟨o.den, o.den_mem⟩ = Localization.mk 0 1 :=
      (HomogeneousLocalization.eq_num_div_den o).symm.trans (HomogeneousLocalization.val_zero.trans
          (Localization.mk_zero (1 : powers (MvPolynomial.X j))).symm)
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp heq)
    have hc0 : (c : P21) ≠ 0 := by
      obtain ⟨m, hm⟩ := c.2; rw [← hm]; exact pow_ne_zero m (p1X1 j)
    have hce := congrArg (p1E j) (mul_left_cancel₀ hc0 hc)
    simpa using hce
  map_mul' x y := by
    have heq : Localization.mk (x * y).num ⟨(x * y).den, (x * y).den_mem⟩ =
        Localization.mk (x.num * y.num) (⟨x.den, x.den_mem⟩ * ⟨y.den, y.den_mem⟩) :=
      (HomogeneousLocalization.eq_num_div_den (x * y)).symm.trans
        ((HomogeneousLocalization.val_mul x y).trans
          (by rw [HomogeneousLocalization.eq_num_div_den x,
                  HomogeneousLocalization.eq_num_div_den y, Localization.mk_mul]))
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp heq)
    have hden : ∀ d ∈ powers (MvPolynomial.X j : P21), p1E j d = 1 := by
      rintro _ ⟨m, rfl⟩; rw [map_pow, p1E1, one_pow]
    have hce := congrArg (p1E j) hc
    change p1E j (c.1 * ((x.den * y.den) * (x * y).num)) =
      p1E j (c.1 * ((x * y).den * (x.num * y.num))) at hce
    simp only [map_mul, hden _ c.2, hden _ x.den_mem, hden _ y.den_mem, hden _ (x * y).den_mem,
      one_mul] at hce
    exact hce
  map_add' x y := by
    have heq : Localization.mk (x + y).num ⟨(x + y).den, (x + y).den_mem⟩ =
        Localization.mk ((x.den : P21) * y.num + (y.den : P21) * x.num)
          (⟨x.den, x.den_mem⟩ * ⟨y.den, y.den_mem⟩) :=
      (HomogeneousLocalization.eq_num_div_den (x + y)).symm.trans
        ((HomogeneousLocalization.val_add x y).trans
          (by rw [HomogeneousLocalization.eq_num_div_den x,
                  HomogeneousLocalization.eq_num_div_den y, Localization.add_mk]))
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp heq)
    have hden : ∀ d ∈ powers (MvPolynomial.X j : P21), p1E j d = 1 := by
      rintro _ ⟨m, rfl⟩; rw [map_pow, p1E1, one_pow]
    have hce := congrArg (p1E j) hc
    change p1E j (c.1 * ((x.den * y.den) * (x + y).num)) =
      p1E j (c.1 * ((x + y).den * (x.den * y.num + y.den * x.num))) at hce
    simp only [map_mul, map_add, hden _ c.2, hden _ x.den_mem, hden _ y.den_mem,
      hden _ (x + y).den_mem, one_mul] at hce
    rw [add_comm (p1E j y.num)] at hce; exact hce
lemma p1T2 (j : Fin 2) (n : ℕ) (a : P21) (ha : a ∈ p1P (n • 1)) :
    p1T3 j (HomogeneousLocalization.Away.mk p1P (p1X j) n a ha) =
      p1E j a := by
  let w := HomogeneousLocalization.Away.mk p1P (p1X j) n a ha
  have heq : Localization.mk w.num ⟨w.den, w.den_mem⟩ =
      Localization.mk a (⟨MvPolynomial.X j ^ n, n, rfl⟩ : powers (MvPolynomial.X j)) :=
    (HomogeneousLocalization.eq_num_div_den w).symm.trans (hVMk _ _ _ _ _)
  obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp heq)
  have hden : ∀ d ∈ powers (MvPolynomial.X j : P21), p1E j d = 1 := by
    rintro _ ⟨m, rfl⟩; rw [map_pow, p1E1, one_pow]
  have hce := congrArg (p1E j) hc
  change p1E j (c.1 * (MvPolynomial.X j ^ n * w.num)) = p1E j (c.1 * (w.den * a)) at hce
  simp only [map_mul, hden _ c.2, hden _ w.den_mem, map_pow, p1E1, one_pow, one_mul] at hce
  exact hce
def p1F (j : Fin 2) :
    Polynomial ℂ →+* HomogeneousLocalization.Away p1P (MvPolynomial.X j) :=
  Polynomial.eval₂RingHom
    ((HomogeneousLocalization.fromZeroRingHom p1P (.powers (MvPolynomial.X j))).comp
      p1P1.symm.toRingHom)
    (HomogeneousLocalization.Away.mk p1P (p1X j) 1 (MvPolynomial.X (1 - j))
      (by simpa using p1X (1 - j)))
lemma p1T4 (j : Fin 2) :
    (p1T3 j).comp (p1F j) = RingHom.id (Polynomial ℂ) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [rAp, RingHom.id_apply, p1F, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have hmk : HomogeneousLocalization.fromZeroRingHom p1P (.powers (MvPolynomial.X j))
        (p1P1.symm c) =
        HomogeneousLocalization.Away.mk p1P (p1X j) 0 (MvPolynomial.C c)
          (isHomogeneous_C (Fin 2) c) := by
      rw [HomogeneousLocalization.ext_iff_val]; rfl
    exact (congrArg (p1T3 j) hmk).trans
      ((p1T2 j 0 (MvPolynomial.C c) _).trans (p1E3 j c))
  · simp only [rAp, RingHom.id_apply, p1F, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      p1T2, p1E2]
lemma p1F1 (j : Fin 2) :
    (p1F j).comp (p1T3 j) = RingHom.id _ :=
  RingHom.ext (fun x => by
    simp only [rAp, RingHom.id_apply]
    have hinj : Function.Injective (p1T3 j) := fun u v huv => by
      obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective p1P (p1X j) u
      obtain ⟨m, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective p1P (p1X j) v
      rw [p1T2, p1T2] at huv
      have ha' : a ∈ p1P n := by simpa using ha
      have hb' : b ∈ p1P m := by simpa using hb
      have h1 : p1H j (n + m) (p1E j a) = MvPolynomial.X j ^ m * a := by
        have hma : MvPolynomial.X j ^ m * a ∈ p1P (n + m) := by
          simpa [add_comm, one_mul] using ((p1X j).pow m).mul ha'
        have hev : p1E j (MvPolynomial.X j ^ m * a) = p1E j a := by
          simp [p1E1]
        rw [← hev]; exact p1H1 j hma
      have h2 : p1H j (n + m) (p1E j b) = MvPolynomial.X j ^ n * b := by
        have hnb : MvPolynomial.X j ^ n * b ∈ p1P (n + m) := by
          simpa [one_mul] using ((p1X j).pow n).mul hb'
        have hev : p1E j (MvPolynomial.X j ^ n * b) = p1E j b := by
          simp [p1E1]
        rw [← hev]; exact p1H1 j hnb
      rw [HomogeneousLocalization.ext_iff_val, hVMk,
        hVMk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by
        change 1 * (MvPolynomial.X j ^ m * a) = 1 * (MvPolynomial.X j ^ n * b)
        rw [← h1, ← h2, huv]⟩
    exact hinj (RingHom.congr_fun (p1T4 j) (p1T3 j x)))
def p1C8 (j : Fin 2) :
    Spec (.of (Polynomial ℂ)) ≅ Spec (.of (HomogeneousLocalization.Away p1P (MvPolynomial.X j)))
        where
  hom := Spec.map (ofHom (p1T3 j))
  inv := Spec.map (ofHom (p1F j))
  hom_inv_id := by rw [← sMC, ← oHC, p1T4]; exact Spec.map_id _
  inv_hom_id := by rw [← sMC, ← oHC, p1F1]; exact Spec.map_id _
def p1C (j : Fin 2) : Spec (.of (Polynomial ℂ)) ⟶ P1S :=
  (p1C8 j).hom ≫ awayι p1P (MvPolynomial.X j) (p1X j) Nat.zero_lt_one
instance instIsOpenImmersionP1Chart (j : Fin 2) : IsOpenImmersion (p1C j) :=
  MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
lemma p1C1 (j : Fin 2) :
    (p1C j).opensRange = Proj.basicOpen p1P (MvPolynomial.X j) := by
  dsimp only [p1C]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
lemma p1C7 (y : P1S) :
    y ∈ Proj.basicOpen p1P (MvPolynomial.X 0) ∨
    y ∈ Proj.basicOpen p1P (MvPolynomial.X 1) := by
  by_contra h
  push Not at h
  have h0 : (MvPolynomial.X 0 : P21) ∈ y.asHomogeneousIdeal := Set.notMem_compl_iff.mp h.1
  have h1 : (MvPolynomial.X 1 : P21) ∈ y.asHomogeneousIdeal := Set.notMem_compl_iff.mp h.2
  have hirrel : irrelevant p1P ≤ y.asHomogeneousIdeal := by
    intro p hp
    rw [p.as_sum]
    refine y.asHomogeneousIdeal.toIdeal.sum_mem (fun d hd => ?_)
    by_cases hd0 : d = 0
    · subst hd0
      have hc0 : p.coeff 0 = 0 := by
        have hproj : (DirectSum.decompose p1P p 0).1 = MvPolynomial.C (p.coeff 0) :=
          (MvPolynomial.decomposition.decompose'_apply p 0).trans
            (MvPolynomial.homogeneousComponent_zero p)
        have hp0 : (DirectSum.decompose p1P p 0).1 = 0 :=
          (HomogeneousIdeal.mem_irrelevant_iff p1P p).mp hp
        exact MvPolynomial.C_injective (Fin 2) ℂ
          (hproj.symm.trans (hp0.trans (map_zero MvPolynomial.C).symm))
      simp [hc0]
    · have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hd0 (Finsupp.ext (fun k => by fin_cases k; exact hall.1; exact hall.2))
      rw [MvPolynomial.monomial_eq, Finsupp.prod,
        Finset.prod_subset (Finset.subset_univ d.support) (fun k _ hk => by
          rw [Finsupp.notMem_support_iff.mp hk, pow_zero]), Fin.prod_univ_two]
      rcases hne with hne0 | hne1
      · exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _
          (y.asHomogeneousIdeal.toIdeal.mul_mem_right _
            (y.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h0 _ (Nat.pos_of_ne_zero hne0)))
      · exact y.asHomogeneousIdeal.toIdeal.mul_mem_left _
          (y.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (y.asHomogeneousIdeal.toIdeal.pow_mem_of_mem h1 _ (Nat.pos_of_ne_zero hne1)))
  exact y.not_irrelevant_le hirrel
lemma p1C4 (j : Fin 2) :
    p1C j ≫ p1T = Spec.map (ofHom (algebraMap ℂ (Polynomial ℂ))) := by
  have h1 : awayι p1P (MvPolynomial.X j) (p1X j) Nat.zero_lt_one ≫ p1T =
      Spec.map (ofHom (HomogeneousLocalization.fromZeroRingHom p1P
        (.powers (MvPolynomial.X j)))) ≫
        Spec.map (ofHom p1P1.symm.toRingHom) := by
    dsimp only [p1T]; rw [← cAs, Proj.awayι_toSpecZero]
  dsimp only [p1C]; rw [cAs, h1]; dsimp only [p1C8]
  rw [← cAs, ← sMC, ← sMC]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun c => ?_)))
  change p1T3 j (HomogeneousLocalization.fromZeroRingHom p1P _ (p1P1.symm c)) = Polynomial.C c
  have hmk : HomogeneousLocalization.fromZeroRingHom p1P (.powers (MvPolynomial.X j))
      (p1P1.symm c) =
      HomogeneousLocalization.Away.mk p1P (p1X j) 0 (MvPolynomial.C c)
        (isHomogeneous_C (Fin 2) c) := by
    rw [HomogeneousLocalization.ext_iff_val]; rfl
  exact (congrArg (p1T3 j) hmk).trans
    ((p1T2 j 0 (MvPolynomial.C c) _).trans (p1E3 j c))
lemma p1C6 (j : Fin 2) :
    p1C j ⁻¹ᵁ Proj.basicOpen p1P (MvPolynomial.X (1 - j)) =
      basicOpen (Polynomial.X : Polynomial ℂ) := by
  ext q
  let r := (p1C8 j).hom.base q
  let eIso := Proj.basicOpenIsoSpec p1P (MvPolynomial.X j) (p1X j) Nat.zero_lt_one
  let pSub := eIso.inv.base r
  have hrp : eIso.hom.base pSub = r := by
    change (eIso.inv ≫ eIso.hom).base r = r; rw [Iso.inv_hom_id]; rfl
  have hpre := AlgebraicGeometry.ProjIsoSpecTopComponent.toSpec_preimage_basicOpen
    (𝒜 := p1P) (f := MvPolynomial.X j)
    { deg := 1
      num := ⟨MvPolynomial.X (1 - j), p1X (1 - j)⟩
      den := ⟨MvPolynomial.X j, p1X j⟩
      den_mem := ⟨1, pow_one _⟩ }
  have hmem := Set.ext_iff.mp hpre pSub
  have hmk : HomogeneousLocalization.mk
      ({ deg := 1
         num := ⟨MvPolynomial.X (1 - j), p1X (1 - j)⟩
         den := ⟨MvPolynomial.X j, p1X j⟩
         den_mem := ⟨1, pow_one _⟩ } :
        HomogeneousLocalization.NumDenSameDeg p1P (.powers (MvPolynomial.X j))) =
      HomogeneousLocalization.Away.mk p1P (p1X j) 1 (MvPolynomial.X (1 - j))
        (by simpa using p1X (1 - j)) := by
    rw [HomogeneousLocalization.ext_iff_val]
    simp only [HomogeneousLocalization.val_mk, hVMk]
    congr 1; exact Subtype.ext (pow_one _).symm
  have hL : (pSub ∈ Subtype.val ⁻¹'
      (ProjectiveSpectrum.basicOpen p1P (MvPolynomial.X (1 - j)) :
        Set (ProjectiveSpectrum p1P))) ↔
      pSub.1 ∈ ProjectiveSpectrum.basicOpen p1P (MvPolynomial.X (1 - j)) := Iff.rfl
  let wj := HomogeneousLocalization.Away.mk p1P (p1X j) 1 (MvPolynomial.X (1 - j))
    (by simpa using p1X (1 - j))
  have hR : (pSub ∈ (ProjIsoSpecTopComponent.toSpec p1P (MvPolynomial.X j)).hom ⁻¹'
      (basicOpen wj).1) ↔
      r ∈ basicOpen wj := by
    have hf_eq : Scheme.forgetToLocallyRingedSpace.map
        (Proj.basicOpenToSpec p1P (MvPolynomial.X j)) =
        ProjectiveSpectrum.Proj.toSpec p1P (MvPolynomial.X j) := by
      refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
      dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
      simp only [cAs, ← sMC]; rfl
    have hto : (ProjIsoSpecTopComponent.toSpec p1P (MvPolynomial.X j)).hom pSub = r := by
      rw [← hrp]; dsimp only [eIso]; rw [Proj.basicOpenIsoSpec_hom]
      exact (ProjectiveSpectrum.Proj.toSpec_base_apply_eq p1P pSub).symm.trans
        (congrArg (fun φ => φ.base.hom pSub) hf_eq).symm
    exact Iff.of_eq (congrArg (· ∈ (basicOpen wj).1) hto)
  rw [hmk] at hmem
  have h1 : (p1C j).base q ∈ Proj.basicOpen p1P (MvPolynomial.X (1 - j)) ↔
      wj ∉ r.asIdeal := hL.symm.trans (hmem.symm.trans hR)
  have htp : p1T3 j wj = Polynomial.X := by
    rw [p1T2, p1E2]
  exact h1.trans (not_congr (htp ▸ Iff.rfl))
abbrev Laur : Type := Away (Polynomial.X : Polynomial ℂ)
instance instIsDomainLaur : IsDomain Laur := IsLocalization.isDomain_localization
    (show powers (Polynomial.X : Polynomial ℂ) ≤ nonZeroDivisors (Polynomial ℂ) from
      fun _ ⟨k, hk⟩ => hk ▸ Submonoid.pow_mem _
        (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) k)
instance instIsPIDLaur : IsPrincipalIdealRing Laur := ⟨fun I => by
    obtain ⟨a, ha⟩ :=
        IsPrincipalIdealRing.principal (Ideal.comap (algebraMap (Polynomial ℂ) Laur) I)
    refine ⟨algebraMap (Polynomial ℂ) Laur a, ?_⟩
    change I = Ideal.span ({algebraMap (Polynomial ℂ) Laur a} : Set Laur)
    have hsp : Ideal.span ({a} : Set (Polynomial ℂ)) =
        Ideal.comap (algebraMap (Polynomial ℂ) Laur) I := ha.symm
    rw [← Set.image_singleton (f := algebraMap (Polynomial ℂ) Laur), ← Ideal.map_span, hsp,
      IsLocalization.map_under (.powers (Polynomial.X : Polynomial ℂ)) Laur I]⟩
def lTI : Laur := IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℂ)
lemma ltm :
    algebraMap (Polynomial ℂ) Laur Polynomial.X * lTI = 1 :=
  lMIS (Polynomial.X : Polynomial ℂ)
def lFC : Polynomial ℂ →+* Laur :=
  Polynomial.eval₂RingHom ((algebraMap (Polynomial ℂ) Laur).comp Polynomial.C) lTI
def p1C3 : Spec (.of Laur) ⟶ P1S := Spec.map (ofHom (algebraMap (Polynomial ℂ) Laur)) ≫ p1C 0
lemma p1C2 :
    p1C3 = Spec.map (ofHom lFC) ≫ p1C 1 := by
  let x01 : P21 := MvPolynomial.X 0 * MvPolynomial.X 1
  let A01 := HomogeneousLocalization.Away p1P x01
  have hx01 : x01 ∈ p1P (1 + 1) := SetLike.mul_mem_graded (p1X 0) (p1X 1)
  let m0 : HomogeneousLocalization.Away p1P (MvPolynomial.X 0) →+* A01 := awayMap p1P (p1X 1) rfl
  let m1 : HomogeneousLocalization.Away p1P (MvPolynomial.X 1) →+* A01 :=
    awayMap p1P (p1X 0) (mul_comm _ _)
  let u01 : A01 := m0 (p1F 0 Polynomial.X)
  let v01 : A01 := m1 (p1F 1 Polynomial.X)
  have hp_mk : ∀ (j : Fin 2), p1F j Polynomial.X =
      HomogeneousLocalization.Away.mk p1P (p1X j) 1 (MvPolynomial.X (1 - j))
        (by simpa using p1X (1 - j)) := fun j => by
    simp [p1F]
  have hu_val : u01.val = Localization.mk (MvPolynomial.X 1 ^ 2)
      (⟨x01, 1, pow_one x01⟩ : powers x01) := by
    dsimp only [u01, m0]; rw [hp_mk 0, hAwM,
      hVMk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    change (1 : P21) * (x01 * (MvPolynomial.X (1 - 0) * MvPolynomial.X 1 ^ 1)) =
      1 * (x01 ^ 1 * MvPolynomial.X 1 ^ 2)
    dsimp only [x01]; norm_num; ring
  have hv_val : v01.val = Localization.mk (MvPolynomial.X 0 ^ 2)
      (⟨x01, 1, pow_one x01⟩ : powers x01) := by
    dsimp only [v01, m1]; rw [hp_mk 1, hAwM,
      hVMk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    change (1 : P21) * (x01 * (MvPolynomial.X (1 - 1) * MvPolynomial.X 0 ^ 1)) =
      1 * (x01 ^ 1 * MvPolynomial.X 0 ^ 2)
    dsimp only [x01]; norm_num; ring
  have huv : u01 * v01 = 1 := by
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
      HomogeneousLocalization.val_one, hu_val, hv_val, Localization.mk_mul,
      ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    change (1 : P21) * (1 * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2)) = 1 * ((x01 * x01) * 1)
    dsimp only [x01]; ring
  have hu_unit : IsUnit u01 := ⟨⟨u01, v01, huv, mul_comm u01 v01 ▸ huv⟩, rfl⟩
  have hto_u : ∀ y : powers (Polynomial.X : Polynomial ℂ),
      IsUnit ((m0.comp (p1F 0)) y) := by
    rintro ⟨_, k, rfl⟩; simp only [rAp, map_pow]; exact hu_unit.pow k
  let toA01 : Laur →+* A01 := IsLocalization.lift (M := .powers Polynomial.X) hto_u
  have hto_eq : ∀ f : Polynomial ℂ, toA01 (algebraMap (Polynomial ℂ) Laur f) =
      m0 (p1F 0 f) := IsLocalization.lift_eq (M := .powers Polynomial.X) hto_u
  let ev01 : P21 →+* Laur := eval₂Hom ((algebraMap (Polynomial ℂ) Laur).comp Polynomial.C)
      ![1, algebraMap (Polynomial ℂ) Laur Polynomial.X]
  have hev_x01 : ev01 x01 = algebraMap (Polynomial ℂ) Laur Polynomial.X := by
    simp [ev01, x01]
  have hfr_u : ∀ y : powers x01, IsUnit (ev01 y) := by
    rintro ⟨_, k, rfl⟩; rw [map_pow, hev_x01]
    exact (IsLocalization.Away.algebraMap_isUnit Polynomial.X (S := Laur)).pow k
  let locToLaur : Away x01 →+* Laur :=
    IsLocalization.lift (M := .powers x01) hfr_u
  let fromA01 : A01 →+* Laur := locToLaur.comp (algebraMap A01 (Away x01))
  have hc_from : ∀ (j : Fin 2) (c : ℂ), p1F j (Polynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom p1P (.powers (MvPolynomial.X j))
        (p1P1.symm c) := fun j c => by simp [p1F]
  have hfrom_to : fromA01.comp toA01 = RingHom.id Laur := by
    apply IsLocalization.ringHom_ext (powers (Polynomial.X : Polynomial ℂ))
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [rAp, RingHom.id_apply, hto_eq]
      have h1 : (m0 (p1F 0 (Polynomial.C c))).val =
          algebraMap P21 (Away x01) (MvPolynomial.C c) := by
        rw [hc_from 0 c, HomogeneousLocalization.awayMap_fromZeroRingHom]
        exact Localization.mk_one_eq_algebraMap (MvPolynomial.C c)
      change locToLaur (m0 (p1F 0 (Polynomial.C c))).val = _
      rw [h1, IsLocalization.lift_eq]; simp [ev01]
    · simp only [rAp, RingHom.id_apply, hto_eq]
      change locToLaur u01.val = algebraMap (Polynomial ℂ) Laur Polynomial.X
      rw [hu_val, lMkE, IsLocalization.lift_mk'_spec, map_pow]
      simp [ev01, hev_x01, sq]
  have htInv : toA01 lTI = v01 := hu_unit.mul_left_cancel (by
      rw [huv, ← show toA01 (algebraMap (Polynomial ℂ) Laur Polynomial.X) =
          u01 from hto_eq Polynomial.X,
        ← map_mul, ltm, map_one])
  have hto_from : toA01.comp fromA01 = RingHom.id A01 := by
    apply RingHom.ext; intro z
    induction z using Quotient.inductionOn' with
    | h nd =>
      let d := nd.deg; let a := nd.num.1; have ha := nd.num.2
      let b := nd.den.1; have hb := nd.den.2; have hbm := nd.den_mem
      have hbm' := nd.den_mem
      obtain ⟨k, hbk⟩ : ∃ k : ℕ, x01 ^ k = b := hbm'
      change toA01 (locToLaur (Localization.mk a ⟨b, hbm⟩)) =
        HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩
      have hbd : b ∈ p1P (2 * k) := by
        rw [← hbk]
        have hx2 : x01 ∈ p1P 2 := hx01
        simpa [mul_comm] using SetLike.pow_mem_graded k hx2
      have hb0 : b ≠ 0 := fun h0 => pow_ne_zero k (mul_ne_zero (p1X1 0) (p1X1 1)) (hbk.trans h0)
      have hdk : d = 2 * k := DirectSum.degree_eq_of_mem_mem p1P hb hbd hb0
      have hmon : ∀ (e : Fin 2 →₀ ℕ) (he : e 0 + e 1 = 2 * k) (c : ℂ),
          toA01 (locToLaur (Localization.mk (MvPolynomial.monomial e c) ⟨b, hbm⟩)) =
          HomogeneousLocalization.mk ⟨d, ⟨MvPolynomial.monomial e c, by
            rw [hdk]; intro e' he'
            rw [MvPolynomial.coeff_monomial] at he'
            split_ifs at he' with h
            · subst h; simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
            · exact absurd rfl he'⟩, ⟨b, hb⟩, hbm⟩ := by
        intro e he c
        have hme : MvPolynomial.monomial e c =
            MvPolynomial.C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod,
            Finset.prod_subset (Finset.subset_univ e.support) (fun i _ hi => by
              rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_two, mul_assoc]
        have hlhs : locToLaur (Localization.mk (MvPolynomial.monomial e c) ⟨b, hbm⟩) =
            algebraMap (Polynomial ℂ) Laur (Polynomial.C c) *
              (algebraMap (Polynomial ℂ) Laur Polynomial.X ^ e 1 * lTI ^ k) := by
          rw [lMkE, IsLocalization.lift_mk'_spec]
          have hbv : ev01 b = algebraMap (Polynomial ℂ) Laur Polynomial.X ^ k := by
            rw [← hbk, map_pow, hev_x01]
          have hav : ev01 (MvPolynomial.monomial e c) =
              algebraMap (Polynomial ℂ) Laur (Polynomial.C c) *
                algebraMap (Polynomial ℂ) Laur Polynomial.X ^ e 1 := by
            rw [hme]; simp [ev01]
          rw [hav, hbv]
          calc algebraMap (Polynomial ℂ) Laur (Polynomial.C c) *
                algebraMap (Polynomial ℂ) Laur Polynomial.X ^ e 1
              = algebraMap (Polynomial ℂ) Laur (Polynomial.C c) *
                algebraMap (Polynomial ℂ) Laur Polynomial.X ^ e 1 *
                (algebraMap (Polynomial ℂ) Laur Polynomial.X * lTI) ^ k := by
                  rw [ltm, one_pow, mul_one]
            _ = _ := by rw [mul_pow]; ring
        have hc_val : (toA01 (algebraMap (Polynomial ℂ) Laur (Polynomial.C c))).val =
            Localization.mk (MvPolynomial.C c) (1 : powers x01) := by
          rw [hto_eq, hc_from 0 c, HomogeneousLocalization.awayMap_fromZeroRingHom]; rfl
        rw [hlhs, map_mul, map_mul, map_pow, map_pow, hto_eq Polynomial.X, htInv,
          HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
          HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
          HomogeneousLocalization.val_pow, hc_val, hu_val, hv_val,
          HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_pow,
          Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
          Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        change (1 : P21) * (b * (MvPolynomial.C c *
            ((MvPolynomial.X 1 ^ 2) ^ e 1 * (MvPolynomial.X 0 ^ 2) ^ k))) =
          1 * ((1 * (x01 ^ e 1 * x01 ^ k)) * MvPolynomial.monomial e c)
        rw [← hbk, hme]; dsimp only [x01]
        simp only [one_mul, mul_pow, ← pow_mul]
        calc (MvPolynomial.X (0 : Fin 2) : P21) ^ k * MvPolynomial.X 1 ^ k *
              (MvPolynomial.C c * (MvPolynomial.X 1 ^ (2 * e 1) * MvPolynomial.X 0 ^ (2 * k)))
            = MvPolynomial.C c * MvPolynomial.X 0 ^ (k + 2 * k) *
              MvPolynomial.X 1 ^ (k + 2 * e 1) := by ring
          _ = MvPolynomial.C c * MvPolynomial.X 0 ^ (e 1 + k + e 0) *
              MvPolynomial.X 1 ^ (e 1 + k + e 1) := by
                rw [show k + 2 * k = e 1 + k + e 0 by omega,
                    show k + 2 * e 1 = e 1 + k + e 1 by omega]
          _ = _ := by simp only [pow_add]; ring
      have ha_sum := a.as_sum
      have hdeg_e : ∀ e ∈ a.support, e 0 + e 1 = 2 * k := fun e he => by
        have h1 := ha (MvPolynomial.mem_support_iff.mp he)
        change _ = d at h1; rw [hdk] at h1
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
      have hls : ∀ s : Finset (Fin 2 →₀ ℕ),
          (Localization.mk (∑ e ∈ s, MvPolynomial.monomial e (a.coeff e))
            (⟨b, hbm⟩ : powers x01)) =
          ∑ e ∈ s, Localization.mk (MvPolynomial.monomial e (a.coeff e)) ⟨b, hbm⟩ := fun s =>
        Finset.induction_on s (Localization.mk_zero _) fun e s hes ih => by
          rw [Finset.sum_insert hes, Finset.sum_insert hes, ← Localization.add_mk_self, ih]
      have hmk_sum : HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩ =
          ∑ e ∈ a.support, toA01 (locToLaur
            (Localization.mk (MvPolynomial.monomial e (a.coeff e)) ⟨b, hbm⟩)) := by
        rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mk]
        change Localization.mk a ⟨b, hbm⟩ = algebraMap A01 (Away x01) _
        rw [map_sum]
        conv_lhs => rw [ha_sum]
        rw [hls]
        exact Finset.sum_congr rfl fun e he => by
          rw [hmon e (hdeg_e e he) (a.coeff e)]; rfl
      have hl_sum : toA01 (locToLaur (Localization.mk a ⟨b, hbm⟩)) =
          ∑ e ∈ a.support, toA01 (locToLaur
            (Localization.mk (MvPolynomial.monomial e (a.coeff e)) ⟨b, hbm⟩)) := by
        conv_lhs => rw [ha_sum]
        rw [hls]; exact map_sum (toA01.comp locToLaur) _ _
      exact hl_sum.trans hmk_sum.symm
  have h1_comm : toA01.comp lFC = m1.comp (p1F 1) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp only [rAp, lFC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hto_eq, hc_from]
      dsimp only [m0, m1]
      rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
        HomogeneousLocalization.awayMap_fromZeroRingHom]
    · simp only [rAp, lFC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, htInv, v01]
  have _ : IsIso (Spec.map (ofHom toA01)) := ⟨Spec.map (ofHom fromA01),
      by rw [← sMC, ← oHC, hto_from]; exact Spec.map_id _,
      by rw [← sMC, ← oHC, hfrom_to]; exact Spec.map_id _⟩
  apply (cancel_epi (Spec.map (ofHom toA01))).mp
  have hL : Spec.map (ofHom toA01) ≫ p1C3 =
      awayι p1P x01 hx01 (by omega) := by
    dsimp only [p1C3, p1C, p1C8]
    rw [← cAs, ← cAs, ← sMC, ← sMC, ← oHC, ← oHC]
    have hc0 : (toA01.comp (algebraMap (Polynomial ℂ) Laur)).comp (p1T3 0) = m0 := by
      rw [show toA01.comp (algebraMap (Polynomial ℂ) Laur) =
        m0.comp (p1F 0) from RingHom.ext hto_eq,
        RingHom.comp_assoc, p1F1, RingHom.comp_id]
    rw [hc0]
    exact Proj.SpecMap_awayMap_awayι p1P (p1X 0) Nat.zero_lt_one (p1X 1) rfl
  have hR : Spec.map (ofHom toA01) ≫ (Spec.map (ofHom lFC) ≫ p1C 1) =
      awayι p1P x01 hx01 (by omega) := by
    dsimp only [p1C, p1C8]
    rw [← cAs, ← cAs, ← sMC, ← sMC, ← oHC, ← oHC]
    have hc1 : (toA01.comp lFC).comp (p1T3 1) = m1 := by
      rw [h1_comm, RingHom.comp_assoc, p1F1, RingHom.comp_id]
    rw [hc1]
    exact Proj.SpecMap_awayMap_awayι p1P (p1X 1) Nat.zero_lt_one (p1X 0) (mul_comm _ _)
  exact hL.trans hR.symm
lemma p1s : SmoothOfRelativeDimension 1 p1T := by
  have hfA : SmoothOfRelativeDimension 1
      (Spec.map (ofHom (algebraMap ℂ (Polynomial ℂ)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    refine RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso) _ ?_
    change RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ (Polynomial ℂ))
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    let G1 : Algebra.Generators ℂ (MvPolynomial (Fin 1) ℂ) (Fin 1) :=
      { val := MvPolynomial.X
        σ' := id
        aeval_val_σ' := fun p => by simp }
    let P1 : Algebra.SubmersivePresentation ℂ (MvPolynomial (Fin 1) ℂ) (Fin 1) Empty :=
      { toGenerators := G1
        relation := Empty.elim
        span_range_relation_eq_ker := by
          rw [Set.range_eq_empty, Ideal.span_empty]
          symm; refine (RingHom.injective_iff_ker_eq_bot _).mp (fun a b h => ?_)
          have hae : aeval (R := ℂ) (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) ℂ) =
              AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => aeX _ i
          exact (congrArg (· a) hae).symm.trans (h.trans (congrArg (· b) hae))
        map := Empty.elim
        map_inj := fun x => Empty.elim x
        jacobian_isUnit := by
          have hj : ∀ Q : Algebra.PreSubmersivePresentation ℂ (MvPolynomial (Fin 1) ℂ) (Fin 1)
              Empty,
              IsUnit Q.jacobian := fun Q => by
            rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
              map_one]
            exact isUnit_one
          exact hj _ }
    have _ : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (MvPolynomial (Fin 1) ℂ) :=
      P1.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
  let cov : Scheme.OpenCover.{0} P1S :=
    { I₀ := Fin 2
      X := fun _ => Spec (.of (Polynomial ℂ))
      f := p1C
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y => ?_, inferInstance⟩
        rcases p1C7 y with h0 | h1
        · rw [← p1C1 0] at h0; obtain ⟨q, hq⟩ := h0; exact ⟨0, q, hq⟩
        · rw [← p1C1 1] at h1; obtain ⟨q, hq⟩ := h1; exact ⟨1, q, hq⟩ }
  exact (HasRingHomProperty.iff_of_source_openCover (P := @SmoothOfRelativeDimension.{0} 1) cov).mpr
    (fun j => (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension.{0} 1)).mp
      (by change SmoothOfRelativeDimension 1 (p1C j ≫ p1T)
          rw [p1C4]; exact hfA))
lemma p1i : IsIntegral P1S := by
  let gen : PrimeSpectrum (Polynomial ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen_dense : ∀ {W : Set (Spec (.of (Polynomial ℂ)))}, IsOpen W → W.Nonempty → gen ∈ W := by
    intro W hW ⟨r, hr⟩
    by_contra hng
    exact (((PrimeSpectrum.le_iff_specializes gen r).mp
      (bot_le : gen.asIdeal ≤ r.asIdeal)).mem_closed hW.isClosed_compl hng) hr
  have hgen1 : (p1C 0).base gen ∈ (p1C 1).opensRange := by
    rw [p1C1 1]
    have h10 : (1 : Fin 2) = 1 - 0 := rfl
    rw [h10]; exact (Set.ext_iff.mp (congrArg SetLike.coe (p1C6 0)) gen).mpr Polynomial.X_ne_zero
  obtain ⟨q1, hq1⟩ := hgen1
  have hq1_eq : q1 = gen := by
    apply PrimeSpectrum.ext; apply le_bot_iff.mp; intro f hf
    by_contra hf0
    have hne : ((basicOpen (f * Polynomial.X) : Set (PrimeSpectrum (Polynomial ℂ)))).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hb
      have hb' : basicOpen (f * Polynomial.X) = ⊥ := SetLike.coe_injective hb
      exact mul_ne_zero hf0 Polynomial.X_ne_zero
        ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp hb').eq_zero
    rcases hne with ⟨r, hr⟩
    have hr0 : (p1C 1).base r ∈ (p1C 0).opensRange := by
      rw [p1C1 0]
      have h01 : (0 : Fin 2) = 1 - 1 := rfl
      rw [h01]
      exact (Set.ext_iff.mp (congrArg SetLike.coe (p1C6 1)) r).mpr (fun h =>
          hr (r.asIdeal.mul_mem_left _ h))
    obtain ⟨r0, hr0⟩ := hr0
    have hU : IsOpen ((p1C 0).base ⁻¹'
        ((p1C 1).base '' (basicOpen f : Set (PrimeSpectrum (Polynomial ℂ))))) :=
      ((p1C 1).isOpenEmbedding.isOpenMap _ (basicOpen f).2).preimage
        (p1C 0).continuous
    have hrf : r ∈ (basicOpen f : Set (PrimeSpectrum (Polynomial ℂ))) :=
      fun h => hr (r.asIdeal.mul_mem_right _ h)
    have hgm := hgen_dense hU ⟨r0, r, hrf, hr0.symm⟩
    rcases hgm with ⟨r', hr', heq⟩
    have : r' = q1 := (p1C 1).isOpenEmbedding.injective (heq.trans hq1.symm)
    exact hr' (this ▸ hf)
  have _ : Nonempty P1S := ⟨(p1C 0).base gen⟩
  have hirr : IrreducibleSpace P1S :=
    { toNonempty := inferInstance
      isPreirreducible_univ := fun U V hU hV ⟨yU, _, hyU⟩ ⟨yV, _, hyV⟩ => by
        have hη : ∀ {W : Set P1S}, IsOpen W → ∀ y ∈ W, (p1C 0).base gen ∈ W := by
          intro W hW y hy
          rcases p1C7 y with h0 | h1
          · rw [← p1C1 0] at h0; rcases h0 with ⟨q, rfl⟩
            exact hgen_dense (hW.preimage (p1C 0).base.hom.continuous) ⟨q, hy⟩
          · rw [← p1C1 1] at h1; rcases h1 with ⟨q, rfl⟩
            have hm := hgen_dense (hW.preimage (p1C 1).base.hom.continuous) ⟨q, hy⟩
            rw [← hq1_eq] at hm; change (p1C 1).base q1 ∈ W at hm; rwa [hq1] at hm
        exact ⟨(p1C 0).base gen, Set.mem_univ _, hη hU yU hyU, hη hV yV hyV⟩ }
  have hred : IsReduced P1S := @isReduced_of_isReduced_stalk P1S (fun y => by
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (.of (Polynomial ℂ))), (p1C j).base q = y := by
      rcases p1C7 y with h0 | h1
      · rw [← p1C1 0] at h0; obtain ⟨q, hq⟩ := h0; exact ⟨0, q, hq⟩
      · rw [← p1C1 1] at h1; obtain ⟨q, hq⟩ := h1; exact ⟨1, q, hq⟩
    have _ : q.asIdeal.IsPrime := q.isPrime
    have _ : IsIso ((p1C j).stalkMap q) :=
      (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (p1C j))).2 q
    let _ : Algebra (Polynomial ℂ) ((TopCat.Presheaf.stalk (Spec.structureSheaf (Polynomial ℂ)).1)
        q) :=
      (StructureSheaf.toStalk (Polynomial ℂ) q).hom.toAlgebra
    have _ : IsLocalization.AtPrime ((TopCat.Presheaf.stalk (Spec.structureSheaf (Polynomial ℂ)).1)
        q)
        q.asIdeal := StructureSheaf.IsLocalization.to_stalk (Polynomial ℂ) q
    let e1 := (IsLocalization.algEquiv q.asIdeal.primeCompl
      ((TopCat.Presheaf.stalk (Spec.structureSheaf (Polynomial ℂ)).1) q)
      (AtPrime q.asIdeal)).toRingEquiv
    let e2 := (asIso ((p1C j).stalkMap q)).commRingCatIsoToRingEquiv
    have _ : IsDomain (P1S.presheaf.stalk ((p1C j).base q)) :=
      MulEquiv.isDomain (AtPrime q.asIdeal) (e2.trans e1).toMulEquiv
    infer_instance)
  exact (isIntegral_iff_irreducibleSpace_and_isReduced P1S).mpr ⟨hirr, hred⟩
lemma pcp (g : Polynomial ℂ) (hg0 : g.eval 0 ≠ 0) (n : ℕ) :
    IsCoprime (g ^ n) (Polynomial.X ^ n) := by
  have hcop1 : IsCoprime g Polynomial.X := by
    let c : ℂ := g.eval 0
    have hc : c ≠ 0 := hg0
    have hdvd : Polynomial.X ∣ g - Polynomial.C c := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_zero_eq_eval_zero, sub_self]
    obtain ⟨h, hh⟩ := hdvd
    refine ⟨Polynomial.C c⁻¹, -Polynomial.C c⁻¹ * h, ?_⟩
    have hg : g = Polynomial.C c + Polynomial.X * h := eq_add_of_sub_eq' hh
    rw [hg]
    calc Polynomial.C c⁻¹ * (Polynomial.C c + Polynomial.X * h) +
          -Polynomial.C c⁻¹ * h * Polynomial.X
        = Polynomial.C c⁻¹ * Polynomial.C c := by ring
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  exact hcop1.pow
lemma lbs (g : Polynomial ℂ) (hg0 : g.eval 0 ≠ 0)
    (p : Polynomial ℂ) (n : ℕ) :
    let Xg : Polynomial ℂ := Polynomial.X * g
    ∃ (a : Polynomial ℂ) (m : ℕ) (q : Polynomial ℂ),
      mk' (Away Xg) p (⟨Xg ^ n, n, rfl⟩ : powers Xg) =
      mk' (Away Xg) (a * Polynomial.X ^ m)
        (⟨Xg ^ m, m, rfl⟩ : powers Xg) +
      Polynomial.eval₂ ((algebraMap (Polynomial ℂ) (Away Xg)).comp Polynomial.C)
        (mk' (Away Xg) g (⟨Xg ^ 1, 1, rfl⟩ : powers Xg))
        q := by
  intro Xg
  have hcop : IsCoprime (g ^ n) (Polynomial.X ^ n) := pcp g hg0 n
  rcases hcop with ⟨u, v, huv⟩
  let f : Polynomial ℂ := p * u
  let f_hi : Polynomial ℂ := ∑ d ∈ Finset.range (f.natDegree + 1 - n),
    Polynomial.C (f.coeff (d + n)) * Polynomial.X ^ d
  let q : Polynomial ℂ := ∑ j ∈ Finset.range n,
    Polynomial.C (f.coeff (n - 1 - j)) * Polynomial.X ^ (j + 1)
  have hf_split : f = f_hi * Polynomial.X ^ n +
      ∑ k ∈ Finset.range n, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.finsetSum_coeff]
    have hterm : ∀ j, (Polynomial.C (f.coeff j) * Polynomial.X ^ j).coeff k =
        if k = j then f.coeff j else 0 := fun j => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkn : n ≤ k
    · rw [if_pos hkn, Polynomial.finsetSum_coeff,
        Finset.sum_eq_zero (fun j hj => (hterm j).trans (if_neg (by
          rw [Finset.mem_range] at hj; omega))), add_zero]
      by_cases hkd : k ≤ f.natDegree
      · have hmem : k - n ∈ Finset.range (f.natDegree + 1 - n) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (k - n)
          (fun d _ hd => by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hd), mul_zero])
          (fun h => absurd hmem h),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
          Nat.sub_add_cancel hkn]
      · rw [Finset.sum_eq_zero (fun d hd => by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (by simp only [Finset.mem_range] at hd; omega), mul_zero])]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [if_neg hkn, zero_add]
      have hmem : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k (fun j _ hj =>
          (hterm j).trans (if_neg (Ne.symm hj)))
        (fun h => absurd hmem h), hterm k, if_pos rfl]
  let tInvXg : Away Xg := mk' (Away Xg) g (⟨Xg ^ 1, 1, rfl⟩ : powers Xg)
  have ht_mul : algebraMap (Polynomial ℂ) (Away Xg) Polynomial.X * tInvXg = 1 := by
    dsimp only [tInvXg]
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul]
    exact (congrArg (algebraMap (Polynomial ℂ) (Away Xg)) (pow_one Xg).symm).trans
      (one_mul _).symm
  have ht_pow : ∀ r : ℕ, algebraMap (Polynomial ℂ) (Away Xg) Xg ^ n * tInvXg ^ r =
      if r ≤ n then algebraMap (Polynomial ℂ) (Away Xg)
        (g ^ n * Polynomial.X ^ (n - r))
      else algebraMap (Polynomial ℂ) (Away Xg) (g ^ n) * tInvXg ^ (r - n) := by
    intro r
    by_cases hrn : r ≤ n
    · rw [if_pos hrn]
      have hX : Xg ^ n = g ^ n * Polynomial.X ^ (n - r) * Polynomial.X ^ r := by
        dsimp only [Xg]; rw [mul_pow, mul_comm (Polynomial.X ^ n), mul_assoc, ← pow_add,
          Nat.sub_add_cancel hrn]
      rw [← map_pow, hX, map_mul (algebraMap _ _) _ (Polynomial.X ^ r), map_pow,
        mul_assoc, ← mul_pow, ht_mul, one_pow, mul_one]
    · simp only [if_neg hrn]
      have hX : Xg ^ n = g ^ n * Polynomial.X ^ n := by dsimp only [Xg]; rw [mul_pow, mul_comm]
      have hr : tInvXg ^ r = tInvXg ^ n * tInvXg ^ (r - n) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← map_pow, hX, map_mul, map_pow (algebraMap _ _) Polynomial.X n, hr, mul_assoc,
        ← mul_assoc _ (tInvXg ^ n), ← mul_pow, ht_mul, one_pow, one_mul]
  refine ⟨p * v + f_hi * g ^ n, n, q, ?_⟩
  have huXg : IsUnit (algebraMap (Polynomial ℂ) (Away Xg) Xg ^ n) :=
    IsUnit.pow n (IsLocalization.Away.algebraMap_isUnit Xg)
  apply huXg.mul_left_cancel
  have hmk_c : ∀ r : Polynomial ℂ, algebraMap (Polynomial ℂ) (Away Xg) Xg ^ n *
        mk' (Away Xg) r (⟨Xg ^ n, n, rfl⟩ : powers Xg) =
      algebraMap (Polynomial ℂ) (Away Xg) r := fun r => by
    rw [← map_pow]; exact IsLocalization.mk'_spec' _ r (⟨Xg ^ n, n, rfl⟩ : powers Xg)
  rw [mul_add, hmk_c, hmk_c]
  have hq_ev : algebraMap (Polynomial ℂ) (Away Xg) Xg ^ n *
      Polynomial.eval₂ ((algebraMap (Polynomial ℂ) (Away Xg)).comp Polynomial.C)
        tInvXg q =
      algebraMap (Polynomial ℂ) (Away Xg)
        (g ^ n * ∑ k ∈ Finset.range n, Polynomial.C (f.coeff k) * Polynomial.X ^ k) := by
    simp only [q, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, rAp, Finset.mul_sum]
    have h1 : ∀ j ∈ Finset.range n, algebraMap (Polynomial ℂ) (Away Xg) Xg ^ n *
          (algebraMap (Polynomial ℂ) (Away Xg)
            (Polynomial.C (f.coeff (n - 1 - j))) * tInvXg ^ (j + 1)) =
        algebraMap (Polynomial ℂ) (Away Xg)
          (g ^ n * (Polynomial.C (f.coeff (n - 1 - j)) * Polynomial.X ^ (n - 1 - j))) := by
      intro j hj
      have hjn : j + 1 ≤ n := by have := Finset.mem_range.mp hj; omega
      rw [← mul_assoc, mul_comm _ (algebraMap _ _ (Polynomial.C _)), mul_assoc,
        ht_pow (j + 1), if_pos hjn, show n - (j + 1) = n - 1 - j by omega, ← map_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl h1, ← map_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (fun s => algebraMap (Polynomial ℂ) (Away Xg) (g ^ n * s))
      (Finset.sum_range_reflect (fun k => Polynomial.C (f.coeff k) * Polynomial.X ^ k) n)
  rw [hq_ev, ← map_add]
  congr 1
  have hp1 : p = p * (u * g ^ n + v * Polynomial.X ^ n) := by rw [huv, mul_one]
  calc p = p * v * Polynomial.X ^ n + g ^ n * f := by
        change p = p * v * Polynomial.X ^ n + g ^ n * (p * u)
        linear_combination hp1
    _ = g ^ n * (f_hi * Polynomial.X ^ n +
          ∑ k ∈ Finset.range n, Polynomial.C (f.coeff k) * Polynomial.X ^ k) +
          p * v * Polynomial.X ^ n := by
      rw [← hf_split]; ring
    _ = (p * v + f_hi * g ^ n) * Polynomial.X ^ n +
        g ^ n * ∑ k ∈ Finset.range n, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by ring
lemma lgc (p q : Polynomial ℂ)
    (h : algebraMap (Polynomial ℂ) Laur p = lFC q) :
    p = Polynomial.C (p.coeff 0) ∧ q = Polynomial.C (p.coeff 0) := by
  let N : ℕ := q.natDegree
  have hmul : algebraMap (Polynomial ℂ) Laur (Polynomial.X ^ N * p) =
      algebraMap (Polynomial ℂ) Laur
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ (N - k)) := by
    have hq_sum : q = ∑ k ∈ Finset.range (N + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using q.as_sum_range_C_mul_X_pow
    rw [map_mul, h]; nth_rw 1 [hq_sum]
    simp only [map_sum, map_mul, map_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkn : k ≤ N := by simp only [Finset.mem_range] at hk; omega
    have hc : lFC (Polynomial.C (q.coeff k)) =
        algebraMap (Polynomial ℂ) Laur (Polynomial.C (q.coeff k)) := by
      simp [lFC]
    have hx : lFC Polynomial.X = lTI := by simp [lFC]
    have hX : (Polynomial.X : Polynomial ℂ) ^ N = Polynomial.X ^ (N - k) * Polynomial.X ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hc, hx, ← map_pow, hX, map_mul, map_pow, map_pow, ← mul_assoc,
      mul_right_comm _ (algebraMap _ _ Polynomial.X ^ k), mul_assoc, ← mul_pow,
      ltm, one_pow, mul_one, mul_comm]
  have hle : powers (Polynomial.X : Polynomial ℂ) ≤ nonZeroDivisors (Polynomial ℂ) :=
    fun _ ⟨k, hk⟩ => hk ▸ Submonoid.pow_mem _
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) k
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) Laur) :=
    IsLocalization.injective Laur hle
  have hpoly := hinj hmul
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext d
    rw [Polynomial.coeff_C]
    split_ifs with hd0
    · subst hd0; rfl
    · have h1 := congrArg (fun f : Polynomial ℂ => f.coeff (N + d)) hpoly
      rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos (Nat.le_add_right N d),
        Nat.add_sub_cancel_left, Polynomial.finsetSum_coeff] at h1
      rw [h1]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hq : q = Polynomial.C (p.coeff 0) := by
    ext k
    rw [Polynomial.coeff_C]
    by_cases hkN : k ≤ N
    · have h1 := congrArg (fun f : Polynomial ℂ => f.coeff (N - k)) hpoly
      rw [hp, mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff,
        Finset.sum_eq_single k
          (fun j hj hjk => by
            have hjN : j ≤ N := by simp only [Finset.mem_range] at hj; omega
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at h1
      split_ifs with hk0
      · subst hk0; simp at h1; exact h1.symm
      · rw [if_neg (by omega), mul_zero] at h1; exact h1.symm
    · rw [if_neg (by omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨hp, hq⟩
end PG
end
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace PC
open FD
lemma sectionwiseShortExact_pushforward {Y Z : Scheme.{0}} (h : Y ⟶ Z)
    {S : ShortComplex Y.Modules} (hS : SSE S) :
    SSE (S.map (Scheme.Modules.pushforward h)) :=
  fun V => hS (h ⁻¹ᵁ V)
def uPH1 {X Y : Scheme.{0}} (g : X ⟶ Y) :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf) :=
  (((Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf)).unitHomEquiv).symm
    { val := fun W => (1 : Γ(X, g ⁻¹ᵁ W.unop))
      property := fun i => map_one (X.presheaf.map (homOfLE (g.preimage_mono i.unop.le)).op).hom }
lemma uPH {X Y : Scheme.{0}} (g : X ⟶ Y) (W : Y.Opens) (s : Γ(Y, W)) :
    ((uPH1 g).val.app (op W)) s = g.app W s := by
  exact mul_one (g.app W s)
def pRH2 {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y) :
    (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward (h ≫ g)).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  (Scheme.Modules.pushforward g).map (uPH1 h) ≫
    (Scheme.Modules.pushforwardComp h g).hom.app (SheafOfModules.unit Z.ringCatSheaf)
lemma pRH {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y)
    (W : Y.Opens) (u : Γ(X, g ⁻¹ᵁ W)) :
    ((pRH2 h g).val.app (op W)) u = h.app (g ⁻¹ᵁ W) u :=
  uPH h (g ⁻¹ᵁ W) u
lemma uPH3 {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y) :
    uPH1 g ≫ pRH2 h g = uPH1 (h ≫ g) := by
  apply (((Scheme.Modules.pushforward (h ≫ g)).obj
    (SheafOfModules.unit Z.ringCatSheaf)).unitHomEquiv).injective
  ext W
  change ((pRH2 h g).val.app W) (((uPH1 g).val.app W) (1 : Γ(Y, W.unop))) =
    ((uPH1 (h ≫ g)).val.app W) (1 : Γ(Y, W.unop))
  rw [uPH, pRH, uPH, map_one, map_one, map_one]; rfl
def pRH1 {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y) (k : Z ⟶ Y) (hk : k = h ≫ g) :
    (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward k).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  pRH2 h g ≫
    (Scheme.Modules.pushforwardCongr hk.symm).hom.app (SheafOfModules.unit Z.ringCatSheaf)
lemma pRH3 {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y)
    (k : Z ⟶ Y) (hk : k = h ≫ g) (W : Y.Opens) (u : Γ(X, g ⁻¹ᵁ W)) :
    ((pRH1 h g k hk).val.app (op W)) u =
      Z.presheaf.map (eqToHom (show k ⁻¹ᵁ W = (h ≫ g) ⁻¹ᵁ W by rw [hk])).op
        (h.app (g ⁻¹ᵁ W) u) := by
  subst hk
  have h1 : ((pRH1 h g (h ≫ g) rfl).val.app (op W)) u =
      ((pRH2 h g).val.app (op W)) u := by
    change (Z.presheaf.map (eqToHom rfl).op) (((pRH2 h g).val.app (op W)) u) = _
    rw [eqToHom_refl, op_id, Z.presheaf.map_id]; rfl
  have h2 : Z.presheaf.map (eqToHom (rfl : (h ≫ g) ⁻¹ᵁ W = (h ≫ g) ⁻¹ᵁ W)).op
      (h.app (g ⁻¹ᵁ W) u) = h.app (g ⁻¹ᵁ W) u := by
    rw [eqToHom_refl, op_id, Z.presheaf.map_id]; rfl
  exact h1.trans ((pRH h g W u).trans h2.symm)
lemma uPH2 {Z X Y : Scheme.{0}} (h : Z ⟶ X) (g : X ⟶ Y)
    (k : Z ⟶ Y) (hk : k = h ≫ g) :
    uPH1 g ≫ pRH1 h g k hk = uPH1 k := by
  apply (((Scheme.Modules.pushforward k).obj
    (SheafOfModules.unit Z.ringCatSheaf)).unitHomEquiv).injective
  ext W
  change ((pRH1 h g k hk).val.app (op W.unop))
      (((uPH1 g).val.app (op W.unop)) (1 : Γ(Y, W.unop))) =
    ((uPH1 k).val.app (op W.unop)) (1 : Γ(Y, W.unop))
  rw [uPH, pRH3, uPH, map_one, map_one, map_one]
  exact map_one (Z.presheaf.map _).hom
lemma toi {Y Z₀ Z₁ Z₀₁ : Scheme.{0}}
    (j₀ : Z₀ ⟶ Y) (j₁ : Z₁ ⟶ Y) [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (t₀ : Z₀₁ ⟶ Z₀) (t₁ : Z₀₁ ⟶ Z₁) [IsOpenImmersion t₀]
    (hcomm : t₀ ≫ j₀ = t₁ ≫ j₁)
    (hcov : j₀.opensRange ⊔ j₁.opensRange = ⊤)
    (hinter : (t₀ ≫ j₀).opensRange = j₀.opensRange ⊓ j₁.opensRange)
    (W : Y.Opens) :
    (∀ s₁ s₂ : Γ(Y, W), j₀.app W s₁ = j₀.app W s₂ → j₁.app W s₁ = j₁.app W s₂ → s₁ = s₂) ∧
    (∀ (u₀ : Γ(Z₀, j₀ ⁻¹ᵁ W)) (u₁ : Γ(Z₁, j₁ ⁻¹ᵁ W)), t₀.app (j₀ ⁻¹ᵁ W) u₀ =
        Z₀₁.presheaf.map (eqToHom (show (t₀ ≫ j₀) ⁻¹ᵁ W = (t₁ ≫
            j₁) ⁻¹ᵁ W by rw [hcomm])).op (t₁.app (j₁ ⁻¹ᵁ W) u₁) →
      ∃ s : Γ(Y, W), j₀.app W s = u₀ ∧ j₁.app W s = u₁) := by
  let j₀₁ := t₀ ≫ j₀
  have _ : IsOpenImmersion j₀₁ := MorphismProperty.comp_mem _ t₀ j₀ inferInstance inferInstance
  let V : Bool → Y.Opens := fun b => cond b (j₁ ''ᵁ (j₁ ⁻¹ᵁ W)) (j₀ ''ᵁ (j₀ ⁻¹ᵁ W))
  have hV0 : V false = j₀.opensRange ⊓ W := j₀.image_preimage_eq_opensRange_inf W
  have hV1 : V true = j₁.opensRange ⊓ W := j₁.image_preimage_eq_opensRange_inf W
  have hsup : iSup V = W := by
    ext y
    change y ∈ iSup V ↔ y ∈ W
    rw [Opens.mem_iSup]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun hy => ?_⟩
    · cases a
      · rw [hV0] at ha; exact ha.2
      · rw [hV1] at ha; exact ha.2
    · have htop : y ∈ (j₀.opensRange ⊔ j₁.opensRange : Y.Opens) := by rw [hcov]; trivial
      rcases htop with h0 | h1
      · exact ⟨false, by rw [hV0]; exact ⟨h0, hy⟩⟩
      · exact ⟨true, by rw [hV1]; exact ⟨h1, hy⟩⟩
  have hVle : ∀ a : Bool, V a ≤ W := by
    intro a; cases a
    · rw [hV0]; exact inf_le_right
    · rw [hV1]; exact inf_le_right
  have hinv_app : ∀ {Z : Scheme.{0}} (j : Z ⟶ Y) [IsOpenImmersion j] (s : Γ(Y, W)),
      (j.appIso (j ⁻¹ᵁ W)).inv (j.app W s) =
        Y.presheaf.map (homOfLE ((j.image_preimage_eq_opensRange_inf W).trans_le inf_le_right)).op s
            :=
    fun j _ s => cgH (j.app_appIso_inv W) s
  refine ⟨fun s₁ s₂ h0 h1 => ?_, fun u₀ u₁ h01 => ?_⟩
  · refine TopCat.Presheaf.IsSheaf.section_ext Y.sheaf.2 fun y hy => ?_
    have hy' : y ∈ iSup V := by rwa [hsup]
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hy'
    cases a
    · refine ⟨V false, hVle false, ha, ?_⟩
      exact (hinv_app j₀ s₁).symm.trans ((congrArg _ h0).trans (hinv_app j₀ s₂))
    · refine ⟨V true, hVle true, ha, ?_⟩
      exact (hinv_app j₁ s₁).symm.trans ((congrArg _ h1).trans (hinv_app j₁ s₂))
  · let sf : ∀ a : Bool, Γ(Y, V a) := fun a => match a with
      | false => (j₀.appIso (j₀ ⁻¹ᵁ W)).inv u₀
      | true => (j₁.appIso (j₁ ⁻¹ᵁ W)).inv u₁
    have hV01 : V false ⊓ V true ≤ j₀₁ ''ᵁ (j₀₁ ⁻¹ᵁ W) := by
      rw [hV0, hV1, j₀₁.image_preimage_eq_opensRange_inf, hinter]
      intro y ⟨⟨hy0, hyW⟩, ⟨hy1, _⟩⟩; exact ⟨⟨hy0, hy1⟩, hyW⟩
    have hres_j : ∀ {k : Z₀₁ ⟶ Y} {Z : Scheme.{0}} (j : Z ⟶ Y) [IsOpenImmersion j]
        (t : Z₀₁ ⟶ Z) (ht : k = t ≫ j) (u : Γ(Z, j ⁻¹ᵁ W)),
        k.app (j ''ᵁ (j ⁻¹ᵁ W)) ((j.appIso (j ⁻¹ᵁ W)).inv u) = Z₀₁.presheaf.map
            (homOfLE (fun z hz => by
              have hz' : k.base z ∈ j.opensRange ⊓ W := by
                rwa [← j.image_preimage_eq_opensRange_inf W]
              exact hz'.2)).op
            (Z₀₁.presheaf.map (eqToHom (show k ⁻¹ᵁ W = (t ≫ j) ⁻¹ᵁ W by rw [ht])).op
              (t.app (j ⁻¹ᵁ W) u)) := by
      intro k Z j _ t ht u
      subst ht
      have h1 : (t ≫ j).app (j ''ᵁ (j ⁻¹ᵁ W)) ((j.appIso (j ⁻¹ᵁ W)).inv u) =
          t.app (j ⁻¹ᵁ (j ''ᵁ (j ⁻¹ᵁ W))) (j.app (j ''ᵁ (j ⁻¹ᵁ W)) ((j.appIso (j ⁻¹ᵁ W)).inv u)) :=
              rfl
      rw [h1]
      have h2 : j.app (j ''ᵁ (j ⁻¹ᵁ W)) ((j.appIso (j ⁻¹ᵁ W)).inv u) =
          Z.presheaf.map (homOfLE (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)))).op u := by
        have ha : j.appLE (j ''ᵁ (j ⁻¹ᵁ W)) (j ⁻¹ᵁ W) (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ
            W)).symm)
            ((j.appIso (j ⁻¹ᵁ W)).inv u) = u := by
          rw [← Scheme.Hom.appIso_hom']; exact cgH (j.appIso _).inv_hom_id u
        have hb :=
            congrArg (Z.presheaf.map (homOfLE (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)))).op) ha
        rw [Scheme.Hom.appLE, CommRingCat.comp_apply, ← Functor.map_comp_apply, ← op_comp,
          show homOfLE _ ≫ homOfLE _ = 𝟙 _ from Subsingleton.elim _ _, op_id,
              Z.presheaf.map_id] at hb
        exact hb
      rw [h2]
      have hnat := cgH
        (t.naturality (homOfLE (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)))).op) u
      change t.app (j ⁻¹ᵁ (j ''ᵁ (j ⁻¹ᵁ W))) (Z.presheaf.map _ u) =
        Z₀₁.presheaf.map _ (t.app (j ⁻¹ᵁ W) u) at hnat
      have hrhs : Z₀₁.presheaf.map
          (homOfLE (fun z hz => by
            have hz' : (t ≫ j).base z ∈ j.opensRange ⊓ W := by
              rwa [← j.image_preimage_eq_opensRange_inf W]
            exact hz'.2)).op
          (Z₀₁.presheaf.map (eqToHom rfl).op (t.app (j ⁻¹ᵁ W) u)) =
          Z₀₁.presheaf.map (homOfLE (t.preimage_mono
            (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W))))).op (t.app (j ⁻¹ᵁ W) u) := by
        rw [eqToHom_refl, op_id, Z₀₁.presheaf.map_id]; rfl
      exact hnat.trans hrhs.symm
    have h01_eq : Y.presheaf.map (homOfLE (inf_le_left : V false ⊓ V true ≤
        V false)).op (sf false) =
        Y.presheaf.map (homOfLE (inf_le_right : V false ⊓ V true ≤ V true)).op (sf true) := by
      have hinj : Function.Injective (j₀₁.app (V false ⊓ V true)).hom := by
        intro a b hab
        have hle : V false ⊓ V true ≤ j₀₁.opensRange :=
          hV01.trans ((j₀₁.image_preimage_eq_opensRange_inf W).trans_le inf_le_left)
        have hU : j₀₁ ''ᵁ (j₀₁ ⁻¹ᵁ (V false ⊓ V true)) = V false ⊓ V true := by
          rw [j₀₁.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]
        have hret : ∀ x : Γ(Y, V false ⊓ V true), Y.presheaf.map (eqToHom hU.symm).op
              ((j₀₁.appIso (j₀₁ ⁻¹ᵁ (V false ⊓ V true))).inv (j₀₁.app (V false ⊓ V true) x)) = x :=
                  fun x => by
          have hx := cgH (j₀₁.app_appIso_inv (V false ⊓ V true)) x
          change (j₀₁.appIso _).inv (j₀₁.app _ x) = Y.presheaf.map (homOfLE _).op x at hx
          have hle0 : j₀₁ ''ᵁ (j₀₁ ⁻¹ᵁ (V false ⊓ V true)) ≤ V false ⊓ V true :=
            (j₀₁.image_preimage_eq_opensRange_inf _).trans_le inf_le_right
          have hx' : (j₀₁.appIso _).inv (j₀₁.app _ x) = Y.presheaf.map (homOfLE hle0).op x := hx
          rw [hx', ← Functor.map_comp_apply, ← op_comp,
            show eqToHom hU.symm ≫ homOfLE hle0 = 𝟙 (V false ⊓ V true) from Subsingleton.elim _ _,
            op_id, Y.presheaf.map_id]; rfl
        exact (hret a).symm.trans ((congrArg _ (congrArg _ hab)).trans (hret b))
      apply hinj
      have hL1 : j₀₁.app (V false ⊓ V true)
          (Y.presheaf.map (homOfLE (inf_le_left : V false ⊓ V true ≤ V false)).op (sf false)) =
          Z₀₁.presheaf.map (homOfLE (j₀₁.preimage_mono inf_le_left)).op (j₀₁.app (V false) (sf
              false)) :=
        cgH
          (j₀₁.naturality (homOfLE (inf_le_left : V false ⊓ V true ≤ V false)).op) (sf false)
      have hL := hL1.trans (congrArg (Z₀₁.presheaf.map (homOfLE (j₀₁.preimage_mono inf_le_left)).op)
        (hres_j j₀ t₀ rfl u₀))
      have hR1 : j₀₁.app (V false ⊓ V true)
          (Y.presheaf.map (homOfLE (inf_le_right : V false ⊓ V true ≤ V true)).op (sf true)) =
          Z₀₁.presheaf.map (homOfLE (j₀₁.preimage_mono inf_le_right)).op (j₀₁.app (V true) (sf
              true)) :=
        cgH
          (j₀₁.naturality (homOfLE (inf_le_right : V false ⊓ V true ≤ V true)).op) (sf true)
      have hR :=
          hR1.trans (congrArg (Z₀₁.presheaf.map (homOfLE (j₀₁.preimage_mono inf_le_right)).op)
        (hres_j j₁ t₁ hcomm u₁))
      have hmc : ∀ {A B C : Z₀₁.Opens} (α : A ⟶ B) (β : B ⟶ C) (z : Γ(Z₀₁, C)),
          Z₀₁.presheaf.map α.op (Z₀₁.presheaf.map β.op z) = Z₀₁.presheaf.map (α ≫ β).op z :=
        fun α β z => (cgH (Z₀₁.presheaf.map_comp β.op α.op) z).symm
      rw [hL, hR, h01]; repeat rw [hmc]
      refine (hmc _ _ _).trans ((congrArg
        (fun α : j₀₁ ⁻¹ᵁ (V false ⊓ V true) ⟶ t₁ ⁻¹ᵁ (j₁ ⁻¹ᵁ W) =>
          Z₀₁.presheaf.map α.op (t₁.app (j₁ ⁻¹ᵁ W) u₁))
        (Subsingleton.elim _ _)).trans (hmc _ _ _).symm)
    have hcompat : ∀ a b : Bool,
        Y.presheaf.map (homOfLE (inf_le_left : V a ⊓ V b ≤ V a)).op (sf a) =
        Y.presheaf.map (homOfLE (inf_le_right : V a ⊓ V b ≤ V b)).op (sf b) := by
      intro a b; cases a <;> cases b
      · rfl
      · exact h01_eq
      · have h :=
          congrArg (Y.presheaf.map (homOfLE (le_of_eq (inf_comm (V true) (V false)))).op)
              h01_eq.symm
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h
        exact (congrArg (fun α : V true ⊓ V false ⟶ V true => Y.presheaf.map α.op (sf true))
            (Subsingleton.elim _ _)).trans
          (h.trans (congrArg (fun α : V true ⊓ V false ⟶ V false => Y.presheaf.map α.op (sf false))
            (Subsingleton.elim _ _)))
      · rfl
    obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing Y.sheaf V sf hcompat
    let sW : Γ(Y, W) := Y.presheaf.map (eqToHom hsup.symm).op s
    have hsW : ∀ a : Bool, Y.presheaf.map (homOfLE (hVle a)).op sW = sf a := fun a => by
      have hc := cgH
        (Y.presheaf.map_comp (eqToHom hsup.symm).op (homOfLE (hVle a)).op).symm s
      refine hc.trans ?_
      rw [← op_comp]
      exact (congrArg (fun α : V a ⟶ iSup V => Y.presheaf.map α.op s)
        (Subsingleton.elim _ (Opens.leSupr V a))).trans (hs a)
    have happ_eq : ∀ {Z : Scheme.{0}} (j : Z ⟶ Y) [IsOpenImmersion j] (u : Γ(Z, j ⁻¹ᵁ W)),
        Y.presheaf.map (homOfLE ((j.image_preimage_eq_opensRange_inf W).trans_le inf_le_right)).op
            sW =
          (j.appIso (j ⁻¹ᵁ W)).inv u → j.app W sW = u := by
      intro Z j _ u hsu
      have h1 : j.app (j ''ᵁ (j ⁻¹ᵁ W))
          (Y.presheaf.map (homOfLE ((j.image_preimage_eq_opensRange_inf W).trans_le
              inf_le_right)).op sW) =
          Z.presheaf.map (homOfLE (j.preimage_mono
            ((j.image_preimage_eq_opensRange_inf W).trans_le inf_le_right))).op (j.app W sW) :=
        cgH
          (j.naturality (homOfLE ((j.image_preimage_eq_opensRange_inf W).trans_le inf_le_right)).op)
              sW
      rw [hsu] at h1
      have h4 :=
          congrArg (Z.presheaf.map (homOfLE (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)).symm)).op)
              h1.symm
      have h5 : j.appLE (j ''ᵁ (j ⁻¹ᵁ W)) (j ⁻¹ᵁ W) (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)).symm)
          ((j.appIso (j ⁻¹ᵁ W)).inv u) = u := by
        rw [← Scheme.Hom.appIso_hom']; exact cgH (j.appIso _).inv_hom_id u
      have h6 : Z.presheaf.map (homOfLE (le_of_eq (j.preimage_image_eq (j ⁻¹ᵁ W)).symm)).op
          (Z.presheaf.map (homOfLE (j.preimage_mono
            ((j.image_preimage_eq_opensRange_inf W).trans_le inf_le_right))).op (j.app W sW)) = u :=
        h4.trans h5
      have h7 : Z.presheaf.map (𝟙 (j ⁻¹ᵁ W)).op (j.app W sW) = u := by
        rw [← Functor.map_comp_apply, ← op_comp] at h6
        exact (congrArg (fun α : j ⁻¹ᵁ W ⟶ j ⁻¹ᵁ W => Z.presheaf.map α.op (j.app W sW))
          (Subsingleton.elim _ _)).trans h6
      rwa [op_id, Z.presheaf.map_id] at h7
    exact ⟨sW, happ_eq j₀ u₀ (hsW false), happ_eq j₁ u₁ (hsW true)⟩
lemma als
    (Laur : Type) [CommRing Laur] [Algebra (Polynomial ℂ) Laur]
    [IsLocalization.Away (Polynomial.X : Polynomial ℂ) Laur]
    (laurFrom1 : Polynomial ℂ →+* Laur)
    (hlaur1_C : ∀ c : ℂ, laurFrom1 (Polynomial.C c) =
      algebraMap (Polynomial ℂ) Laur (Polynomial.C c))
    (hlaur1_X : algebraMap (Polynomial ℂ) Laur Polynomial.X * laurFrom1 Polynomial.X = 1)
    (hbez : ∀ (g : Polynomial ℂ), g.eval 0 ≠ 0 → ∀ (p : Polynomial ℂ) (n : ℕ),
      let Xg : Polynomial ℂ := Polynomial.X * g
      ∃ (a : Polynomial ℂ) (m : ℕ) (q : Polynomial ℂ),
        mk' (Away Xg) p (⟨Xg ^ n, n, rfl⟩ : powers Xg) =
        mk' (Away Xg) (a * Polynomial.X ^ m)
          (⟨Xg ^ m, m, rfl⟩ : powers Xg) +
        Polynomial.eval₂ ((algebraMap (Polynomial ℂ) (Away Xg)).comp Polynomial.C)
          (mk' (Away Xg) g (⟨Xg ^ 1, 1, rfl⟩ : powers Xg))
          q)
    (g : Polynomial ℂ)
    (T₀ T₀₁ : Type) [CommRing T₀] [CommRing T₀₁]
    [Algebra (Polynomial ℂ) T₀] [IsLocalization.Away g T₀]
    [Algebra Laur T₀₁] [IsLocalization.Away (algebraMap (Polynomial ℂ) Laur g) T₀₁]
    (ρ₀ : T₀ →+* T₀₁)
    (hρ₀ : ∀ p : Polynomial ℂ, ρ₀ (algebraMap (Polynomial ℂ) T₀ p) =
      algebraMap Laur T₀₁ (algebraMap (Polynomial ℂ) Laur p))
    (z : T₀₁) :
    ∃ (u : T₀) (q : Polynomial ℂ),
      ρ₀ u + algebraMap Laur T₀₁ (laurFrom1 q) = z := by
  let aPL : Polynomial ℂ →+* Laur := algebraMap (Polynomial ℂ) Laur
  let aLT : Laur →+* T₀₁ := algebraMap Laur T₀₁
  let aPT : Polynomial ℂ →+* T₀₁ := aLT.comp aPL
  obtain ⟨⟨l, _, b, rfl⟩, hzb⟩ :=
    IsLocalization.mk'_surjective (powers (aPL g)) (S := T₀₁) z
  obtain ⟨⟨p, _, a, rfl⟩, hla⟩ :=
    IsLocalization.mk'_surjective (powers (Polynomial.X : Polynomial ℂ)) (S := Laur) l
  by_cases hg0 : g.eval 0 = 0
  ·
    obtain ⟨h, hh⟩ : Polynomial.X ∣ g := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hg0
    let invX₀ : T₀ := mk' T₀ h (⟨g ^ 1, 1, rfl⟩ : powers g)
    have hX₀ : algebraMap (Polynomial ℂ) T₀ Polynomial.X * invX₀ = 1 := by
      dsimp only [invX₀]
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul]
      exact (congrArg (algebraMap (Polynomial ℂ) T₀) (hh.symm.trans (pow_one g).symm)).trans
        (one_mul _).symm
    let invG₀ : T₀ := mk' T₀ 1 (⟨g ^ 1, 1, rfl⟩ : powers g)
    have hG₀ : algebraMap (Polynomial ℂ) T₀ g * invG₀ = 1 := by
      dsimp only [invG₀]
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_eq_iff_eq_mul]
      exact (congrArg (algebraMap (Polynomial ℂ) T₀) (pow_one g).symm).trans (one_mul _).symm
    refine ⟨algebraMap (Polynomial ℂ) T₀ p * invX₀ ^ a * invG₀ ^ b, 0, ?_⟩
    rw [map_zero, map_zero, add_zero, map_mul, map_mul, map_pow, map_pow, hρ₀]
    have hX_u : IsUnit (aPT Polynomial.X) :=
      ((IsLocalization.Away.algebraMap_isUnit Polynomial.X (S := Laur)).map aLT)
    have hG_u : IsUnit (aPT g) :=
      IsLocalization.Away.algebraMap_isUnit (aPL g) (S := T₀₁)
    apply (hG_u.pow b).mul_right_injective
    apply (hX_u.pow a).mul_right_injective
    have hrX : aPT Polynomial.X * ρ₀ invX₀ = 1 := by
      change aLT (aPL Polynomial.X) * ρ₀ invX₀ = 1
      rw [← hρ₀, ← map_mul, hX₀, map_one]
    have hrG : aPT g * ρ₀ invG₀ = 1 := by
      change aLT (aPL g) * ρ₀ invG₀ = 1
      rw [← hρ₀, ← map_mul, hG₀, map_one]
    have hL : aPT Polynomial.X ^ a *
        (aPT g ^ b * (aLT (aPL p) * ρ₀ invX₀ ^ a * ρ₀ invG₀ ^ b)) = aLT (aPL p) := by
      calc aPT Polynomial.X ^ a * (aPT g ^ b * (aPT p * ρ₀ invX₀ ^ a * ρ₀ invG₀ ^ b))
          = aPT p * (aPT Polynomial.X * ρ₀ invX₀) ^ a * (aPT g * ρ₀ invG₀) ^ b := by
              rw [mul_pow, mul_pow]; ring
        _ = aPT p := by rw [hrX, hrG, one_pow, one_pow, mul_one, mul_one]
    have hR : aPT Polynomial.X ^ a * (aPT g ^ b * z) = aLT (aPL p) := by
      have h1 : aPT g ^ b * z = aLT l := by
        rw [← hzb]; change aLT (aPL g) ^ b * mk' T₀₁ l _ = aLT l
        rw [← map_pow]
        exact IsLocalization.mk'_spec' T₀₁ l (⟨aPL g ^ b, b, rfl⟩ : powers (aPL g))
      rw [h1]; change aLT (aPL Polynomial.X) ^ a * aLT l = aLT (aPL p)
      rw [← map_pow, ← map_mul, ← hla]
      exact congrArg aLT (by
        rw [← map_pow]
        exact IsLocalization.mk'_spec' Laur p (⟨Polynomial.X ^ a, a, rfl⟩ : powers Polynomial.X))
    exact hL.trans hR.symm
  ·
    let Xg : Polynomial ℂ := Polynomial.X * g
    have hX_u : IsUnit (aPT Polynomial.X) :=
      (IsLocalization.Away.algebraMap_isUnit Polynomial.X (S := Laur)).map aLT
    have hG_u : IsUnit (aPT g) :=
      IsLocalization.Away.algebraMap_isUnit (aPL g) (S := T₀₁)
    have hXg_u : ∀ y : powers Xg, IsUnit (aPT y) := by
      rintro ⟨_, k, rfl⟩; dsimp only [Xg]; rw [map_pow, map_mul]; exact (hX_u.mul hG_u).pow k
    let φ : Away Xg →+* T₀₁ := IsLocalization.lift (M := .powers Xg) hXg_u
    have hφ : ∀ f : Polynomial ℂ, φ (algebraMap _ (Away Xg) f) = aPT f :=
      IsLocalization.lift_eq (M := .powers Xg) hXg_u
    obtain ⟨a₀, m, q, hbeq⟩ := hbez g hg0 (p * g ^ a * Polynomial.X ^ b) (a + b)
    refine ⟨mk' T₀ a₀ (⟨g ^ m, m, rfl⟩ : powers g), q, ?_⟩
    have hz_eq : φ (mk' (Away Xg)
        (p * g ^ a * Polynomial.X ^ b) (⟨Xg ^ (a + b), a + b, rfl⟩ : powers Xg)) = z := by
      apply (hXg_u ⟨Xg ^ (a + b), a + b, rfl⟩).mul_right_injective
      dsimp only
      have hsp := IsLocalization.mk'_spec' (Away Xg)
        (p * g ^ a * Polynomial.X ^ b) (⟨Xg ^ (a + b), a + b, rfl⟩ : powers Xg)
      rw [← hφ, ← map_mul, hsp, hφ, hφ]
      have h1 : aPT g ^ b * z = aLT l := by
        rw [← hzb]; change aLT (aPL g) ^ b * mk' T₀₁ l _ = aLT l
        rw [← map_pow]
        exact IsLocalization.mk'_spec' T₀₁ l (⟨aPL g ^ b, b, rfl⟩ : powers (aPL g))
      have h2 : aPT Polynomial.X ^ a * aLT l = aPT p := by
        change aLT (aPL Polynomial.X) ^ a * aLT l = aLT (aPL p)
        rw [← map_pow, ← map_mul, ← hla]
        exact congrArg aLT (by
          rw [← map_pow]
          exact IsLocalization.mk'_spec' Laur p (⟨Polynomial.X ^ a, a, rfl⟩ : powers Polynomial.X))
      have h3 : aPT (Xg ^ (a + b)) * z =
          aPT g ^ a * aPT Polynomial.X ^ b * (aPT Polynomial.X ^ a * (aPT g ^ b * z)) := by
        dsimp only [Xg]; simp only [map_pow, map_mul, pow_add]; ring
      rw [h3, h1, h2]; simp only [map_mul, map_pow]; ring
    have hu_eq : φ (mk' (Away Xg)
        (a₀ * Polynomial.X ^ m) (⟨Xg ^ m, m, rfl⟩ : powers Xg)) =
        ρ₀ (mk' T₀ a₀ (⟨g ^ m, m, rfl⟩ : powers g)) := by
      apply (hXg_u ⟨Xg ^ m, m, rfl⟩).mul_right_injective
      dsimp only
      have hsp := IsLocalization.mk'_spec' (Away Xg)
        (a₀ * Polynomial.X ^ m) (⟨Xg ^ m, m, rfl⟩ : powers Xg)
      rw [← hφ, ← map_mul, hsp, hφ, hφ]
      have h1 : aPT (Xg ^ m) = aPT Polynomial.X ^ m * aPT g ^ m := by
        dsimp only [Xg]; rw [map_pow, map_mul, mul_pow]
      have h2 : aPT g ^ m * ρ₀ (mk' T₀ a₀ (⟨g ^ m, m, rfl⟩ : powers g)) = aPT a₀ := by
        have hsp0 := IsLocalization.mk'_spec' T₀ a₀ (⟨g ^ m, m, rfl⟩ : powers g)
        change aLT (aPL g) ^ m * _ = aLT (aPL a₀)
        rw [← map_pow, ← map_pow, ← hρ₀, ← map_mul, hsp0, hρ₀]
      rw [h1, mul_assoc, h2, map_mul, map_pow, mul_comm]
    have ht_eq : φ (mk' (Away Xg) g
        (⟨Xg ^ 1, 1, rfl⟩ : powers Xg)) = aLT (laurFrom1 Polynomial.X) := by
      apply (hXg_u ⟨Xg ^ 1, 1, rfl⟩).mul_right_injective
      dsimp only
      have hsp := IsLocalization.mk'_spec' (Away Xg) g
        (⟨Xg ^ 1, 1, rfl⟩ : powers Xg)
      rw [← hφ, ← map_mul, hsp, hφ, hφ]; symm
      change aLT (aPL ((Polynomial.X * g) ^ 1)) * aLT (laurFrom1 Polynomial.X) = aLT (aPL g)
      rw [pow_one, map_mul, map_mul, mul_right_comm, ← map_mul aLT (aPL Polynomial.X),
        hlaur1_X, map_one, one_mul]
    have hq_eq : φ (Polynomial.eval₂
        ((algebraMap (Polynomial ℂ) (Away Xg)).comp Polynomial.C)
        (mk' (Away Xg) g (⟨Xg ^ 1, 1, rfl⟩ : powers Xg)) q) =
        aLT (laurFrom1 q) := by
      have hhom : φ.comp (Polynomial.eval₂RingHom
          ((algebraMap (Polynomial ℂ) (Away Xg)).comp Polynomial.C)
          (mk' (Away Xg) g (⟨Xg ^ 1, 1, rfl⟩ : powers Xg))) =
          aLT.comp laurFrom1 := by
        apply Polynomial.ringHom_ext'
        · ext c; simp only [rAp, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C, hφ, hlaur1_C]; rfl
        · simp only [rAp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, ht_eq]
      exact RingHom.congr_fun hhom q
    rw [← hz_eq, hbeq, map_add, hu_eq, hq_eq]
lemma siI {R : Type} [CommRing R]
    {F G : TopCat.Sheaf (ModuleCat.{0} R) (Spec (.of R))}
    (ψ : F ⟶ G)
    (h : ∀ f : R, Function.Bijective (ψ.1.app (op (basicOpen f))).hom) :
    IsIso ψ := by
  have hI : ∀ f : R, IsIso (ψ.1.app (op (basicOpen f))) :=
    fun f => (ConcreteCategory.isIso_iff_bijective _).mpr (h f)
  let hB := PrimeSpectrum.isBasis_basic_opens (R := R)
  let rGF := TopCat.Sheaf.restrictHomEquivHom G.1 F hB
  let rFF := TopCat.Sheaf.restrictHomEquivHom F.1 F hB
  let rGG := TopCat.Sheaf.restrictHomEquivHom G.1 G hB
  let invB : (inducedFunctor (basicOpen (R := R))).op ⋙ G.1 ⟶
      (inducedFunctor (basicOpen (R := R))).op ⋙ F.1 :=
    { app := fun f => @CategoryTheory.inv _ _ _ _ (ψ.1.app (op (basicOpen f.unop))) (hI f.unop)
      naturality := fun {f₁ f₂} i => by
        apply (cancel_mono (ψ.1.app (op (basicOpen f₂.unop)))).mp
        let p₁ := ψ.1.app (op (basicOpen f₁.unop))
        let p₂ := ψ.1.app (op (basicOpen f₂.unop))
        let i₁ := @CategoryTheory.inv _ _ _ _ p₁ (hI f₁.unop)
        let i₂ := @CategoryTheory.inv _ _ _ _ p₂ (hI f₂.unop)
        have h2 : i₂ ≫ p₂ = 𝟙 _ := @IsIso.inv_hom_id _ _ _ _ p₂ (hI f₂.unop)
        have h1 : i₁ ≫ p₁ = 𝟙 _ := @IsIso.inv_hom_id _ _ _ _ p₁ (hI f₁.unop)
        have hn : F.1.map (op i.unop.1) ≫ p₂ = p₁ ≫ G.1.map (op i.unop.1) :=
          ψ.1.naturality (op i.unop.1)
        exact ((cAs _ i₂ p₂).trans ((congrArg _ h2).trans (Category.comp_id _))).trans
          (((cAs i₁ _ p₂).trans ((congrArg (i₁ ≫ ·) hn).trans
            (((cAs i₁ p₁ _).symm.trans (congrArg (· ≫ _) h1)).trans
              (Category.id_comp _)))).symm) }
  let rinv : G.1 ⟶ F.1 := rGF invB
  have hrinv_app : ∀ f : R, rinv.app (op (basicOpen f)) =
      @CategoryTheory.inv _ _ _ _ (ψ.1.app (op (basicOpen f))) (hI f) :=
    fun f => TopCat.Sheaf.extend_hom_app G.1 F hB invB f
  have hl : ψ.1 ≫ rinv = 𝟙 F.1 := rFF.symm.injective (NatTrans.ext (funext fun f => by
    have _ := hI f.unop
    change ψ.1.app (op (basicOpen f.unop)) ≫ rinv.app (op (basicOpen f.unop)) = 𝟙 _
    rw [hrinv_app, IsIso.hom_inv_id]))
  have hr : rinv ≫ ψ.1 = 𝟙 G.1 := rGG.symm.injective (NatTrans.ext (funext fun f => by
    have _ := hI f.unop
    change rinv.app (op (basicOpen f.unop)) ≫ ψ.1.app (op (basicOpen f.unop)) = 𝟙 _
    rw [hrinv_app, IsIso.inv_hom_id]))
  exact ⟨⟨⟨rinv⟩, Sheaf.hom_ext hl, Sheaf.hom_ext hr⟩⟩
lemma nonempty_iso_via_fromTildeΓ {Rc : CommRingCat.{0}}
    {M : ModuleCat.{0} Rc} (N : (Spec Rc).Modules)
    (α : M ⟶ (modulesSpecToSheaf.obj N).1.obj (op ⊤))
    (hα : Function.Bijective α.hom)
    (hcases : ∀ f : Rc, (Subsingleton ((modulesSpecToSheaf.obj N).1.obj (op (basicOpen f))) ∧
        ∀ q : M, ∃ s : powers f, (s : Rc) • q = 0) ∨
      (Function.Bijective
          ((modulesSpecToSheaf.obj N).1.map
            (homOfLE (le_top : basicOpen f ≤ ⊤)).op).hom ∧
        ∀ s : powers f, Function.Bijective (fun q : M => (s : Rc) • q))) :
    Nonempty (AlgebraicGeometry.tilde (R := Rc) M ≅ N) := by
  let FM : TopCat.Sheaf (ModuleCat.{0} Rc) (Spec Rc) :=
    modulesSpecToSheaf.obj (AlgebraicGeometry.tilde (R := Rc) M)
  let FN : TopCat.Sheaf (ModuleCat.{0} Rc) (Spec Rc) := modulesSpecToSheaf.obj N
  let hB := PrimeSpectrum.isBasis_basic_opens (R := Rc)
  have hfn_unit : ∀ (f : Rc) (s : powers f),
      IsUnit (algebraMap Rc (Module.End Rc ↑(FN.1.obj (op (basicOpen f)))) (s : Rc)) := by
    rintro f ⟨_, k, rfl⟩
    let Uf := basicOpen f
    obtain ⟨r, hr⟩ := @IsLocalization.map_units Rc _ (.powers f)
      ↑((Spec.structureSheaf Rc).1.obj (op Uf)) _
      (openAlgebra Rc (op Uf))
      (StructureSheaf.IsLocalization.to_basicOpen Rc f) ⟨f, 1, pow_one f⟩
    let RU := (Spec Rc).ringCatSheaf.1.obj (op Uf)
    let NU : ModuleCat.{0} RU := N.val.obj (op Uf)
    let rf : RU := ((Spec Rc).ringCatSheaf.1.map (homOfLE (le_top : Uf ≤ ⊤)).op)
      ((Scheme.ΓSpecIso Rc).inv f)
    let ri : RU := r.inv
    have hmul1 : ri * rf = 1 := by
      have h : r.inv * r.val = 1 := r.inv_val; rw [hr] at h; exact h
    have hmul2 : rf * ri = 1 := by
      have h : r.val * r.inv = 1 := r.val_inv; rw [hr] at h; exact h
    have hbij : Function.Bijective (fun u : NU => rf • u) :=
      ⟨fun a b (hab : rf • a = rf • b) => by
          have h1 : ri • (rf • a) = ri • (rf • b) := congrArg (ri • ·) hab
          rwa [← mul_smul, ← mul_smul, hmul1, one_smul, one_smul] at h1,
        fun b => ⟨ri • b, by dsimp only; rw [← mul_smul, hmul2, one_smul]⟩⟩
    have hu1 : IsUnit (algebraMap Rc (Module.End Rc ↑(FN.1.obj (op Uf))) f) :=
      (Module.End.isUnit_iff _).mpr hbij
    change IsUnit (algebraMap Rc (Module.End Rc ↑(FN.1.obj (op Uf))) (f ^ k))
    rw [map_pow]; exact hu1.pow k
  let resN : ∀ f : Rc, M →ₗ[Rc] ↑(FN.1.obj (op (basicOpen f))) :=
    fun f => (α ≫ FN.1.map (homOfLE (le_top : basicOpen f ≤ ⊤)).op).hom
  let appF : ∀ f : Rc, FM.1.obj (op (basicOpen f)) ⟶
      FN.1.obj (op (basicOpen f)) := fun f =>
    ModuleCat.ofHom (R := Rc)
      (X := FM.1.obj (op (basicOpen f)))
      (Y := FN.1.obj (op (basicOpen f)))
      (IsLocalizedModule.lift (.powers f)
        (AlgebraicGeometry.tilde.toOpen M (basicOpen f)).hom (resN f) (hfn_unit f))
  let ψB : (inducedFunctor (basicOpen (R := Rc))).op ⋙ FM.1 ⟶
      (inducedFunctor (basicOpen (R := Rc))).op ⋙ FN.1 :=
    { app := fun f => appF f.unop
      naturality := fun {f₁ f₂} i => by
        let a₁ : Rc := f₁.unop; let a₂ : Rc := f₂.unop
        exact ModuleCat.hom_ext (IsLocalizedModule.ext (.powers a₁)
          (AlgebraicGeometry.tilde.toOpen M (basicOpen a₁)).hom
          (fun s => by
            obtain ⟨n, a, e⟩ : ∃ n, a₁ ∣ a₂ ^ n := by
              simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using
                (PrimeSpectrum.basicOpen_le_basicOpen_iff a₂ a₁).mp i.unop.1.le
            obtain ⟨k, hk⟩ := s.2
            have hu2 : IsUnit (algebraMap Rc
                (Module.End Rc ↑(FN.1.obj (op (basicOpen a₂)))) (a₂ ^ (n * k))) :=
              hfn_unit a₂ ⟨a₂ ^ (n * k), n * k, rfl⟩
            have hc : a₂ ^ (n * k) = (s : Rc) * a ^ k := by
              rw [← hk, pow_mul, e, mul_pow]
            rw [hc, map_mul] at hu2
            exact (((Commute.all (s : Rc) (a ^ k)).map (algebraMap Rc _)).isUnit_mul_iff.mp hu2).1)
          (LinearMap.ext fun x => by
            have hres : (FM.1.map (op i.unop.1))
                ((AlgebraicGeometry.tilde.toOpen M (basicOpen a₁)) x) =
                (AlgebraicGeometry.tilde.toOpen M (basicOpen a₂)) x :=
              cgH
                (AlgebraicGeometry.tilde.toOpen_res M _ _ i.unop.1) x
            have hl2 : (appF a₂)
                ((AlgebraicGeometry.tilde.toOpen M (basicOpen a₂)) x) = resN a₂ x :=
              IsLocalizedModule.lift_apply (.powers a₂)
                (AlgebraicGeometry.tilde.toOpen M (basicOpen a₂)).hom
                (resN a₂) (hfn_unit a₂) x
            have hl1 : (appF a₁)
                ((AlgebraicGeometry.tilde.toOpen M (basicOpen a₁)) x) = resN a₁ x :=
              IsLocalizedModule.lift_apply (.powers a₁)
                (AlgebraicGeometry.tilde.toOpen M (basicOpen a₁)).hom
                (resN a₁) (hfn_unit a₁) x
            refine ((congrArg (appF a₂) hres).trans hl2).trans ?_
            have hcomp : resN a₂ x = (FN.1.map (op i.unop.1)) (resN a₁ x) := cgH
                (FN.1.map_comp (homOfLE (le_top : basicOpen a₁ ≤ ⊤)).op
                  (op i.unop.1)) (α x)
            exact hcomp.trans (congrArg (FN.1.map (op i.unop.1)) hl1.symm))) }
  let ψ : FM ⟶ FN := ⟨TopCat.Sheaf.restrictHomEquivHom FM.1 FN hB ψB⟩
  have hψ_app : ∀ f : Rc, ψ.1.app (op (basicOpen f)) = appF f :=
    fun f => TopCat.Sheaf.extend_hom_app FM.1 FN hB ψB f
  have hbij : ∀ f : Rc, Function.Bijective (ψ.1.app (op (basicOpen f))).hom := fun f => by
    rw [hψ_app f]
    let tf := (AlgebraicGeometry.tilde.toOpen M (basicOpen f)).hom
    have : IsLocalizedModule (.powers f) tf := inferInstanceAs
      (IsLocalizedModule (.powers f) (AlgebraicGeometry.tilde.toOpen M (basicOpen f)).hom)
    rcases hcases f with ⟨hss_tgt, hkill⟩ | ⟨hres_bij, hsmul_bij⟩
    · have _ := hss_tgt
      have hzero : ∀ u : ↑(FM.1.obj (op (basicOpen f))), u = 0 := fun u => by
        obtain ⟨⟨q, s⟩, hu⟩ := IsLocalizedModule.mk'_surjective (.powers f) tf u
        exact hu.symm.trans ((IsLocalizedModule.mk'_eq_zero' (f := tf) s).mpr (hkill q))
      exact ⟨fun a b _ => (hzero a).trans (hzero b).symm, fun b => ⟨0, Subsingleton.elim _ b⟩⟩
    · have hto_bij : Function.Bijective tf := ⟨fun a b hab => by
          obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists (.powers f) tf).mp hab
          exact (hsmul_bij s).1 hs,
         fun u => by
          obtain ⟨⟨a, s⟩, hu⟩ := IsLocalizedModule.mk'_surjective (.powers f) tf u
          obtain ⟨a', ha'⟩ := (hsmul_bij s).2 a
          refine ⟨a', ((IsLocalizedModule.mk'_eq_iff.mpr ?_).symm.trans hu)⟩
          exact ((tf.map_smul (s : Rc) a').symm.trans (congrArg tf ha')).symm⟩
      have hcomp_bij : Function.Bijective ((appF f).hom ∘ tf) := by
        have hfn : ((appF f).hom ∘ tf) =
            ((FN.1.map (homOfLE (le_top : basicOpen f ≤ ⊤)).op).hom ∘ α.hom) :=
          funext fun x => IsLocalizedModule.lift_apply (.powers f) tf (resN f) (hfn_unit f) x
        rw [hfn]; exact hres_bij.comp hα
      exact ⟨fun u v huv => by
          obtain ⟨a, rfl⟩ := hto_bij.2 u; obtain ⟨b, rfl⟩ := hto_bij.2 v
          exact congrArg _ (hcomp_bij.1 huv),
        fun w => by
          obtain ⟨a, ha⟩ := hcomp_bij.2 w; exact ⟨tf a, ha⟩⟩
  have _ : IsIso ψ := siI ψ hbij
  exact ⟨SpecModulesToSheafFullyFaithful.preimageIso (asIso ψ)⟩
lemma nsP {R : Type} [CommRing R] [Algebra ℂ R]
    (ev : R →+* ℂ) (hev : ∀ c : ℂ, ev (algebraMap ℂ R c) = c)
    {P : Scheme.{0}} [Nonempty P] (p : P ⟶ Spec (.of ℂ))
    (hp_top : Function.Bijective p.appTop.hom) :
    Nonempty (AlgebraicGeometry.tilde (R := .of R) (ModuleCat.of R (R ⧸ RingHom.ker ev)) ≅
      (Scheme.Modules.pushforward (p ≫ Spec.map (ofHom ev))).obj
        (SheafOfModules.unit P.ringCatSheaf)) := by
  let m : Ideal R := RingHom.ker ev
  let ix : Spec (.of ℂ) ⟶ Spec (.of R) := Spec.map (ofHom ev)
  let g0 : P ⟶ Spec (.of R) := p ≫ ix
  let N : (Spec (.of R)).Modules :=
    (Scheme.Modules.pushforward g0).obj (SheafOfModules.unit P.ringCatSheaf)
  let ΓN : ModuleCat.{0} R := (modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)
  let eC : ℂ ≃+* Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv
  let eP : ℂ ≃+* Γ(P, ⊤) := eC.trans (RingEquiv.ofBijective p.appTop.hom hp_top)
  let ofP : Γ(P, ⊤) → ΓN := id
  have hsmul : ∀ (r : R) (u : Γ(P, ⊤)),
      r • ofP u = ofP (eP (ev r) * u) := fun r u => by
    have hnat : (Scheme.ΓSpecIso (.of R)).inv ≫ ix.appTop =
        ofHom ev ≫ (Scheme.ΓSpecIso (.of ℂ)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (ofHom ev)).symm
    have h1 : p.appTop (ix.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = eP (ev r) :=
      congrArg p.appTop (cgH hnat r)
    change g0.appTop ((Scheme.ΓSpecIso (.of R)).inv r) * u = eP (ev r) * u
    rw [← h1]; rfl
  have hev_surj : Function.Surjective ev := fun c => ⟨algebraMap ℂ R c, hev c⟩
  let qToC : (R ⧸ m) ≃+* ℂ := RingHom.quotientKerEquivOfSurjective hev_surj
  let Rc' : CommRingCat.{0} := CommRingCat.of R
  let Mq : ModuleCat.{0} Rc' := ModuleCat.of Rc' (R ⧸ m)
  let ΓN' : ModuleCat.{0} Rc' := (modulesSpecToSheaf.obj N).1.obj (op ⊤)
  let αM : Mq ⟶ ΓN' := ModuleCat.ofHom (R := Rc') (X := Mq) (Y := ΓN')
    { toFun := fun q => ofP (eP (qToC q))
      map_add' := fun a b => by change eP (qToC (a + b)) = eP (qToC a) + eP (qToC b); simp
      map_smul' := fun r a => by
        obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
        dsimp only [RingHom.id_apply]
        rw [hsmul]
        exact congrArg ofP (by
          change eP (ev (r * a₀)) = eP (ev r) * eP (ev a₀); rw [map_mul, map_mul]) }
  have hlin_bij : Function.Bijective αM.hom := by
    change Function.Bijective (eP ∘ qToC); exact eP.bijective.comp qToC.bijective
  exact nonempty_iso_via_fromTildeΓ (Rc := Rc') N αM hlin_bij
    (fun f => by
      have hg0_pt : ∀ y : P, g0.base y = ⟨m, RingHom.ker_isPrime ev⟩ := fun y => by
        change ix.base (p.base y) = ⟨m, RingHom.ker_isPrime ev⟩
        apply PrimeSpectrum.ext
        have hbot : (p.base y).asIdeal = ⊥ :=
          (Ring.isField_iff_isSimpleOrder_ideal.mp (Field.toIsField ℂ)).eq_bot_or_eq_top
            (p.base y).asIdeal |>.resolve_right (p.base y).isPrime.ne_top
        change Ideal.comap ev (p.base y).asIdeal = RingHom.ker ev
        rw [hbot]; rfl
      by_cases hfm : f ∈ m
      · refine Or.inl ⟨?_, fun q => ⟨⟨f, 1, pow_one f⟩, ?_⟩⟩
        · have hpre_bot : g0 ⁻¹ᵁ basicOpen f = ⊥ :=
            Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
              have hy' : g0.base y ∈ basicOpen f := hy
              rw [hg0_pt y] at hy'; exact hy' hfm)
          have hssP : Subsingleton Γ(P, g0 ⁻¹ᵁ basicOpen f) := by
            rw [hpre_bot]
            exact subsingleton_of_zero_eq_one
              (TopCat.Presheaf.IsSheaf.section_ext P.sheaf.2 (fun _ hx => False.elim hx))
          exact hssP
        · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          change Ideal.Quotient.mk m (f * r) = 0
          rw [qEZ]; exact m.mul_mem_right r hfm
      · refine Or.inr ⟨?_, ?_⟩
        · have hpre_top : g0 ⁻¹ᵁ basicOpen f = ⊤ :=
            Opens.ext (Set.eq_univ_iff_forall.mpr fun y => by
              change g0.base y ∈ basicOpen f; rw [hg0_pt y]; exact hfm)
          have heq : (homOfLE (g0.preimage_mono (le_top : basicOpen f ≤ ⊤))).op =
              (eqToHom (show g0 ⁻¹ᵁ basicOpen f = g0 ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)
                from hpre_top)).op :=
            congrArg Opposite.op (Subsingleton.elim _ _)
          let rmap := P.presheaf.map
            (homOfLE (g0.preimage_mono (le_top : basicOpen f ≤ ⊤))).op
          have hiso : IsIso rmap := by
            dsimp only [rmap]; rw [heq]
            exact (P.presheaf.mapIso (eqToIso (show g0 ⁻¹ᵁ basicOpen f =
              g0 ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens) from hpre_top)).op).isIso_hom
          exact (ConcreteCategory.isIso_iff_bijective rmap).mp hiso
        · rintro ⟨_, k, rfl⟩
          have hfk : ev f ^ k ≠ 0 := pow_ne_zero k hfm
          let invS : R := algebraMap ℂ R ((ev f ^ k)⁻¹)
          have hmul : ∀ q : R ⧸ m, invS • (f ^ k • q) = q ∧ f ^ k • (invS • q) = q := fun q => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
            have h1 : Ideal.Quotient.mk m (invS * (f ^ k * r)) = Ideal.Quotient.mk m r := by
              rw [Ideal.Quotient.eq]; change ev (invS * (f ^ k * r) - r) = 0
              simp only [invS, map_sub, map_mul, map_pow, hev, inv_mul_cancel_left₀ hfk, sub_self]
            exact ⟨h1, by
              change Ideal.Quotient.mk m (f ^ k * (invS * r)) = _
              rw [mul_left_comm]; exact h1⟩
          exact ⟨fun a b hab => (hmul a).1.symm.trans ((congrArg _ hab).trans (hmul b).1),
            fun b => ⟨invS • b, (hmul b).2⟩⟩)
def mBD {X : Scheme.{0}} (M0 : X.Modules)
    (hfp : SheafOfModules.IsFinitePresentation.{0} M0)
    (hfp0 : ∀ N : X.Modules, IsZero N → SheafOfModules.IsFinitePresentation.{0} N) :
    letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
    { K : Bounded X.Modules //
      (∀ n : ℤ, SheafOfModules.IsFinitePresentation.{0}
        ((DerivedCategory.homologyFunctor X.Modules n).obj
          (DerivedCategory.Bounded.ι.obj K))) ∧
      DerivedCategory.Bounded.ι.obj K =
        (DerivedCategory.singleFunctor X.Modules 0).obj M0 } := by
  letI : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard X.Modules
  let K0 : DerivedCategory X.Modules := (DerivedCategory.singleFunctor X.Modules 0).obj M0
  have hbd : DerivedCategory.TStructure.t.bounded K0 := ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
  refine ⟨⟨K0, hbd⟩, fun n => ?_, rfl⟩
  by_cases hn : n = 0
  · subst hn
    let e : M0 ≅ (DerivedCategory.homologyFunctor X.Modules 0).obj K0 :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M0).symm
    exact (ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := SheafOfModules.isFinitePresentation X.ringCatSheaf) e) hfp
  · rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hfp0 _ (K0.isZero_of_isGE 0 n hlt)
    · exact hfp0 _ (K0.isZero_of_isLE 0 n hgt)
end PC
end
namespace PD
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section P1Derived
open CD FD PG PC
def p1T0 : Spec (.of Laur) ⟶ Spec (.of (Polynomial ℂ)) :=
  Spec.map (ofHom (algebraMap (Polynomial ℂ) Laur))
def p1T1 : Spec (.of Laur) ⟶ Spec (.of (Polynomial ℂ)) := Spec.map (ofHom lFC)
instance instIsOpenImmersionP1T0 : IsOpenImmersion p1T0 :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial ℂ)
lemma p1C14 :
    (p1C 0).opensRange ⊔ (p1C 1).opensRange = ⊤ := by
  ext y
  change y ∈ (p1C 0).opensRange ∨ y ∈ (p1C 1).opensRange ↔ True
  rw [iff_true, p1C1 0, p1C1 1]
  exact p1C7 y
lemma p1C16 :
    (p1T0 ≫ p1C 0).opensRange = (p1C 0).opensRange ⊓ (p1C 1).opensRange := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨p1T0.base z, rfl⟩, ?_⟩
    rw [p1C1 1]
    change p1T0.base z ∈ p1C 0 ⁻¹ᵁ Proj.basicOpen p1P (MvPolynomial.X 1)
    have hpre := p1C6 0
    norm_num at hpre
    rw [hpre]
    have hrange := PrimeSpectrum.localization_away_comap_range Laur (Polynomial.X : Polynomial ℂ)
    have hm : PrimeSpectrum.comap (algebraMap (Polynomial ℂ) Laur) z ∈
        Set.range (PrimeSpectrum.comap (algebraMap (Polynomial ℂ) Laur)) := ⟨z, rfl⟩
    rw [hrange] at hm; exact hm
  · rintro ⟨⟨q, rfl⟩, h1⟩
    rw [p1C1 1] at h1
    have hq : q ∈ p1C 0 ⁻¹ᵁ Proj.basicOpen p1P (MvPolynomial.X 1) := h1
    have hpre := p1C6 0
    norm_num at hpre
    rw [hpre] at hq
    have hrange := PrimeSpectrum.localization_away_comap_range Laur (Polynomial.X : Polynomial ℂ)
    have hq' : q ∈ Set.range (PrimeSpectrum.comap (algebraMap (Polynomial ℂ) Laur)) := by
      rw [hrange]; exact hq
    rcases hq' with ⟨z, rfl⟩
    exact ⟨z, rfl⟩
lemma p1c (W : P1S.Opens) (z : Γ(Spec (.of Laur), p1C3 ⁻¹ᵁ W)) :
    ∃ (u₀ : Γ(Spec (.of (Polynomial ℂ)), p1C 0 ⁻¹ᵁ W))
      (u₁ : Γ(Spec (.of (Polynomial ℂ)), p1C 1 ⁻¹ᵁ W)),
      (show Γ(Spec (.of Laur), p1C3 ⁻¹ᵁ W) from p1T0.app (p1C 0 ⁻¹ᵁ W) u₀) -
        (Spec (.of Laur)).presheaf.map
          (eqToHom (show p1C3 ⁻¹ᵁ W = (p1T1 ≫ p1C 1) ⁻¹ᵁ W by
            rw [p1C2]; rfl)).op
          (p1T1.app (p1C 1 ⁻¹ᵁ W) u₁) = z := by
  obtain ⟨g, hg⟩ := poe (p1C 0 ⁻¹ᵁ W)
  let aPL : Polynomial ℂ →+* Laur := algebraMap (Polynomial ℂ) Laur
  have hg01 : p1C3 ⁻¹ᵁ W = basicOpen (aPL g) := by
    change p1T0 ⁻¹ᵁ (p1C 0 ⁻¹ᵁ W) = basicOpen (aPL g)
    rw [hg]; rfl
  let Dg : Opens (PrimeSpectrum.Top (Polynomial ℂ)) := basicOpen g
  let DgL : Opens (PrimeSpectrum.Top Laur) := basicOpen (aPL g)
  let T₀ := ↑((Spec.structureSheaf (Polynomial ℂ)).1.obj (op Dg))
  let T₀₁ := ↑((Spec.structureSheaf Laur).1.obj (op DgL))
  let aT0 : Algebra (Polynomial ℂ) T₀ := openAlgebra (Polynomial ℂ) (op Dg)
  let aT01 : Algebra Laur T₀₁ := openAlgebra Laur (op DgL)
  let ρ₀ : T₀ →+* T₀₁ := (p1T0.app Dg).hom
  have hρ₀ : ∀ p : Polynomial ℂ, ρ₀ (@algebraMap (Polynomial ℂ) T₀ _ _ aT0 p) =
      @algebraMap Laur T₀₁ _ _ aT01 (aPL p) := fun p => by
    have h1 := cgH
      (p1T0.naturality (homOfLE (le_top : Dg ≤ ⊤)).op)
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv p)
    have hnat : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ p1T0.appTop =
        ofHom aPL ≫ (Scheme.ΓSpecIso (.of Laur)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (ofHom aPL)).symm
    have h2 := cgH hnat p
    exact h1.symm.trans (congrArg ((Spec (.of Laur)).presheaf.map (homOfLE le_top).op) h2)
  let z' : T₀₁ := (Spec (.of Laur)).presheaf.map (eqToHom hg01.symm).op z
  obtain ⟨u, q, huq⟩ := @als Laur _ _ _ lFC
    (fun c => by simp [lFC])
    (by simpa [lFC] using ltm) lbs
    g T₀ T₀₁ _ _ aT0 (StructureSheaf.IsLocalization.to_basicOpen (Polynomial ℂ) g)
    aT01 (StructureSheaf.IsLocalization.to_basicOpen Laur (aPL g)) ρ₀ hρ₀ z'
  let u₀ : Γ(Spec (.of (Polynomial ℂ)), p1C 0 ⁻¹ᵁ W) :=
    (Spec (.of (Polynomial ℂ))).presheaf.map (eqToHom hg).op u
  let u₁ : Γ(Spec (.of (Polynomial ℂ)), p1C 1 ⁻¹ᵁ W) :=
    (Spec (.of (Polynomial ℂ))).presheaf.map (homOfLE (le_top : p1C 1 ⁻¹ᵁ W ≤ ⊤)).op
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv (-q))
  refine ⟨u₀, u₁, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso
    ((Spec (.of Laur)).presheaf.mapIso (eqToIso hg01.symm).op).hom).1
  dsimp only [Functor.mapIso_hom, eqToIso.hom, eqToHom_op]
  have hL1 : ((Spec (.of Laur)).presheaf.map (eqToHom hg01.symm).op)
      (p1T0.app (p1C 0 ⁻¹ᵁ W) u₀) = ρ₀ u := by
    have hn := (cgH (p1T0.naturality (eqToHom hg).op) u).symm
    change p1T0.app (p1C 0 ⁻¹ᵁ W) u₀ =
      (Spec (.of Laur)).presheaf.map (eqToHom hg01).op (ρ₀ u) at hn
    rw [hn]
    refine (cgH ((Spec (.of Laur)).presheaf.map_comp
      (eqToHom hg01).op (eqToHom hg01.symm).op) (ρ₀ u)).symm.trans ?_
    have hop : (eqToHom hg01).op ≫ (eqToHom hg01.symm).op = 𝟙 (op DgL) := op_comp.symm.trans
        (congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 DgL)))
    exact (congrArg (fun α => ((Spec (.of Laur)).presheaf.map α) (ρ₀ u)) hop).trans
      (cgH ((Spec (.of Laur)).presheaf.map_id (op DgL)) (ρ₀ u))
  have hL2 : ((Spec (.of Laur)).presheaf.map (eqToHom hg01.symm).op)
      (((Spec (.of Laur)).presheaf.map
        (eqToHom (show p1C3 ⁻¹ᵁ W = (p1T1 ≫ p1C 1) ⁻¹ᵁ W by
          rw [p1C2]; rfl)).op)
        (p1T1.app (p1C 1 ⁻¹ᵁ W) u₁)) = -algebraMap Laur T₀₁ (lFC q) := by
    have hn1 := (cgH
      (p1T1.naturality (homOfLE (le_top : p1C 1 ⁻¹ᵁ W ≤ ⊤)).op)
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv (-q))).symm
    have hnat : (Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv ≫ p1T1.appTop =
        ofHom lFC ≫ (Scheme.ΓSpecIso (.of Laur)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (ofHom lFC)).symm
    have hn2 := cgH hnat (-q)
    change _ = -@algebraMap Laur T₀₁ _ _ aT01 (lFC q)
    rw [show p1T1.app (p1C 1 ⁻¹ᵁ W) u₁ = ((Spec (.of Laur)).presheaf.map (homOfLE le_top).op)
          ((Scheme.ΓSpecIso (.of Laur)).inv (lFC (-q))) from
      hn1.trans (congrArg ((Spec (.of Laur)).presheaf.map (homOfLE le_top).op) hn2)]
    have hmc : ∀ {U₁ U₂ U₃ : (Spec (.of Laur)).Opens} (α : U₁ ⟶ U₂) (β : U₂ ⟶ U₃)
        (w : Γ(Spec (.of Laur), U₃)),
        ((Spec (.of Laur)).presheaf.map α.op) (((Spec (.of Laur)).presheaf.map β.op) w) =
        ((Spec (.of Laur)).presheaf.map (α ≫ β).op) w := fun α β w =>
      (cgH ((Spec (.of Laur)).presheaf.map_comp β.op α.op) w).symm
    refine (hmc _ _ _).trans ((hmc _ _ _).trans ?_)
    have hsub : (eqToHom hg01.symm ≫ eqToHom (show p1C3 ⁻¹ᵁ W = (p1T1 ≫ p1C 1) ⁻¹ᵁ W by
        rw [p1C2]; rfl)) ≫ homOfLE (le_top : (p1T1 ≫ p1C 1) ⁻¹ᵁ W ≤ ⊤) =
        homOfLE (le_top : DgL ≤ ⊤) := rfl
    refine (congrArg (fun α => ((Spec (.of Laur)).presheaf.map α.op)
      ((Scheme.ΓSpecIso (.of Laur)).inv (lFC (-q)))) hsub).trans ?_
    rw [map_neg, map_neg, map_neg]; rfl
  exact ((((Spec (.of Laur)).presheaf.map (eqToHom hg01.symm).op).hom.map_sub _ _).trans
    (congrArg₂ (· - ·) hL1 hL2)).trans ((sub_neg_eq_add _ _).trans huq)
abbrev p1M (j : Fin 2) : P1S.Modules := (Scheme.Modules.pushforward (p1C j)).obj
    (SheafOfModules.unit (Spec (.of (Polynomial ℂ))).ringCatSheaf)
instance instSchemeModBinBip {Z : Scheme.{0}} (A B : Z.Modules) :
    HasBinaryBiproduct A B :=
  (@Abelian.hasBinaryBiproducts Z.Modules _ _).has_binary_biproduct A B
lemma bpz {Y : Scheme.{0}} {U A B W : Y.Modules}
    (u0 : U ⟶ A) (u1 : U ⟶ B) (v0 : A ⟶ W) (v1 : B ⟶ W) (w : U ⟶ W)
    (e0 : u0 ≫ v0 = w) (e1 : u1 ≫ v1 = w) :
    (biprod.lift u0 u1 : U ⟶ A ⊞ B) ≫ biprod.desc v0 (-v1) = 0 := by
  rw [biprod.lift_desc, e0, Preadditive.comp_neg, e1, add_neg_cancel]
abbrev p1C15 : ShortComplex P1S.Modules where
  X₁ := SheafOfModules.unit P1S.ringCatSheaf
  X₂ := p1M 0 ⊞ p1M 1
  X₃ := (Scheme.Modules.pushforward p1C3).obj
    (SheafOfModules.unit (Spec (.of Laur)).ringCatSheaf)
  f := biprod.lift (uPH1 (p1C 0) : _ ⟶ p1M 0) (uPH1 (p1C 1) : _ ⟶ p1M 1)
  g := biprod.desc (pRH2 p1T0 (p1C 0) : p1M 0 ⟶ _)
    (-pRH1 p1T1 (p1C 1) p1C3 p1C2 : p1M 1 ⟶ _)
  zero := bpz _ _ _ _ _ (uPH3 p1T0 (p1C 0)) (uPH2 p1T1 (p1C 1) p1C3 p1C2)
lemma ceo {Y : Scheme.{0}} {A M0 M1 M2 : Y.Modules}
    (u0 : A ⟶ M0) (u1 : A ⟶ M1) (v0 : M0 ⟶ M2) (v1 : M1 ⟶ M2)
    (hz : (biprod.lift u0 u1 : A ⟶ M0 ⊞ M1) ≫ biprod.desc v0 (-v1) = 0)
    (W : Y.Opens)
    (hinj : ∀ s₁ s₂ : A.val.obj (op W), u0.val.app (op W) s₁ = u0.val.app (op W) s₂ →
      u1.val.app (op W) s₁ = u1.val.app (op W) s₂ → s₁ = s₂)
    (hex : ∀ (a0 : M0.val.obj (op W)) (a1 : M1.val.obj (op W)),
      v0.val.app (op W) a0 = v1.val.app (op W) a1 →
      ∃ s : A.val.obj (op W), u0.val.app (op W) s = a0 ∧ u1.val.app (op W) s = a1)
    (hsurj : ∀ z : M2.val.obj (op W), ∃ (a0 : M0.val.obj (op W)) (a1 : M1.val.obj (op W)),
        v0.val.app (op W) a0 - v1.val.app (op W) a1 = z) :
    let f : A ⟶ M0 ⊞ M1 := biprod.lift u0 u1
    let g : M0 ⊞ M1 ⟶ M2 := biprod.desc v0 (-v1)
    Function.Injective (f.val.app (op W)) ∧
    Function.Exact (f.val.app (op W)) (g.val.app (op W)) ∧
    Function.Surjective (g.val.app (op W)) := by
  intro f g
  let π0 : M0 ⊞ M1 ⟶ M0 := biprod.fst
  let π1 : M0 ⊞ M1 ⟶ M1 := biprod.snd
  let ι0 : M0 ⟶ M0 ⊞ M1 := biprod.inl
  let ι1 : M1 ⟶ M0 ⊞ M1 := biprod.inr
  have hf0 : ∀ s, π0.val.app (op W) (f.val.app (op W) s) = u0.val.app (op W) s := fun s =>
    cgH (congrArg (fun φ => φ.val.app (op W)) (biprod.lift_fst u0 u1)) s
  have hf1 : ∀ s, π1.val.app (op W) (f.val.app (op W) s) = u1.val.app (op W) s := fun s =>
    cgH (congrArg (fun φ => φ.val.app (op W)) (biprod.lift_snd u0 u1)) s
  have hsum : ∀ x : (M0 ⊞ M1).val.obj (op W),
      ι0.val.app (op W) (π0.val.app (op W) x) + ι1.val.app (op W) (π1.val.app (op W) x) = x :=
    fun x => cgH
      (congrArg (fun φ : M0 ⊞ M1 ⟶ M0 ⊞ M1 => φ.val.app (op W)) biprod.total) x
  have hg : ∀ (a0 : M0.val.obj (op W)) (a1 : M1.val.obj (op W)),
      g.val.app (op W) (ι0.val.app (op W) a0 + ι1.val.app (op W) a1) =
      v0.val.app (op W) a0 - v1.val.app (op W) a1 := fun a0 a1 => by
    have e0 : g.val.app (op W) (ι0.val.app (op W) a0) = v0.val.app (op W) a0 :=
      cgH (congrArg (fun φ => φ.val.app (op W)) (biprod.inl_desc v0 (-v1))) a0
    have e1 : g.val.app (op W) (ι1.val.app (op W) a1) = -(v1.val.app (op W) a1) :=
      cgH (congrArg (fun φ => φ.val.app (op W)) (biprod.inr_desc v0 (-v1))) a1
    rw [map_add, e0, e1, sub_eq_add_neg]
  refine ⟨fun s₁ s₂ hs => hinj s₁ s₂
      ((hf0 s₁).symm.trans ((congrArg _ hs).trans (hf0 s₂)))
      ((hf1 s₁).symm.trans ((congrArg _ hs).trans (hf1 s₂))),
    fun x => ⟨fun hx => ?_, fun ⟨s, hs⟩ => ?_⟩,
    fun z => by obtain ⟨a0, a1, h⟩ := hsurj z; exact ⟨_, (hg a0 a1).trans h⟩⟩
  · have hgx : g.val.app (op W)
        (ι0.val.app (op W) (π0.val.app (op W) x) + ι1.val.app (op W) (π1.val.app (op W) x)) = 0 :=
            by
      rw [hsum x]; exact hx
    rw [hg] at hgx
    obtain ⟨s, hs0, hs1⟩ := hex _ _ (sub_eq_zero.mp hgx)
    exact ⟨s, by rw [← hsum (f.val.app (op W) s), ← hsum x, hf0, hf1, hs0, hs1]⟩
  · rw [← hs]; exact cgH (congrArg (fun φ => φ.val.app (op W)) hz) s
lemma p1C13 : SSE p1C15 := fun W => by
  obtain ⟨hinj0, hex0⟩ := toi (p1C 0) (p1C 1) p1T0 p1T1
    p1C2 p1C14 p1C16 W
  exact ceo
    (uPH1 (p1C 0) : _ ⟶ p1M 0) (uPH1 (p1C 1) : _ ⟶ p1M 1)
    (pRH2 p1T0 (p1C 0) : p1M 0 ⟶ _)
    (pRH1 p1T1 (p1C 1) p1C3 p1C2 : p1M 1 ⟶ _)
    p1C15.zero W
    (fun s₁ s₂ h0 h1 => hinj0 s₁ s₂
      ((uPH (p1C 0) W s₁).symm.trans (h0.trans (uPH (p1C 0) W s₂)))
      ((uPH (p1C 1) W s₁).symm.trans (h1.trans (uPH (p1C 1) W s₂))))
    (fun a0 a1 h01 => by
      obtain ⟨s, hs0, hs1⟩ := hex0 a0 a1
        ((pRH p1T0 (p1C 0) W a0).symm.trans
          (h01.trans (pRH3 p1T1 (p1C 1) p1C3 p1C2 W a1)))
      exact ⟨s, (uPH (p1C 0) W s).trans hs0, (uPH (p1C 1) W s).trans hs1⟩)
    (fun z => by
      obtain ⟨a0, a1, h⟩ := p1c W z
      refine ⟨a0, a1, ?_⟩
      let R01 := Γ(Spec (.of Laur), p1C3 ⁻¹ᵁ W)
      have e0 : (pRH2 p1T0 (p1C 0)).val.app (op W) a0 =
          (p1T0.app (p1C 0 ⁻¹ᵁ W) a0 : R01) := pRH p1T0 (p1C 0) W a0
      have e1 : (pRH1 p1T1 (p1C 1) p1C3 p1C2).val.app (op W) a1 =
          (_ : R01) := pRH3 p1T1 (p1C 1) p1C3 p1C2 W a1
      exact (congrArg₂ (HSub.hSub : R01 → R01 → R01) e0 e1).trans h)
lemma p1T5 : Function.Bijective p1T.appTop.hom := by
  obtain ⟨hinj, _⟩ := toi (p1C 0) (p1C 1) p1T0 p1T1
    p1C2 p1C14 p1C16 ⊤
  have hchart_c : ∀ (j : Fin 2) (c : Γ(Spec (.of ℂ), ⊤)),
      ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom)
        ((p1C j).appTop (p1T.appTop c)) =
      Polynomial.C ((Scheme.ΓSpecIso (.of ℂ)).hom c) := fun j c => by
    have h1 : (p1C j).appTop (p1T.appTop c) =
        (p1C j ≫ p1T).appTop c := rfl
    rw [h1, p1C4]
    have hnat := cgH
      (Scheme.ΓSpecIso_naturality (ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))) c
    exact hnat
  refine ⟨fun c₁ c₂ hc => ?_, fun s => ?_⟩
  · apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).hom).1
    exact Polynomial.C_injective
      ((hchart_c 0 c₁).symm.trans ((congrArg _ (congrArg _ hc)).trans (hchart_c 0 c₂)))
  · let p : Polynomial ℂ := (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom ((p1C 0).appTop s)
    let q : Polynomial ℂ := (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom ((p1C 1).appTop s)
    have hpq : algebraMap (Polynomial ℂ) Laur p = lFC q := by
      have h0 : p1T0.appTop ((p1C 0).appTop s) =
          p1T1.appTop ((p1C 1).appTop s) := by
        change p1C3.appTop s = (p1T1 ≫ p1C 1).appTop s
        rw [p1C2]; rfl
      have hn0 := cgH
        (Scheme.ΓSpecIso_naturality (ofHom (algebraMap (Polynomial ℂ) Laur)))
        ((p1C 0).appTop s)
      have hn1 := cgH
        (Scheme.ΓSpecIso_naturality (ofHom lFC))
        ((p1C 1).appTop s)
      exact hn0.symm.trans ((congrArg (Scheme.ΓSpecIso (.of Laur)).hom h0).trans hn1)
    obtain ⟨hp, hq⟩ := lgc p q hpq
    let c : Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv (p.coeff 0)
    have hcc : (Scheme.ΓSpecIso (.of ℂ)).hom c = p.coeff 0 :=
      cgH (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (p.coeff 0)
    refine ⟨c, hinj (p1T.appTop c) s ?_ ?_⟩
    · apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom).1
      change (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom ((p1C 0).appTop (p1T.appTop c)) = p
      rw [hchart_c 0 c, hcc]; exact hp.symm
    · apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom).1
      change (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom ((p1C 1).appTop (p1T.appTop c)) = q
      rw [hchart_c 1 c, hcc]; exact hq.symm
lemma hFE {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    {A B : C} (e : A ≅ B) (hB : HFE F B) : HFE F A := by
  rcases hB with ⟨R, hI, hC, hD⟩
  let RA : RightResData C A :=
    { X := R.X, ι := e.hom ≫ R.ι, d := R.d,
      ι_d := by rw [cAs, R.ι_d, comp_zero], d_d := R.d_d }
  refine ⟨RA, hI,
    { mono_ι := by have := hC.mono_ι; exact mono_comp e.hom R.ι
      exact_zero := (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk e (Iso.refl (R.X 0))
        (Iso.refl (R.X 1)) (by simp [RA]) (by simp [RA]))).mpr hC.exact_zero
      exact_succ := hC.exact_succ },
    { mono_ι := by
        have : Mono (F.map R.ι) := hD.mono_ι
        have : Mono (F.map e.hom ≫ F.map R.ι) := mono_comp (F.map e.hom) (F.map R.ι)
        simpa only [RA, RightResData.map, F.map_comp]
      exact_zero := (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (F.mapIso e)
        (Iso.refl (F.obj (R.X 0))) (Iso.refl (F.obj (R.X 1)))
        (by simp [RA, RightResData.map])
        (by simp [RA, RightResData.map]))).mpr hD.exact_zero
      exact_succ := hD.exact_succ }⟩
lemma hFE4 {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    {B₁ B₂ : C} (h1 : HFE F B₁) (h2 : HFE F B₂) :
    HFE F (B₁ ⊞ B₂) := by
  let sp : ShortComplex.Splitting (ShortComplex.mk (biprod.inl : B₁ ⟶ B₁ ⊞ B₂)
      (biprod.snd : B₁ ⊞ B₂ ⟶ B₂) biprod.inl_snd) :=
    { r := biprod.fst, s := biprod.inr,
      f_r := biprod.inl_fst, s_g := biprod.inr_snd, id := biprod.total }
  have _ := sp
  rcases h1 with ⟨R₁, hI₁, hC₁, hD₁⟩
  rcases h2 with ⟨R₂, hI₂, hC₂, hD₂⟩
  let R : RightResData C (B₁ ⊞ B₂) :=
    { X := fun n => R₁.X n ⊞ R₂.X n
      ι := biprod.map R₁.ι R₂.ι
      d := fun n => biprod.map (R₁.d n) (R₂.d n)
      ι_d := by ext <;> simp [R₁.ι_d, R₂.ι_d]
      d_d := fun n => by ext <;> simp [R₁.d_d n, R₂.d_d n] }
  have hI : ∀ n, Injective (R.X n) := fun n => by
    have := hI₁ n; have := hI₂ n
    exact ⟨fun g h _ => ⟨biprod.lift (Injective.factorThru (g ≫ biprod.fst) h)
      (Injective.factorThru (g ≫ biprod.snd) h), by apply biprod.hom_ext <;> simp⟩⟩
  have hbp_exact : ∀ {E : Type 1} [Category.{0} E] [Abelian E]
      {S₁ S₂ : ShortComplex E} (e1 : S₁.Exact) (e2 : S₂.Exact),
      (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
        (by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)).Exact := by
    intro E _ _ S₁ S₂ e1 e2
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    have hx1 : (x ≫ biprod.fst) ≫ S₁.g = 0 := by
      simpa using congrArg (· ≫ biprod.fst) hx
    obtain ⟨A₁, π₁, hπ₁, y₁, hy₁⟩ := e1.exact_up_to_refinements (x ≫ biprod.fst) hx1
    have hx2 : (π₁ ≫ x ≫ biprod.snd) ≫ S₂.g = 0 := by
      rw [cAs]; simpa using congrArg (fun z => π₁ ≫ z ≫ biprod.snd) hx
    obtain ⟨A₂, π₂, hπ₂, y₂, hy₂⟩ := e2.exact_up_to_refinements (π₁ ≫ x ≫ biprod.snd) hx2
    refine ⟨A₂, π₂ ≫ π₁, epi_comp π₂ π₁, biprod.lift (π₂ ≫ y₁) y₂, ?_⟩
    apply biprod.hom_ext
    · dsimp only
      simp only [cAs, biprod.map_fst, biprod.lift_fst_assoc]
      rw [← hy₁]
    · dsimp only
      simp only [cAs, biprod.map_snd, biprod.lift_snd_assoc, ← hy₂]
  let hbp_iso : ∀ {A₁ A₂ : C}, F.obj (A₁ ⊞ A₂) ≅ F.obj A₁ ⊞ F.obj A₂ := fun {A₁ A₂} =>
    { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
      inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
      hom_inv_id := by
        simp only [biprod.lift_desc, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
      inv_hom_id := by
        apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
          simp [← F.map_comp] }
  have hbp_nat : ∀ {A₁ A₂ B₁ B₂ : C} (u : A₁ ⟶ B₁) (v : A₂ ⟶ B₂),
      (@hbp_iso A₁ A₂).hom ≫ biprod.map (F.map u) (F.map v) =
        F.map (biprod.map u v) ≫ (@hbp_iso B₁ B₂).hom := fun u v => by
    apply biprod.hom_ext <;>
      simp only [hbp_iso, cAs, biprod.map_fst, biprod.map_snd,
        biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        ← F.map_comp]
  refine ⟨R, hI,
    { mono_ι := ⟨fun g₁ g₂ h => by
        have := hC₁.mono_ι; have := hC₂.mono_ι
        apply biprod.hom_ext
        · exact (cancel_mono R₁.ι).mp (by simpa [R] using congrArg (· ≫ biprod.fst) h)
        · exact (cancel_mono R₂.ι).mp (by simpa [R] using congrArg (· ≫ biprod.snd) h)⟩
      exact_zero := hbp_exact hC₁.exact_zero hC₂.exact_zero
      exact_succ := fun n => hbp_exact (hC₁.exact_succ n) (hC₂.exact_succ n) },
    { mono_ι := ⟨fun g₁ g₂ h => by
        have : Mono (F.map R₁.ι) := hD₁.mono_ι
        have : Mono (F.map R₂.ι) := hD₂.mono_ι
        suffices hs : g₁ ≫ (@hbp_iso B₁ B₂).hom = g₂ ≫ (@hbp_iso B₁ B₂).hom by
          simpa only [cAs, Iso.hom_inv_id, Category.comp_id] using
            congrArg (· ≫ (@hbp_iso B₁ B₂).inv) hs
        apply biprod.hom_ext
        · apply (cancel_mono (F.map R₁.ι)).mp
          have h1 := congrArg (· ≫ F.map biprod.fst) h
          dsimp only [R, RightResData.map, hbp_iso] at h1 ⊢
          simpa only [cAs, biprod.lift_fst, ← F.map_comp, biprod.map_fst] using h1
        · apply (cancel_mono (F.map R₂.ι)).mp
          have h2 := congrArg (· ≫ F.map biprod.snd) h
          dsimp only [R, RightResData.map, hbp_iso] at h2 ⊢
          simpa only [cAs, biprod.lift_snd, ← F.map_comp, biprod.map_snd] using h2⟩
      exact_zero := (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk hbp_iso
        hbp_iso hbp_iso
(hbp_nat _ _)
(hbp_nat _ _))).mpr
        (hbp_exact hD₁.exact_zero hD₂.exact_zero)
      exact_succ := fun n => (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk hbp_iso
        hbp_iso hbp_iso
(hbp_nat _ _)
(hbp_nat _ _))).mpr
        (hbp_exact (hD₁.exact_succ n) (hD₂.exact_succ n)) }⟩
lemma hFE1 {X Y : Scheme.{0}} (f : Y ⟶ X)
    (B : Type) [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    (g : Spec (.of B) ⟶ Y) :
    have : EnoughInjectives Y.Modules := instEnoughInjectivesSchemeModules Y
    HFE (Scheme.Modules.pushforward f)
      ((Scheme.Modules.pushforward g).obj (SheafOfModules.unit (Spec (.of B)).ringCatSheaf)) := by
  have : EnoughInjectives Y.Modules := instEnoughInjectivesSchemeModules Y
  obtain ⟨S, ⟨e1⟩, hF2, hF3, hS_sec⟩ := pet B
  let SG := S.map (Scheme.Modules.pushforward g)
  have hSG_sec : SSE SG := PC.sectionwiseShortExact_pushforward g hS_sec
  have hSG_se : SG.ShortExact := sEo hSG_sec
  have hFSG_se : (SG.map (Scheme.Modules.pushforward f)).ShortExact := sEo
      (PC.sectionwiseShortExact_pushforward f hSG_sec)
  have hGF2 : IFM SG.X₂ := iFM2 g hF2
  have hGF3 : IFM SG.X₃ := iFM2 g hF3
  have hF3_res : HFE (Scheme.Modules.pushforward f) SG.X₃ :=
    hFE3 (Scheme.Modules.pushforward f) IFM
      (fun M _ => iFM1 M)
      (fun hT h1 => iFM hT h1)
      (fun hT h1 => psE f hT h1) hGF3
  have hF2_res : HFE (Scheme.Modules.pushforward f) SG.X₂ :=
    hFE3 (Scheme.Modules.pushforward f) IFM
      (fun M _ => iFM1 M)
      (fun hT h1 => iFM hT h1)
      (fun hT h1 => psE f hT h1) hGF2
  have hF1_res : HFE (Scheme.Modules.pushforward f) SG.X₁ :=
    hFE2 (Scheme.Modules.pushforward f) hSG_se hFSG_se hF2_res hF3_res
  exact hFE (Scheme.Modules.pushforward f)
    ((Scheme.Modules.pushforward g).mapIso e1.symm) hF1_res
theorem dPp {R : Type} [CommRing R] [Algebra ℂ R]
    (ev : R →+* ℂ) (hev : ∀ c : ℂ, ev (algebraMap ℂ R c) = c)
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R)) (i : P1S ⟶ Y)
    (hif : i ≫ f = p1T ≫ Spec.map (ofHom ev)) :
    have : EnoughInjectives Y.Modules := instEnoughInjectivesSchemeModules Y
    letI : HasDerivedCategory.{1} (Spec (.of R)).Modules :=
      HasDerivedCategory.standard (Spec (.of R)).Modules
    Nonempty
      ((DerivedCategory.singleFunctor (Spec (.of R)).Modules 0).obj
          (AlgebraicGeometry.tilde (R := .of R) (ModuleCat.of R (R ⧸ RingHom.ker ev))) ≅
        OMA.S_mo_445447.derivedPushforward f (OMA.S_mo_445447.subschemeStructureSheaf i)) := by
  have : EnoughInjectives Y.Modules := instEnoughInjectivesSchemeModules Y
  let _ : HasDerivedCategory.{1} (Spec (.of R)).Modules :=
    HasDerivedCategory.standard (Spec (.of R)).Modules
  let _ : HasDerivedCategory.{1} Y.Modules := HasDerivedCategory.standard Y.Modules
  let F := Scheme.Modules.pushforward f
  let SI := p1C15.map (Scheme.Modules.pushforward i)
  have hSI_sec : SSE SI := PC.sectionwiseShortExact_pushforward i p1C13
  have hFSI_sec : SSE (SI.map F) := PC.sectionwiseShortExact_pushforward f hSI_sec
  have hSI : SI.ShortExact := sEo hSI_sec
  have hFSI : (SI.map F).ShortExact := sEo hFSI_sec
  let G := Scheme.Modules.pushforward i
  have hX3 : HFE F SI.X₃ := hFE F
      ((Scheme.Modules.pushforwardComp p1C3 i).app
        (SheafOfModules.unit (Spec (.of Laur)).ringCatSheaf))
      (hFE1 f Laur (p1C3 ≫ i))
  let eBip : G.obj p1C15.X₂ ≅ G.obj (p1M 0) ⊞ G.obj (p1M 1) :=
    { hom := biprod.lift (G.map (biprod.fst : p1M 0 ⊞ p1M 1 ⟶ p1M 0))
        (G.map (biprod.snd : p1M 0 ⊞ p1M 1 ⟶ p1M 1))
      inv := biprod.desc (G.map (biprod.inl : p1M 0 ⟶ p1M 0 ⊞ p1M 1))
        (G.map (biprod.inr : p1M 1 ⟶ p1M 0 ⊞ p1M 1))
      hom_inv_id := by
        rw [biprod.lift_desc, ← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
      inv_hom_id := by
        apply biprod.hom_ext <;> apply biprod.hom_ext'
        · rw [← cAs, biprod.inl_desc_assoc, cAs, biprod.lift_fst, ← G.map_comp,
            biprod.inl_fst, G.map_id, Category.id_comp, biprod.inl_fst]
        · rw [← cAs, biprod.inr_desc_assoc, cAs, biprod.lift_fst, ← G.map_comp,
            biprod.inr_fst, G.map_zero, Category.id_comp, biprod.inr_fst]
        · rw [← cAs, biprod.inl_desc_assoc, cAs, biprod.lift_snd, ← G.map_comp,
            biprod.inl_snd, G.map_zero, Category.id_comp, biprod.inl_snd]
        · rw [← cAs, biprod.inr_desc_assoc, cAs, biprod.lift_snd, ← G.map_comp,
            biprod.inr_snd, G.map_id, Category.id_comp, biprod.inr_snd] }
  have hA0 : HFE F (G.obj (p1M 0)) := hFE F ((Scheme.Modules.pushforwardComp (p1C 0) i).app _)
      (hFE1 f (Polynomial ℂ) (p1C 0 ≫ i))
  have hA1 : HFE F (G.obj (p1M 1)) := hFE F ((Scheme.Modules.pushforwardComp (p1C 1) i).app _)
      (hFE1 f (Polynomial ℂ) (p1C 1 ≫ i))
  have hX2 : HFE F SI.X₂ := hFE F eBip (hFE4 F hA0 hA1)
  have hX1 : HFE F (OMA.S_mo_445447.subschemeStructureSheaf i) :=
    (hFE2 F hSI hFSI hX2 hX3 : HFE F SI.X₁)
  obtain ⟨eDer⟩ := rDF F hX1
  have _ : Nonempty P1S := p1i.nonempty
  obtain ⟨eSky⟩ := nsP ev hev p1T p1T5
  let ePush : F.obj (OMA.S_mo_445447.subschemeStructureSheaf i) ≅
      (Scheme.Modules.pushforward (p1T ≫ Spec.map (ofHom ev))).obj
        (SheafOfModules.unit P1S.ringCatSheaf) :=
    ((Scheme.Modules.pushforwardComp i f).app _).symm ≪≫
      ((Scheme.Modules.pushforwardCongr hif).app _)
  exact ⟨(DerivedCategory.singleFunctor (Spec (.of R)).Modules 0).mapIso (eSky ≪≫ ePush.symm) ≪≫
    eDer.symm⟩
end P1Derived
end PD
end

/-! ### Exceptional divisors E1, E2, flopped smooth curves C, D, and main theorem -/

noncomputable section
noncomputable section Section3
open OMA.S_mo_445447 SR FD PG PC
open TopologicalSpace
abbrev iD1 (i : Fin 7) : Prop := i = 0 ∨ i = 1 ∨ i = 2
abbrev iD2 (i : Fin 7) : Prop := i = 4 ∨ i = 5 ∨ i = 6
lemma p3p (a : Fin 3) : Prime (MvPolynomial.X a : P31) := by
  let kill : P31 →+* P31 :=
    eval₂Hom MvPolynomial.C (fun c => if c = a then 0 else MvPolynomial.X c)
  have hsub : ∀ f : P31, f - kill f ∈ Ideal.span ({MvPolynomial.X a} : Set P31) := fun f => by
        induction f using MvPolynomial.induction_on with
        | C c => simp [kill]
        | add p q hp hq =>
          have : p + q - kill (p + q) = (p - kill p) + (q - kill q) := by rw [map_add]; ring
          rw [this]; exact Ideal.add_mem _ hp hq
        | mul_X p c ih =>
          by_cases hca : c = a
          · subst hca
            have : p * MvPolynomial.X c - kill (p * MvPolynomial.X c) = p * MvPolynomial.X c := by
              simp [kill]
            rw [this]; exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_singleton _))
          · have : p * MvPolynomial.X c - kill (p * MvPolynomial.X c) =
                (p - kill p) * MvPolynomial.X c := by simp [kill, hca]; ring
            rw [this]; exact Ideal.mul_mem_right _ _ ih
  have hdvd_iff : ∀ f : P31, MvPolynomial.X a ∣ f ↔ kill f = 0 := fun f =>
    ⟨fun ⟨g, hg⟩ => by rw [hg, map_mul]; simp [kill],
     fun hf => by have hs := hsub f; rw [hf, sub_zero] at hs; exact Ideal.mem_span_singleton.mp hs⟩
  refine ⟨MvPolynomial.X_ne_zero a, fun hu => ?_, fun f g hfg => ?_⟩
  · rcases hu with ⟨u, hu⟩
    have := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) u.val_inv
    have h0 : MvPolynomial.eval (0 : Fin 3 → ℂ) (u.val * u.inv) = 0 := by
      rw [map_mul, hu]; simp
    rw [u.val_inv, map_one] at h0; exact one_ne_zero h0
  · rw [hdvd_iff, map_mul, mul_eq_zero] at hfg
    exact hfg.imp (hdvd_iff f).mpr (hdvd_iff g).mpr
def pX0 : PrimeSpectrum P31 := ⟨Ideal.span ({MvPolynomial.X (0 : Fin 3)} : Set P31),
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero (0 : Fin 3))).mpr (p3p 0)⟩
def oP3 : PrimeSpectrum P31 := ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 3 → ℂ)),
    RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin 3 → ℂ))⟩
lemma mpX (f : P31) : f ∈ pX0.asIdeal ↔ MvPolynomial.X (0 : Fin 3) ∣ f := Ideal.mem_span_singleton
lemma Xmp : (MvPolynomial.X (0 : Fin 3) : P31) ∈ pX0.asIdeal :=
  Ideal.subset_span (Set.mem_singleton _)
lemma X2n : (MvPolynomial.X (2 : Fin 3) : P31) ∉ pX0.asIdeal := by
  intro h
  rw [mpX] at h
  rcases h with ⟨g, hg⟩
  have he := congrArg (MvPolynomial.eval (![0, 0, 1] : Fin 3 → ℂ)) hg
  simp at he
lemma Xmo (a : Fin 3) : (MvPolynomial.X a : P31) ∈ oP3.asIdeal := by
  change MvPolynomial.eval (0 : Fin 3 → ℂ) (MvPolynomial.X a) = 0
  simp
lemma oP31 (q : PrimeSpectrum P31)
    (h0 : MvPolynomial.X 0 ∈ q.asIdeal) (h1 : MvPolynomial.X 1 ∈ q.asIdeal)
    (h2 : MvPolynomial.X 2 ∈ q.asIdeal) : q = oP3 := by
  have hle : oP3.asIdeal ≤ q.asIdeal := by
    intro f hf
    change MvPolynomial.eval (0 : Fin 3 → ℂ) f = 0 at hf
    rw [f.as_sum]
    refine q.asIdeal.sum_mem fun e _ => ?_
    by_cases he0 : e = 0
    · subst he0
      have hc0 : f.coeff 0 = 0 := by
        rw [MvPolynomial.eval_eq'] at hf
        rw [Finset.sum_eq_single 0
          (fun d _ hd => by
            have ⟨a, ha⟩ : ∃ a : Fin 3, d a ≠ 0 := by
              by_contra hall; push Not at hall; exact hd (Finsupp.ext hall)
            rw [Finset.prod_eq_zero (Finset.mem_univ a) (show (0 : Fin 3 → ℂ) a ^ d a =
                0 from zero_pow ha), mul_zero])
          (fun h => by simp [MvPolynomial.notMem_support_iff.mp h])] at hf
        simpa using hf
      simp [hc0]
    · have ⟨a, ha⟩ : ∃ a : Fin 3, e a ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (Finsupp.ext hall)
      have hXa : MvPolynomial.X a ∈ q.asIdeal := by
        fin_cases a; exact h0; exact h1; exact h2
      rw [MvPolynomial.monomial_eq]
      refine q.asIdeal.mul_mem_left _ ?_
      rw [Finsupp.prod]
      have ham : a ∈ e.support := Finsupp.mem_support_iff.mpr ha
      rw [← Finset.mul_prod_erase _ _ ham]
      exact q.asIdeal.mul_mem_right _ (q.asIdeal.pow_mem_of_mem hXa _ (Nat.pos_of_ne_zero ha))
  have hmax : oP3.asIdeal.IsMaximal := by
    have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 3 → ℂ)) :=
      fun c => ⟨MvPolynomial.C c, evC c⟩
    exact Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField ℂ))
  exact PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle).symm
lemma plp (P : Ideal P31) [hP : P.IsPrime] (hle : P ≤ pX0.asIdeal) :
    P = ⊥ ∨ P = pX0.asIdeal := by
  by_cases h0 : P = ⊥
  · exact Or.inl h0
  · refine Or.inr (le_antisymm hle ?_)
    obtain ⟨f, hfP, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hX0 : (MvPolynomial.X (0 : Fin 3) : P31) ∈ P := by
      suffices ∀ (d : ℕ) (g : P31), g.totalDegree ≤ d → g ≠ 0 → g ∈ P →
          MvPolynomial.X (0 : Fin 3) ∈ P from this f.totalDegree f le_rfl hf0 hfP
      intro d
      induction d with
      | zero =>
        intro g hgd hg0 hgP
        obtain ⟨k, hk⟩ := (mpX g).mp (hle hgP)
        have hk0 : k ≠ 0 := fun h => hg0 (by rw [hk, h, mul_zero])
        have hdeg : g.totalDegree = (MvPolynomial.X (0 : Fin 3) : P31).totalDegree +
            k.totalDegree := by
          rw [hk]; exact MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0) hk0
        rw [MvPolynomial.totalDegree_X] at hdeg; omega
      | succ m ih =>
        intro g hgd hg0 hgP
        obtain ⟨k, hk⟩ := (mpX g).mp (hle hgP)
        have hk0 : k ≠ 0 := fun h => hg0 (by rw [hk, h, mul_zero])
        have hdeg : g.totalDegree = 1 + k.totalDegree := by
          rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 0) hk0,
            MvPolynomial.totalDegree_X]
        rw [hk] at hgP
        rcases hP.mem_or_mem hgP with hX | hkP
        · exact hX
        · exact ih k (by omega) hk0 hkP
    exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0))
lemma sia (i : Fin 7) (q : PrimeSpectrum P31) :
    Nonempty (YS.presheaf.stalk ((chartι i).base q) ≃+* AtPrime q.asIdeal) := by
  have _ : q.asIdeal.IsPrime := q.isPrime
  let _ : Algebra P31 ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q) :=
    (StructureSheaf.toStalk P31 q).hom.toAlgebra
  have _ : IsLocalization.AtPrime ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q)
      q.asIdeal := StructureSheaf.IsLocalization.to_stalk P31 q
  let e1 : ((Spec (.of P31)).presheaf.stalk (q : Spec (.of P31))) ≃+*
      AtPrime q.asIdeal :=
    (IsLocalization.algEquiv q.asIdeal.primeCompl
      ((TopCat.Presheaf.stalk (Spec.structureSheaf P31).1) q)
      (AtPrime q.asIdeal)).toRingEquiv
  have _ : IsIso ((chartι i).stalkMap q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (chartι i))).2 q
  let e2 : YS.presheaf.stalk ((chartι i).base q) ≃+*
      (Spec (.of P31)).presheaf.stalk (q : Spec (.of P31)) :=
    (asIso ((chartι i).stalkMap q)).commRingCatIsoToRingEquiv
  exact ⟨e2.trans e1⟩
lemma rKD3 (i : Fin 7) :
    ringKrullDim (YS.presheaf.stalk ((chartι i).base pX0)) = 1 := by
  obtain ⟨e⟩ := sia i pX0
  rw [ringKrullDim_eq_of_ringEquiv e]
  have _ : pX0.asIdeal.IsPrime := pX0.isPrime
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height pX0.asIdeal (AtPrime pX0.asIdeal)]
  have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31) < pX0 :=
    lt_of_le_of_ne bot_le (fun h => MvPolynomial.X_ne_zero (0 : Fin 3)
      (Ideal.mem_bot.mp (congrArg asIdeal h ▸ Xmp)))
  have hht : pX0.asIdeal.height = 1 := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    apply le_antisymm
    · rw [Order.height_le_iff']
      intro l hl
      by_contra hlen
      have h2 : 2 ≤ l.length := by
        have : ¬ ((l.length : ℕ∞) ≤ (1 : ℕ)) := hlen
        rw [Nat.cast_le] at this; omega
      let q0 : PrimeSpectrum P31 := l ⟨0, by omega⟩
      let q1 : PrimeSpectrum P31 := l ⟨1, by omega⟩
      let q2 : PrimeSpectrum P31 := l ⟨2, by omega⟩
      have h01 : q0 < q1 := l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1,
          by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have h12 : q1 < q2 := l.strictMono (show (⟨1, by omega⟩ : Fin (l.length + 1)) < ⟨2,
          by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      have h2le : q2 ≤ pX0 := hl ▸ l.monotone (Fin.le_last _)
      have _ : q0.asIdeal.IsPrime := q0.isPrime
      have _ : q1.asIdeal.IsPrime := q1.isPrime
      rcases plp q1.asIdeal (le_trans (le_of_lt h12) h2le) with hb1 | hp1
      · exact (not_lt_of_ge (show q1 ≤ q0 by
          change q1.asIdeal ≤ q0.asIdeal; rw [hb1]; exact bot_le)) h01
      · exact (ne_of_lt h12) (PrimeSpectrum.ext (le_antisymm (le_of_lt h12) (by
          rw [hp1]; exact h2le)))
    · let s1 : LTSeries (PrimeSpectrum P31) :=
        { length := 1
          toFun := ![(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31), pX0]
          step := fun i => by fin_cases i; exact hbot_lt }
      exact Order.length_le_height (show s1.last ≤ pX0 from le_rfl)
  rw [hht]; rfl
lemma rKD (i : Fin 7) (p0 p1 q : PrimeSpectrum P31)
    (h01 : p0 < p1) (h1q : p1 < q) :
    ringKrullDim (YS.presheaf.stalk ((chartι i).base q)) ≠ 1 := by
  obtain ⟨e⟩ := sia i q
  rw [ringKrullDim_eq_of_ringEquiv e]
  have _ : q.asIdeal.IsPrime := q.isPrime
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (AtPrime q.asIdeal)]
  have h2 : (2 : ℕ∞) ≤ q.asIdeal.height := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    let s2 : LTSeries (PrimeSpectrum P31) :=
      { length := 2
        toFun := ![p0, p1, q]
        step := fun j => by fin_cases j; exact h01; exact h1q }
    exact Order.length_le_height (show s2.last ≤ q from le_rfl)
  intro h1
  have h21 : (2 : WithBot ℕ∞) ≤ 1 := h1 ▸ WithBot.coe_le_coe.mpr h2
  norm_num at h21
lemma rKD1 (i : Fin 7) (q : PrimeSpectrum P31)
    (a b : Fin 3) (hab : a ≠ b)
    (ha : MvPolynomial.X a ∈ q.asIdeal) (hb : MvPolynomial.X b ∈ q.asIdeal) :
    ringKrullDim (YS.presheaf.stalk ((chartι i).base q)) ≠ 1 := by
  let p0 : PrimeSpectrum P31 := ⟨⊥, Ideal.isPrime_bot⟩
  let p1 : PrimeSpectrum P31 := ⟨Ideal.span ({MvPolynomial.X a} : Set P31),
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero a)).mpr (p3p a)⟩
  have h01 : p0 < p1 := lt_of_le_of_ne bot_le fun h =>
    MvPolynomial.X_ne_zero a (Ideal.mem_bot.mp (by
      have hm : MvPolynomial.X a ∈ p1.asIdeal := Ideal.subset_span (Set.mem_singleton _)
      rwa [← congrArg asIdeal h] at hm))
  have h1q : p1 < q := lt_of_le_of_ne
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))
    (fun h => by
      have hba : MvPolynomial.X b ∈ p1.asIdeal := by rw [congrArg asIdeal h]; exact hb
      rcases Ideal.mem_span_singleton.mp hba with ⟨g, hg⟩
      let pt : Fin 3 → ℂ := fun c => if c = a then 0 else 1
      have he := congrArg (MvPolynomial.eval pt) hg
      simp [pt, Ne.symm hab] at he)
  exact rKD i p0 p1 q h01 h1q
def dE1 : Set YS := {y | ∃ (i : Fin 7) (_ : iD1 i) (q : PrimeSpectrum P31),
    MvPolynomial.X 0 ∈ q.asIdeal ∧ (chartι i).base q = y}
def dE2 : Set YS := {y | ∃ (i : Fin 7) (_ : iD2 i) (q : PrimeSpectrum P31),
    MvPolynomial.X 0 ∈ q.asIdeal ∧ (chartι i).base q = y}
lemma cfM {i k : Fin 7} {q q' : PrimeSpectrum P31}
    (heq : (chartι k).base q = (chartι i).base q') (r : RB1) :
    (cS k).phi r ∈ q.asIdeal ↔ (cS i).phi r ∈ q'.asIdeal := by
  have hf : (chartι k ≫ fMor).base q = (chartι i ≫ fMor).base q' := congrArg fMor.base heq
  rw [chartι_comp_fMor, chartι_comp_fMor] at hf
  exact Iff.of_eq (congrArg (fun p : PrimeSpectrum RB1 => r ∈ p.asIdeal) hf)
lemma mem_chartι_preimage_basicOpen (k j : Fin 7) (q : PrimeSpectrum P31) :
    (chartι k).base q ∈ Proj.basicOpen rP (genH j) ↔ (cS k).rat j ∉ q.asIdeal :=
  Set.ext_iff.mp (congrArg (fun U : (Spec (.of P31)).Opens =>
      U.carrier) (chartι_preimage_basicOpen k j)) q
lemma crm {i k : Fin 7} {q q' : PrimeSpectrum P31}
    (heq : (chartι k).base q = (chartι i).base q') (j : Fin 7) :
    (cS k).rat j ∈ q.asIdeal ↔ (cS i).rat j ∈ q'.asIdeal := by
  have h1 := mem_chartι_preimage_basicOpen k j q
  have h2 := mem_chartι_preimage_basicOpen i j q'
  change (chartι k).base q ∈ Proj.basicOpen rP (genH j) ↔ _ at h1
  change (chartι i).base q' ∈ Proj.basicOpen rP (genH j) ↔ _ at h2
  rw [heq] at h1
  exact not_iff_not.mp (h1.symm.trans h2)
lemma d1X {i : Fin 7} (hi : iD1 i) {q : PrimeSpectrum P31}
    (hq : MvPolynomial.X 0 ∈ q.asIdeal) :
    (cS i).phi rU ∈ q.asIdeal ∧ (cS i).phi rV ∈ q.asIdeal ∧
    (cS i).phi rZ ∈ q.asIdeal ∧ (cS i).phi rW ∈ q.asIdeal ∧
    (∀ k : Fin 7, ¬ iD1 k → (cS i).rat k ∈ q.asIdeal) := by
  let k0 : P31 →+* P31 := eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hdvd0 : ∀ f : P31, k0 f = 0 → f ∈ q.asIdeal := fun f hf => by
    have hsub : ∀ p : P31, p - k0 p ∈ q.asIdeal := fun p => by
      clear hf
      induction p using MvPolynomial.induction_on with
      | C c => simp [k0]
      | add a b ha hb =>
        rw [show a + b - k0 (a + b) = (a - k0 a) + (b - k0 b) by rw [map_add]; ring]
        exact q.asIdeal.add_mem ha hb
      | mul_X a c ih =>
        fin_cases c
        · simp only [Fin.zero_eta, Fin.isValue, map_mul, k0, e2X, cv0, mul_zero, sub_zero]
          exact q.asIdeal.mul_mem_left _ hq
        · have he : a * MvPolynomial.X 1 - k0 (a * MvPolynomial.X 1) = (a - k0 a) *
            MvPolynomial.X 1 := by
            simp [k0]; ring
          change a * MvPolynomial.X 1 - k0 (a * MvPolynomial.X 1) ∈ q.asIdeal
          rw [he]; exact q.asIdeal.mul_mem_right _ ih
        · have he : a * MvPolynomial.X 2 - k0 (a * MvPolynomial.X 2) = (a - k0 a) *
            MvPolynomial.X 2 := by
            simp [k0]; ring
          change a * MvPolynomial.X 2 - k0 (a * MvPolynomial.X 2) ∈ q.asIdeal
          rw [he]; exact q.asIdeal.mul_mem_right _ ih
    have hs := hsub f; rwa [hf, sub_zero] at hs
  rcases hi with rfl | rfl | rfl
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS0, mRH2]), hdvd0 _ (by simp [k0, cS, cS0, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS0, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS0, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
    · exact hdvd0 _ (by simp [k0, cS, cS0])
    · exact hdvd0 _ (by simp [k0, cS, cS0])
    · exact hdvd0 _ (by simp [k0, cS, cS0])
    · exact hdvd0 _ (by simp [k0, cS, cS0])
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS1, mRH2]), hdvd0 _ (by simp [k0, cS, cS1, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS1, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS1, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
    · exact hdvd0 _ (by simp [k0, cS, cS1])
    · exact hdvd0 _ (by simp [k0, cS, cS1])
    · exact hdvd0 _ (by simp [k0, cS, cS1])
    · exact hdvd0 _ (by simp [k0, cS, cS1])
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS2, mRH2]), hdvd0 _ (by simp [k0, cS, cS2, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS2, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS2, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
    · exact hdvd0 _ (by simp [k0, cS, cS2])
    · exact hdvd0 _ (by simp [k0, cS, cS2])
    · exact hdvd0 _ (by simp [k0, cS, cS2])
    · exact hdvd0 _ (by simp [k0, cS, cS2])
lemma d2X {i : Fin 7} (hi : iD2 i) {q : PrimeSpectrum P31}
    (hq : MvPolynomial.X 0 ∈ q.asIdeal) :
    (cS i).phi rU ∈ q.asIdeal ∧ (cS i).phi rV ∈ q.asIdeal ∧
    (cS i).phi rZ ∈ q.asIdeal ∧ (cS i).phi rW ∈ q.asIdeal ∧
    (∀ k : Fin 7, ¬ iD2 k → (cS i).rat k ∈ q.asIdeal) := by
  let k0 : P31 →+* P31 := eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hdvd0 : ∀ f : P31, k0 f = 0 → f ∈ q.asIdeal := fun f hf => by
    have hsub : ∀ p : P31, p - k0 p ∈ q.asIdeal := fun p => by
      clear hf
      induction p using MvPolynomial.induction_on with
      | C c => simp [k0]
      | add a b ha hb =>
        rw [show a + b - k0 (a + b) = (a - k0 a) + (b - k0 b) by rw [map_add]; ring]
        exact q.asIdeal.add_mem ha hb
      | mul_X a c ih =>
        fin_cases c
        · simp only [Fin.zero_eta, Fin.isValue, map_mul, k0, e2X, cv0, mul_zero, sub_zero]
          exact q.asIdeal.mul_mem_left _ hq
        · have he : a * MvPolynomial.X 1 - k0 (a * MvPolynomial.X 1) = (a - k0 a) *
            MvPolynomial.X 1 := by
            simp [k0]; ring
          change a * MvPolynomial.X 1 - k0 (a * MvPolynomial.X 1) ∈ q.asIdeal
          rw [he]; exact q.asIdeal.mul_mem_right _ ih
        · have he : a * MvPolynomial.X 2 - k0 (a * MvPolynomial.X 2) = (a - k0 a) *
            MvPolynomial.X 2 := by
            simp [k0]; ring
          change a * MvPolynomial.X 2 - k0 (a * MvPolynomial.X 2) ∈ q.asIdeal
          rw [he]; exact q.asIdeal.mul_mem_right _ ih
    have hs := hsub f; rwa [hf, sub_zero] at hs
  rcases hi with rfl | rfl | rfl
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS4, mRH2]), hdvd0 _ (by simp [k0, cS, cS4, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS4, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS4, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact hdvd0 _ (by simp [k0, cS, cS4])
    · exact hdvd0 _ (by simp [k0, cS, cS4])
    · exact hdvd0 _ (by simp [k0, cS, cS4])
    · exact hdvd0 _ (by simp [k0, cS, cS4])
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS5, mRH2]), hdvd0 _ (by simp [k0, cS, cS5, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS5, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS5, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact hdvd0 _ (by simp [k0, cS, cS5])
    · exact hdvd0 _ (by simp [k0, cS, cS5])
    · exact hdvd0 _ (by simp [k0, cS, cS5])
    · exact hdvd0 _ (by simp [k0, cS, cS5])
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
  · refine ⟨hdvd0 _ (by simp [k0, cS, cS6, mRH2]), hdvd0 _ (by simp [k0, cS, cS6, mRH3]),
      hdvd0 _ (by simp [k0, cS, cS6, mRH1]),
      hdvd0 _ (by simp [k0, cS, cS6, mRH]),
      fun k hk => ?_⟩
    fin_cases k
    · exact hdvd0 _ (by simp [k0, cS, cS6])
    · exact hdvd0 _ (by simp [k0, cS, cS6])
    · exact hdvd0 _ (by simp [k0, cS, cS6])
    · exact hdvd0 _ (by simp [k0, cS, cS6])
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr (Or.inl rfl)) hk
    · exact absurd (Or.inr (Or.inr rfl)) hk
lemma chartι_preimage_divE1 (k : Fin 7) :
    (chartι k).base ⁻¹' dE1 =
      if iD1 k then PrimeSpectrum.zeroLocus ({MvPolynomial.X 0} : Set P31) else (∅ : Set
          (PrimeSpectrum P31)) := by
  ext q
  split_ifs with hk
  · refine ⟨fun ⟨i, hi, q', hq', heq⟩ => Set.singleton_subset_iff.mpr ?_,
        fun hq => ⟨k, hk, q, Set.singleton_subset_iff.mp hq, rfl⟩⟩
    obtain ⟨hU, _, _, hW, hrat⟩ := d1X hi hq'
    rcases hk with rfl | rfl | rfl
    · have h := (cfM heq.symm rU).mpr hU
      rwa [show (cS 0).phi rU = MvPolynomial.X 0 by simp [cS, cS0, mRH2]] at h
    · have h := (cfM heq.symm rW).mpr hW
      rwa [show (cS 1).phi rW = MvPolynomial.X 0 by simp [cS, cS1, mRH]] at h
    · have h := (crm heq.symm 3).mpr (hrat 3 (by simp [iD1]))
      rwa [show (cS 2).rat 3 = MvPolynomial.X 0 by simp [cS, cS2]] at h
  · exact iff_of_false (by
      rintro ⟨i, hi, q', hq', heq⟩
      have hnot : (cS i).rat k ∈ q'.asIdeal := (d1X hi hq').2.2.2.2 k hk
      have hmem : (chartι i).base q' ∈ Proj.basicOpen rP (genH k) := by
        rw [heq, ← chartι_opensRange k]; exact ⟨q, rfl⟩
      exact (mem_chartι_preimage_basicOpen i k q').mp hmem hnot) id
lemma chartι_preimage_divE2 (k : Fin 7) :
    (chartι k).base ⁻¹' dE2 =
      if iD2 k then PrimeSpectrum.zeroLocus ({MvPolynomial.X 0} : Set P31) else (∅ : Set
          (PrimeSpectrum P31)) := by
  ext q
  split_ifs with hk
  · refine ⟨fun ⟨i, hi, q', hq', heq⟩ => Set.singleton_subset_iff.mpr ?_,
        fun hq => ⟨k, hk, q, Set.singleton_subset_iff.mp hq, rfl⟩⟩
    obtain ⟨_, hV, hZ, hW, hrat⟩ := d2X hi hq'
    rcases hk with rfl | rfl | rfl
    · have h := (crm heq.symm 3).mpr (hrat 3 (by simp [iD2]))
      rwa [show (cS 4).rat 3 = MvPolynomial.X 0 by simp [cS, cS4]] at h
    · have h := (cfM heq.symm rV).mpr hV
      rwa [show (cS 5).phi rV = MvPolynomial.X 0 by simp [cS, cS5, mRH3]] at h
    · have hY : (cS i).phi (rZ - rW) ∈ q'.asIdeal := by
        rw [map_sub]; exact q'.asIdeal.sub_mem hZ hW
      have h := (cfM heq.symm (rZ - rW)).mpr hY
      have hev : (cS 6).phi (rZ - rW) = MvPolynomial.X 0 := by
        rw [map_sub]; simp only [cS, cS6, mRH1, mRH]
        calc MvPolynomial.X 0 * (hP31 * (1 + MvPolynomial.X 0 * MvPolynomial.X 1 *
            MvPolynomial.X 2)) -
              MvPolynomial.X 0 * (hP31 * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
                  1))
            = (2 * hP31) * MvPolynomial.X 0 := by ring
          _ = MvPolynomial.X 0 := by rw [tmh, one_mul]
      rwa [hev] at h
  · exact iff_of_false (by
      rintro ⟨i, hi, q', hq', heq⟩
      have hnot : (cS i).rat k ∈ q'.asIdeal := (d2X hi hq').2.2.2.2 k hk
      have hmem : (chartι i).base q' ∈ Proj.basicOpen rP (genH k) := by
        rw [heq, ← chartι_opensRange k]; exact ⟨q, rfl⟩
      exact (mem_chartι_preimage_basicOpen i k q').mp hmem hnot) id
lemma iCo (Z : Set YS)
    (h : ∀ k : Fin 7, IsClosed ((chartι k).base ⁻¹' Z)) : IsClosed Z := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨k, q, rfl⟩ := cc y
  refine ⟨(chartι k).base '' ((chartι k).base ⁻¹' Z)ᶜ, ?_,
    (chartι k).isOpenEmbedding.isOpenMap _ (h k).isOpen_compl, ⟨q, hy, rfl⟩⟩
  rintro _ ⟨q', hq', rfl⟩; exact hq'
lemma iCd : IsClosed dE1 := iCo dE1 fun k => by
    rw [chartι_preimage_divE1 k]
    split_ifs; exact PrimeSpectrum.isClosed_zeroLocus _; exact isClosed_empty
lemma iCd1 : IsClosed dE2 := iCo dE2 fun k => by
    rw [chartι_preimage_divE2 k]
    split_ifs; exact PrimeSpectrum.isClosed_zeroLocus _; exact isClosed_empty
lemma ddE : Disjoint dE1 dE2 := Set.disjoint_left.mpr fun y h1 h2 => by
    rcases h1 with ⟨i, hi, q, _, rfl⟩
    have hm : q ∈ (chartι i).base ⁻¹' dE2 := h2
    rw [chartι_preimage_divE2 i, if_neg (by rcases hi with rfl | rfl | rfl <;> simp [iD2])] at hm
    exact hm
lemma dE12 : dE1 ≠ dE2 := fun h => by
  have hm : (chartι 2).base oP3 ∈ dE1 := ⟨2, Or.inr (Or.inr rfl), oP3, Xmo 0, rfl⟩
  exact Set.disjoint_left.mp ddE hm (h ▸ hm)
lemma fMe (i : Fin 7) (q : PrimeSpectrum P31)
    (hU : (cS i).phi rU ∈ q.asIdeal) (hV : (cS i).phi rV ∈ q.asIdeal)
    (hZ : (cS i).phi rZ ∈ q.asIdeal) (hW : (cS i).phi rW ∈ q.asIdeal) :
    fMor.base ((chartι i).base q) = (x0Pt : XS) := by
  have hp : (chartι i ≫ fMor).base q = fMor.base ((chartι i).base q) := rfl
  rw [← hp, chartι_comp_fMor]
  have hle : x0Pt.asIdeal ≤ Ideal.comap (cS i).phi q.asIdeal := by
    change oIR ≤ _; rw [oIR1, Ideal.span_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact hU
    · exact hV
    · exact hZ
    · exact hW
  have hpr : (Ideal.comap (cS i).phi q.asIdeal).IsPrime := q.isPrime.comap _
  exact PrimeSpectrum.ext (originIdealR_isMaximal.eq_of_le hpr.ne_top hle).symm
lemma iGP : IsGenericPoint ((chartι 2).base pX0) dE1 := by
  rw [IsGenericPoint]
  apply le_antisymm
  · exact iCd.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨2, Or.inr (Or.inr rfl), pX0, Xmp, rfl⟩)
  · rintro _ ⟨i, hi, q, hq, rfl⟩
    rw [mem_closure_iff]
    intro W hW hqW
    have hp_cl : ∀ (q0 : PrimeSpectrum P31), MvPolynomial.X 0 ∈ q0.asIdeal →
        ∀ U : Set (PrimeSpectrum P31), IsOpen U → q0 ∈ U → pX0 ∈ U := by
      intro q0 hq0 U hU hq0U
      by_contra hnp
      have hcl : q0 ∈ (Uᶜ : Set (PrimeSpectrum P31)) := by
        have h1 : pX0 ∈ Uᶜ := hnp
        have hle : pX0.asIdeal ≤ q0.asIdeal :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq0)
        have hsp : pX0 ⤳ q0 := (PrimeSpectrum.le_iff_specializes _ _).mp hle
        exact hsp.mem_closed hU.isClosed_compl h1
      exact hcl hq0U
    have hpi : (chartι i).base pX0 ∈ W := hp_cl q hq _ (hW.preimage (chartι i).continuous) hqW
    have hin2 : (chartι i).base pX0 ∈ (chartι 2).opensRange := by
      rw [chartι_opensRange 2]
      refine (mem_chartι_preimage_basicOpen i 2 pX0).mpr ?_
      rcases hi with rfl | rfl | rfl
      · simpa [cS, cS0] using X2n
      · simpa [cS, cS1] using X2n
      · simp [cS, cS2]; exact pX0.isPrime.one_notMem
    obtain ⟨q2, hq2⟩ := hin2
    have hq2_div : q2 ∈ (chartι 2).base ⁻¹' dE1 := by
      change (chartι 2).base q2 ∈ dE1; rw [hq2]; exact ⟨i, hi, pX0, Xmp, rfl⟩
    rw [chartι_preimage_divE1 2, if_pos (Or.inr (Or.inr rfl))] at hq2_div
    have hq2_X0 : MvPolynomial.X 0 ∈ q2.asIdeal := Set.singleton_subset_iff.mp hq2_div
    have hp2 : (chartι 2).base pX0 ∈ W :=
      hp_cl q2 hq2_X0 _ (hW.preimage (chartι 2).continuous) (by
        change (chartι 2).base q2 ∈ W; rwa [hq2])
    exact ⟨(chartι 2).base pX0, hp2, rfl⟩
lemma iGP1 : IsGenericPoint ((chartι 4).base pX0) dE2 := by
  rw [IsGenericPoint]
  apply le_antisymm
  · exact iCd1.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨4, Or.inl rfl, pX0, Xmp, rfl⟩)
  · rintro _ ⟨i, hi, q, hq, rfl⟩
    rw [mem_closure_iff]
    intro W hW hqW
    have hp_cl : ∀ (q0 : PrimeSpectrum P31), MvPolynomial.X 0 ∈ q0.asIdeal →
        ∀ U : Set (PrimeSpectrum P31), IsOpen U → q0 ∈ U → pX0 ∈ U := fun q0 hq0 U hU hq0U => by
      by_contra hnp
      exact ((PrimeSpectrum.le_iff_specializes _ _).mp
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq0))).mem_closed
        hU.isClosed_compl hnp hq0U
    have hpi : (chartι i).base pX0 ∈ W := hp_cl q hq _ (hW.preimage (chartι i).continuous) hqW
    have hin4 : (chartι i).base pX0 ∈ (chartι 4).opensRange := by
      rw [chartι_opensRange 4]
      refine (mem_chartι_preimage_basicOpen i 4 pX0).mpr ?_
      rcases hi with rfl | rfl | rfl
      · simp [cS, cS4]; exact pX0.isPrime.one_notMem
      · simpa [cS, cS5] using X2n
      · simpa [cS, cS6] using X2n
    obtain ⟨q4, hq4⟩ := hin4
    have hq4_div : q4 ∈ (chartι 4).base ⁻¹' dE2 := by
      change (chartι 4).base q4 ∈ dE2; rw [hq4]; exact ⟨i, hi, pX0, Xmp, rfl⟩
    rw [chartι_preimage_divE2 4, if_pos (Or.inl rfl)] at hq4_div
    have hq4_X0 : MvPolynomial.X 0 ∈ q4.asIdeal := Set.singleton_subset_iff.mp hq4_div
    have hp4 : (chartι 4).base pX0 ∈ W :=
      hp_cl q4 hq4_X0 _ (hW.preimage (chartι 4).continuous) (by
        change (chartι 4).base q4 ∈ W; rwa [hq4])
    exact ⟨(chartι 4).base pX0, hp4, rfl⟩
lemma dE11 : IsExceptionalDivisorComponent fMor dE1 := ⟨iCd, iGP.isIrreducible,
    ⟨(chartι 2).base pX0, iGP, rKD3 2⟩,
    by
      rintro _ ⟨i, hi, q, hq, rfl⟩
      rw [eLf]; change fMor.base _ = x0Pt
      obtain ⟨hU, hV, hZ, hW, _⟩ := d1X hi hq
      exact fMe i q hU hV hZ hW⟩
lemma dE21 : IsExceptionalDivisorComponent fMor dE2 := ⟨iCd1, iGP1.isIrreducible,
    ⟨(chartι 4).base pX0, iGP1, rKD3 4⟩,
    by
      rintro _ ⟨i, hi, q, hq, rfl⟩
      rw [eLf]; change fMor.base _ = x0Pt
      obtain ⟨hU, hV, hZ, hW, _⟩ := d2X hi hq
      exact fMe i q hU hV hZ hW⟩
def eC0 : P31 →+* Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
def eC3 : P31 →+* Polynomial ℂ := eval₂Hom Polynomial.C ![0, Polynomial.X, 0]
def eC31 : P31 →+* Polynomial ℂ := eval₂Hom Polynomial.C ![0, 0, Polynomial.X]
def cP (i₀ : Fin 7) (n : ℕ) (a : RA1) (ha : a ∈ rP n) : Polynomial ℂ :=
  eC0 ((cS i₀).toPoly (HomogeneousLocalization.Away.mk rP (gHm i₀) n a
    (by simpa using ha)))
lemma eOR1 (k : Fin 4) : eOR (mkR (MvPolynomial.X k)) = 0 := aeX (0 : Fin 4 → ℂ) k
lemma eC01 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) (r : RB1) :
    eC0 ((cS i₀).phi r) = Polynomial.C (eOR r) := by
  refine rBr (eC0.comp (cS i₀).phi)
    (Polynomial.C.comp eOR.toRingHom)
    (fun c => by
      simp only [rAp, (cS i₀).phi_alg, eC0, e2C]
      exact congrArg Polynomial.C (eOR.commutes c).symm)
    ?_ ?_ ?_ ?_ r
  all_goals rcases hi₀ with rfl | rfl <;> (
    dsimp only [RingHom.comp_apply, cS, cS2, cS4]
    simp only [mRH2, mRH3, mRH1, mRH]
    simp [eC0, rU, rV, rZ, rW, AlgHom.toRingHom_eq_coe, eOR1])
lemma eC02 (j : Fin 7) :
    eC0 ((cS 2).rat j) = (![0, 0, 1, Polynomial.X, 0, 0, 0] : Fin 7 → Polynomial ℂ) j := by
  fin_cases j <;> simp [eC0, cS, cS2]
lemma eC03 (j : Fin 7) :
    eC0 ((cS 4).rat j) = (![0, 0, 0, Polynomial.X, 1, 0, 0] : Fin 7 → Polynomial ℂ) j := by
  fin_cases j <;> simp [eC0, cS, cS4]
lemma cPa (i₀ : Fin 7) (n : ℕ) (a b : RA1)
    (ha : a ∈ rP n) (hb : b ∈ rP n) :
    cP i₀ n (a + b) ((rP n).add_mem ha hb) =
      cP i₀ n a ha + cP i₀ n b hb := by
  dsimp only [cP]; rw [← map_add, ← map_add]; refine congrArg _ (congrArg _ ?_)
  apply hVIn; rw [ HomogeneousLocalization.val_add, hVMk, hVMk, hVMk, Localization.add_mk_self]
lemma cPz (i₀ : Fin 7) (n : ℕ) :
    cP i₀ n 0 (rP n).zero_mem = 0 := by
  dsimp only [cP]
  have h0 : HomogeneousLocalization.Away.mk rP (gHm i₀) n 0
      (by simpa only [smul_eq_mul, mul_one] using (rP n).zero_mem) = 0 := by
    apply hVIn; rw [ hVMk, HomogeneousLocalization.val_zero, Localization.mk_zero]
  rw [h0, map_zero, map_zero]
lemma cPm (i₀ : Fin 7) (n m : ℕ) (a b : RA1)
    (ha : a ∈ rP n) (hb : b ∈ rP m) :
    cP i₀ (n + m) (a * b) (SetLike.mul_mem_graded ha hb) =
      cP i₀ n a ha * cP i₀ m b hb := by
  dsimp only [cP]; rw [← map_mul, ← map_mul]; refine congrArg _ (congrArg _ ?_)
  apply hVIn; rw [ HomogeneousLocalization.val_mul, hVMk, hVMk, hVMk, Localization.mk_mul]
  congr 1; exact Subtype.ext (pow_add _ n m)
lemma cPp (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) (r : RB1) :
    cP i₀ 0 (rBE r).1 (rBE r).2 =
      Polynomial.C (eOR r) := by
  dsimp only [cP]
  have hmk : HomogeneousLocalization.Away.mk rP (gHm i₀) 0
      (rBE r).1 (by simpa only [zero_smul] using (rBE r).2) = aZ i₀ r := by
    apply hVIn; rw [hVMk, vaZ]; rfl
  rw [hmk, (cS i₀).toPoly_awayZero, eC01 i₀ hi₀ r]
lemma cPg (i₀ : Fin 7) (j : Fin 7) :
    cP i₀ 1 (genH j) (gHm j) = eC0 ((cS i₀).rat j) := by
  dsimp only [cP]
  rw [show HomogeneousLocalization.Away.mk rP (gHm i₀) 1 (genH j) _ =
    aR i₀ j from rfl, (cS i₀).toPoly_awayRatio]
lemma cPn (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) :
    ∀ (n : ℕ) (a : RA1) (ha : a ∈ rP n), (cP i₀ n a ha).natDegree ≤ n := by
  have hrat_deg : ∀ j : Fin 7, (eC0 ((cS i₀).rat j)).natDegree ≤ 1 := fun j => by
    rcases hi₀ with rfl | rfl
    · rw [eC02 j]; fin_cases j <;> simp
    · rw [eC03 j]; fin_cases j <;> simp
  intro n
  have hjpow : ∀ (r : RB1) (hr : r ∈ jI ^ n),
      (cP i₀ n (rM n r hr) (rMm n r hr)).natDegree ≤ n := by
    induction n with
    | zero =>
      intro r hr
      have heq : rM 0 r hr = (rBE r).1 := rfl
      have h1 : cP i₀ 0 (rM 0 r hr) (rMm 0 r hr) =
          Polynomial.C (eOR r) := by
        simpa [heq] using cPp i₀ hi₀ r
      rw [h1, Polynomial.natDegree_C]
    | succ m ih =>
      intro r hr
      have hr' : r ∈ jI * jI ^ m := (pow_succ' jI m) ▸ hr
      refine Submodule.smul_induction_on' (p := fun x (hx : x ∈ jI * jI ^ m) =>
          (cP i₀ (m + 1) (rM (m + 1) x (pow_succ' jI m ▸ hx))
            (rMm _ _ _)).natDegree ≤ m + 1) hr' ?_ ?_
      · intro s hs t ht
        have hp1 : ∀ {z : RB1}, z ∈ jI → z ∈ jI ^ 1 := fun hz => by rwa [pow_one]
        have hgen : ∀ (u : RB1) (hu : u ∈ jI), (cP i₀ 1 (rM 1 u (hp1 hu))
              (rMm 1 u _)).natDegree ≤ 1 := by
          intro u hu
          refine Submodule.span_induction (p := fun u hu => (cP i₀ 1 (rM 1 u (hp1 ‹_›))
                (rMm 1 u _)).natDegree ≤ 1) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨j, rfl⟩
            exact (cPg i₀ j).symm ▸ hrat_deg j
          · have h0 : rM 1 0 (by simp) = 0 := Subtype.ext (by simp [rM])
            simp [h0, cPz]
          · intro x y hx hy ihx ihy
            have hx1 : x ∈ jI ^ 1 := hp1 hx
            have hy1 : y ∈ jI ^ 1 := hp1 hy
            have hadd : rM 1 (x + y) (Submodule.add_mem _ hx1 hy1) =
                rM 1 x hx1 + rM 1 y hy1 :=
              Subtype.ext (map_add (Polynomial.monomial 1) x y)
            have hcp1 : cP i₀ 1 (rM 1 (x + y) (Submodule.add_mem _ hx1 hy1))
                (rMm _ _ _) =
                cP i₀ 1 (rM 1 x hx1) (rMm _ _ _) +
                cP i₀ 1 (rM 1 y hy1) (rMm _ _ _) := by
              have h1 := cPa i₀ 1 (rM 1 x hx1) (rM 1 y hy1)
                (rMm _ _ _) (rMm _ _ _)
              have hmk : HomogeneousLocalization.Away.mk rP (gHm i₀) 1
                  (rM 1 (x + y) (Submodule.add_mem _ hx1 hy1))
                  (by simpa using rMm 1 (x + y) (Submodule.add_mem _ hx1 hy1)) =
                  HomogeneousLocalization.Away.mk rP (gHm i₀) 1
                  (rM 1 x hx1 + rM 1 y hy1)
                  (by simpa using (rP 1).add_mem (rMm 1 x hx1) (rMm 1 y hy1)) := by
                apply hVIn
                rw [hVMk, hVMk, hadd]
              exact (congrArg (fun z => eC0 ((cS i₀).toPoly z)) hmk).trans h1
            rw [hcp1]
            exact (Polynomial.natDegree_add_le _ _).trans (max_le ihx ihy)
          · intro c x hx ihx
            have hmul : rM 1 (c * x) (hp1 (jI.mul_mem_left c hx)) =
                (rBE c).1 * rM 1 x (hp1 hx) := by
              exact Subtype.ext (by
                change Polynomial.monomial 1 (c * x) = Polynomial.C c * Polynomial.monomial 1 x
                rw [Polynomial.C_mul_monomial])
            have hcp : cP i₀ 1 (rM 1 (c * x) (hp1 (jI.mul_mem_left c hx))) (rMm 1 _ _) =
                Polynomial.C (eOR c) *
                  cP i₀ 1 (rM 1 x (hp1 ‹_›)) (rMm 1 x _) := by
              have := cPm i₀ 0 1 (rBE c).1
                (rM 1 x (hp1 ‹_›)) (rBE c).2 (rMm 1 x _)
              rw [cPp i₀ hi₀ c] at this
              have hmk : HomogeneousLocalization.Away.mk rP (gHm i₀) 1
                  (rM 1 (c * x) (hp1 (jI.mul_mem_left c hx)))
                  (by simpa using rMm 1 _ (hp1 (jI.mul_mem_left c hx))) =
                  HomogeneousLocalization.Away.mk rP (gHm i₀) (0 + 1)
                  ((rBE c).1 * rM 1 x (hp1 hx))
                  (by simpa using SetLike.mul_mem_graded (rBE c).2 (rMm 1 x (hp1 hx))) := by
                apply hVIn
                rw [hVMk, hVMk, hmul]
              exact (congrArg (fun z => eC0 ((cS i₀).toPoly z)) hmk).trans this
            exact (hcp ▸ Polynomial.natDegree_C_mul_le _ _).trans ihx
        have hstm : s * t ∈ jI ^ (m + 1) := (pow_succ' jI m).symm ▸ Submodule.mul_mem_mul hs ht
        have hst : rM (m + 1) (s * t) hstm = rM 1 s (hp1 hs) * rM m t ht := by
          have h := (rMm1 (hp1 hs) ht).symm
          exact Subtype.ext (by
            have hv := congrArg Subtype.val h; dsimp only [rM] at hv ⊢
            simpa only [Nat.add_comm 1 m] using hv)
        have hcp : cP i₀ (m + 1) (rM (m + 1) (s * t) hstm) (rMm _ _ hstm) =
            cP i₀ 1 (rM 1 s (hp1 ‹_›)) (rMm 1 s _) *
              cP i₀ m (rM m t ht) (rMm m t ht) := by
          have hm1 := cPm i₀ 1 m (rM 1 s (hp1 ‹_›)) (rM m t ht)
            (rMm 1 s _) (rMm m t ht)
          have hidx : 1 + m = m + 1 := Nat.add_comm 1 m
          exact (show cP i₀ (m + 1) (rM (m + 1) (s * t) hstm) _ =
            cP i₀ (1 + m) (rM 1 s _ * rM m t ht) _ by
              dsimp only [cP]; congr 2
              apply hVIn; rw [ hVMk, hVMk, hst]
              congr 1; exact Subtype.ext (by rw [hidx])).trans hm1
        simp only [smul_eq_mul]; rw [hcp]
        exact Polynomial.natDegree_mul_le.trans (by have := hgen s hs; have := ih t ht; omega)
      · intro x hx y hy ihx ihy
        have hx' : x ∈ jI ^ (m + 1) := pow_succ' jI m ▸ hx
        have hy' : y ∈ jI ^ (m + 1) := pow_succ' jI m ▸ hy
        have hadd : rM (m + 1) (x + y) (Submodule.add_mem _ hx' hy') =
            rM (m + 1) x hx' + rM (m + 1) y hy' :=
          Subtype.ext (map_add (Polynomial.monomial (m + 1)) x y)
        have hcp_add : cP i₀ (m + 1) (rM (m + 1) (x + y) (Submodule.add_mem _ hx' hy'))
            (rMm _ _ _) =
            cP i₀ (m + 1) (rM (m + 1) x hx') (rMm _ _ _) +
            cP i₀ (m + 1) (rM (m + 1) y hy') (rMm _ _ _) := by
          have h1 := cPa i₀ (m + 1) (rM (m + 1) x hx') (rM (m + 1) y hy')
            (rMm _ _ _) (rMm _ _ _)
          have hmk : HomogeneousLocalization.Away.mk rP (gHm i₀) (m + 1)
              (rM (m + 1) (x + y) (Submodule.add_mem _ hx' hy'))
              (by simpa using rMm (m + 1) (x + y) (Submodule.add_mem _ hx' hy')) =
              HomogeneousLocalization.Away.mk rP (gHm i₀) (m + 1)
              (rM (m + 1) x hx' + rM (m + 1) y hy')
              (by simpa using (rP (m + 1)).add_mem (rMm _ x hx') (rMm _ y hy')) := by
            apply hVIn
            rw [hVMk, hVMk, hadd]
          exact (congrArg (fun z => eC0 ((cS i₀).toPoly z)) hmk).trans h1
        rw [hcp_add]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le ihx ihy)
  intro a ⟨r, hr⟩
  have hrm : r ∈ jI ^ n := by
    have hc := cmo a n
    rwa [hr, cMo, if_pos rfl] at hc
  have ha_eq : a = rM n r hrm := Subtype.ext hr
  subst ha_eq
  exact hjpow r hrm
lemma p1H4 (n : ℕ) (f g : Polynomial ℂ) :
    p1H 0 n (f + g) = p1H 0 n f + p1H 0 n g := by
  have h1 := p1H2 0 n (f + g)
  have h2 := (p1P n).add_mem (p1H2 0 n f) (p1H2 0 n g)
  dsimp only [p1H]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, map_add, add_mul, add_mul]
lemma p1H3 (n : ℕ) : p1H 0 n 0 = 0 := by
  dsimp only [p1H]; simp
lemma p1H5 : p1H 0 0 1 = 1 := by
  rw [← p1H1 0 ((show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ)), map_one]
lemma p1H6 (n m : ℕ) (f g : Polynomial ℂ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ m) :
    p1H 0 (n + m) (f * g) = p1H 0 n f * p1H 0 m g := by
  have hprod : p1H 0 n f * p1H 0 m g ∈ p1P (n + m) :=
    SetLike.mul_mem_graded (p1H2 0 n f) (p1H2 0 m g)
  rw [← p1H1 0 hprod, map_mul, p1E4 0 n f hf, p1E4 0 m g hg]
def cAC (i₀ : Fin 7) (n : ℕ) : ↥(rP n) →+ P21 where
  toFun a := p1H 0 n (cP i₀ n a.1 a.2)
  map_zero' := (congrArg (p1H 0 n) (cPz i₀ n)).trans (p1H3 n)
  map_add' a b := (congrArg (p1H 0 n) (cPa i₀ n a.1 b.1 a.2 b.2)).trans
    (p1H4 n _ _)
def cS7 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) :
    (DirectSum ℕ (fun n => ↥(rP n))) →+* P21 :=
  DirectSum.toSemiring (cAC i₀)
      (by
        change p1H 0 0 (cP i₀ 0 (rBE 1).1 _) = 1
        rw [cPp i₀ hi₀ 1, map_one, map_one, p1H5])
      (fun {n m} a b => by
        change p1H 0 (n + m) (cP i₀ (n + m) (a.1 * b.1) _) = _
        rw [cPm i₀ n m a.1 b.1 a.2 b.2, p1H6 n m _ _
          (cPn i₀ hi₀ n a.1 a.2)
          (cPn i₀ hi₀ m b.1 b.2)]; rfl)
def cGH (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) : rP →+*ᵍ p1P :=
  { toRingHom := (cS7 i₀ hi₀).comp rD.toRingHom
    map_mem := fun {n a} ha => by
      have hd : rD a = DirectSum.of (fun k => ↥(rP k)) n ⟨a, ha⟩ := by
        have h1 : (DirectSum.decompose rP a : DirectSum ℕ (fun k => ↥(rP k))) =
            DirectSum.of (fun k => ↥(rP k)) n ⟨a, ha⟩ :=
          DirectSum.decompose_of_mem rP ha
        exact h1
      change cS7 i₀ hi₀ (rD a) ∈ p1P n
      dsimp only [cS7]
      rw [hd, DirectSum.toSemiring_of]
      exact p1H2 0 n _ }
lemma cGH5 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4)
    {n : ℕ} (a : RA1) (ha : a ∈ rP n) :
    cGH i₀ hi₀ a = p1H 0 n (cP i₀ n a ha) := by
  have hd : rD a = DirectSum.of (fun k => ↥(rP k)) n ⟨a, ha⟩ := DirectSum.decompose_of_mem rP ha
  change cS7 i₀ hi₀ (rD a) = _
  rw [hd]; exact DirectSum.toSemiring_of (cAC i₀) _ _ n ⟨a, ha⟩
lemma cGH4 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) (r : RB1) :
    cGH i₀ hi₀ (rBE r).1 = MvPolynomial.C (eOR r) := by
  rw [cGH5 i₀ hi₀ _ (rBE r).2, cPp i₀ hi₀ r]
  have hm : (MvPolynomial.C (eOR r) : P21) ∈ p1P 0 := isHomogeneous_C (Fin 2) (eOR r)
  rw [← p1H1 0 hm, p1E3]
lemma cGH1 (j : Fin 7) :
    cGH 2 (Or.inl rfl) (genH j) =
      (![0, 0, MvPolynomial.X 0, MvPolynomial.X 1, 0, 0, 0] : Fin 7 → P21) j := by
  rw [cGH5 2 (Or.inl rfl) (genH j) (gHm j), cPg, eC02]
  have hX0 : p1H 0 1 1 = MvPolynomial.X 0 := by
    rw [← p1H1 0 (p1X 0), p1E1]
  have hX1 : p1H 0 1 Polynomial.X = MvPolynomial.X 1 := by
    rw [← p1H1 0 (p1X 1)]
    exact congrArg (p1H 0 1) (p1E2 0).symm
  fin_cases j <;> simp [p1H3, hX0, hX1]
lemma cGH2 (j : Fin 7) :
    cGH 4 (Or.inr rfl) (genH j) =
      (![0, 0, 0, MvPolynomial.X 1, MvPolynomial.X 0, 0, 0] : Fin 7 → P21) j := by
  rw [cGH5 4 (Or.inr rfl) (genH j) (gHm j), cPg, eC03]
  have hX0 : p1H 0 1 1 = MvPolynomial.X 0 := by
    rw [← p1H1 0 (p1X 0), p1E1]
  have hX1 : p1H 0 1 Polynomial.X = MvPolynomial.X 1 := by
    rw [← p1H1 0 (p1X 1)]
    exact congrArg (p1H 0 1) (p1E2 0).symm
  fin_cases j <;> simp [p1H3, hX0, hX1]
lemma cGH3 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4) :
    irrelevant p1P ≤
      (irrelevant rP).map (cGH i₀ hi₀) := by
  have hX0_mem : (MvPolynomial.X 0 : P21) ∈
      Ideal.map (cGH i₀ hi₀).toRingHom (irrelevant rP).toIdeal := by
    have hgi : genH i₀ ∈ irrelevant rP :=
      HomogeneousIdeal.mem_irrelevant_of_mem rP Nat.zero_lt_one (gHm i₀)
    have hmap : cGH i₀ hi₀ (genH i₀) = MvPolynomial.X 0 := by
      rcases hi₀ with rfl | rfl
      · simpa using cGH1 2
      · simpa using cGH2 4
    rw [← hmap]; exact Ideal.mem_map_of_mem (cGH i₀ hi₀).toRingHom hgi
  have hX1_mem : (MvPolynomial.X 1 : P21) ∈
      Ideal.map (cGH i₀ hi₀).toRingHom (irrelevant rP).toIdeal := by
    have hg3 : genH 3 ∈ irrelevant rP :=
      HomogeneousIdeal.mem_irrelevant_of_mem rP Nat.zero_lt_one (gHm 3)
    have hmap : cGH i₀ hi₀ (genH 3) = MvPolynomial.X 1 := by
      rcases hi₀ with rfl | rfl
      · simpa using cGH1 3
      · simpa using cGH2 3
    rw [← hmap]; exact Ideal.mem_map_of_mem (cGH i₀ hi₀).toRingHom hg3
  intro p hp
  let J := ((irrelevant rP).map (cGH i₀ hi₀)).toIdeal
  change p ∈ J
  rw [p.as_sum]
  refine J.sum_mem fun e _ => ?_
  by_cases he0 : e = 0
  · subst he0
    have h0 : (DirectSum.decompose p1P p 0).1 = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff p1P p).mp hp
    have hpr : (DirectSum.decompose p1P p 0).1 = MvPolynomial.C (p.coeff 0) :=
      (MvPolynomial.decomposition.decompose'_apply p 0).trans
        (MvPolynomial.homogeneousComponent_zero p)
    have hc0 : p.coeff 0 = 0 :=
      MvPolynomial.C_injective (Fin 2) ℂ (hpr.symm.trans (h0.trans (map_zero _).symm))
    simp [hc0]
  · have hne : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact he0 (Finsupp.ext fun k => by fin_cases k; exact hall.1; exact hall.2)
    rw [MvPolynomial.monomial_eq, Finsupp.prod, Finset.prod_subset (Finset.subset_univ e.support)
        (fun k _ hk => by rw [Finsupp.notMem_support_iff.mp hk, pow_zero]),
      Fin.prod_univ_two]
    rcases hne with h0 | h1
    · exact J.mul_mem_left _ (J.mul_mem_right _ (J.pow_mem_of_mem hX0_mem _ (Nat.pos_of_ne_zero
        h0)))
    · exact J.mul_mem_left _ (J.mul_mem_left _ (J.pow_mem_of_mem hX1_mem _ (Nat.pos_of_ne_zero h1)))
def iCM : P1S ⟶ YS := Proj.map (cGH 2 (Or.inl rfl)) (cGH3 2 (Or.inl rfl))
def iDM : P1S ⟶ YS := Proj.map (cGH 4 (Or.inr rfl)) (cGH3 4 (Or.inr rfl))
lemma p1C5 (ψ : rP →+*ᵍ p1P)
    (hf_irr : irrelevant p1P ≤ (irrelevant rP).map ψ)
    (hψ0 : ∀ c : ℂ, ψ (rBE (algebraMap ℂ RB1 c)).1 = MvPolynomial.C c)
    (j : Fin 2) (s : Fin 7) (hjs : ψ (genH s) = MvPolynomial.X j)
    (ev : P31 →+* Polynomial ℂ)
    (hev_C : ∀ c : ℂ, ev (MvPolynomial.C c) = Polynomial.C c)
    (hev_X : ∀ k : Fin 3,
      p1T3 j (awayMap p1P (x := MvPolynomial.X j)
        (show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ)
        (by rw [mul_one]; exact hjs.symm)
        (HomogeneousLocalization.Away.map ψ (genH s) ((cS s).vars k))) =
      ev (MvPolynomial.X k)) :
    p1C j ≫ Proj.map ψ hf_irr =
      Spec.map (ofHom ev) ≫ chartι s := by
  have h1 := Proj.awayι_comp_map (f := ψ) (hf := hf_irr)
    Nat.zero_lt_one (genH s) (gHm s)
  let am : HomogeneousLocalization.Away p1P (ψ (genH s)) →+*
      HomogeneousLocalization.Away p1P (MvPolynomial.X j) :=
    awayMap p1P ((show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ))
      (by rw [mul_one]; exact hjs.symm)
  have ham_ι : Spec.map (ofHom am) ≫ awayι p1P (ψ (genH s)) (ψ.map_mem (gHm s)) Nat.zero_lt_one =
      awayι p1P (MvPolynomial.X j) (p1X j) Nat.zero_lt_one := by
    have hsp := Proj.SpecMap_awayMap_awayι p1P (ψ.map_mem (gHm s)) Nat.zero_lt_one
      ((show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ)) (x := MvPolynomial.X j) (by
        rw [mul_one]; exact hjs.symm)
    exact hsp
  dsimp only [p1C, p1C8]
  rw [cAs, ← ham_ι, cAs, h1, ← cAs, ← cAs]
  have hiso : chartι s = Spec.map (ofHom (cS s).toPoly) ≫
      awayι rP (genH s) (gHm s) Nat.zero_lt_one := rfl
  have hinv : awayι rP (genH s) (gHm s) Nat.zero_lt_one = Spec.map (ofHom (cS s).fromPoly) ≫
        (Spec.map (ofHom (cS s).toPoly) ≫
          awayι rP (genH s) (gHm s) Nat.zero_lt_one) := by
    rw [← cAs, ← sMC, ← oHC]
    have hfp : (cS s).fromPoly.comp (cS s).toPoly = RingHom.id _ :=
      RingHom.ext fun p => (cS s).ringEquiv.symm_apply_apply p
    rw [hfp, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  have hcomp_eq : Spec.map (ofHom (p1T3 j)) ≫ Spec.map (ofHom am) ≫
      Spec.map (ofHom (HomogeneousLocalization.Away.map ψ (genH s))) ≫
      Spec.map (ofHom (cS s).fromPoly) =
      Spec.map (ofHom ev) := by
    rw [← sMC, ← sMC, ← sMC, ← oHC, ← oHC, ← oHC]
    refine congrArg Spec.map (congrArg ofHom ?_)
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext; intro c
      simp only [rAp, hev_C]
      have hfc : (cS s).fromPoly (MvPolynomial.C c) =
          aZ s (algebraMap ℂ RB1 c) := by
        rw [← (cS s).phi_alg c]; exact (cS s).fromPoly_phi _
      rw [hfc]
      have haw : am (HomogeneousLocalization.Away.map ψ (genH s)
          (aZ s (algebraMap ℂ RB1 c))) =
          HomogeneousLocalization.Away.mk p1P (p1X j) 0 (MvPolynomial.C c)
            (by rw [zero_smul]; exact isHomogeneous_C (Fin 2) c) := by
        have hz : aZ s (algebraMap ℂ RB1 c) = HomogeneousLocalization.Away.mk rP (gHm s) 0
              (rBE (algebraMap ℂ RB1 c)).1
              (by simp only [zero_smul]; exact (rBE (algebraMap ℂ RB1 c)).2) := by
          apply hVIn; rw [vaZ, hVMk]; rfl
        rw [hz, hAMk]
        dsimp only [am]
        rw [hAwM]; apply hVIn; rw [hVMk, hVMk,
          show ψ (rBE (algebraMap ℂ RB1 c)).1 = MvPolynomial.C c by
            exact hψ0 c,
          one_pow, mul_one]
      rw [haw, p1T2 j 0, p1E3 j c]
    · intro k
      simp only [rAp]
      have hfk : (cS s).fromPoly (MvPolynomial.X k) = (cS s).vars k := by
        dsimp only [ChartSpec.fromPoly]; exact e2X _ _ k
      rw [hfk]
      exact hev_X k
  have hlhs : ((Spec.map (ofHom (p1T3 j)) ≫ Spec.map (ofHom am)) ≫
      Spec.map (ofHom (HomogeneousLocalization.Away.map ψ (genH s)))) ≫
      awayι rP (genH s) (gHm s) Nat.zero_lt_one =
      (Spec.map (ofHom (p1T3 j)) ≫ Spec.map (ofHom am) ≫
        Spec.map (ofHom (HomogeneousLocalization.Away.map ψ (genH s))) ≫
        Spec.map (ofHom (cS s).fromPoly)) ≫ chartι s := by
    rw [hinv, ← hiso]; simp only [cAs]; rfl
  exact hlhs.trans (congrArg (· ≫ chartι s) hcomp_eq)
lemma tPa1 (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4)
    (j : Fin 2) (s : Fin 7) (hjs : cGH i₀ hi₀ (genH s) = MvPolynomial.X j)
    (r : RB1) :
    p1T3 j (awayMap p1P ((show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ))
      (by rw [mul_one]; exact hjs.symm)
      (HomogeneousLocalization.Away.map (cGH i₀ hi₀) (genH s) (aZ s r))) =
    Polynomial.C (eOR r) := by
  have hz : aZ s r = HomogeneousLocalization.Away.mk rP (gHm s) 0
        (rBE r).1 (by simpa only [zero_smul] using (rBE r).2) := by
    apply hVIn; rw [vaZ, hVMk]; rfl
  rw [hz, hAMk, hAwM,
    show HomogeneousLocalization.Away.mk p1P (p1X j) 0 _ _ =
      HomogeneousLocalization.Away.mk p1P (p1X j) 0
        (MvPolynomial.C (eOR r)) (by rw [zero_smul]; exact isHomogeneous_C (Fin 2) (eOR r)) by
      apply hVIn; rw [ hVMk, hVMk, cGH4 i₀ hi₀ r, one_pow, mul_one]]
  exact (p1T2 j 0 _ _).trans (p1E3 j _)
lemma tPa (i₀ : Fin 7) (hi₀ : i₀ = 2 ∨ i₀ = 4)
    (j : Fin 2) (s t : Fin 7) (hjs : cGH i₀ hi₀ (genH s) = MvPolynomial.X j) :
    p1T3 j (awayMap p1P ((show (1 : P21) ∈ p1P 0 from isHomogeneous_one (Fin 2) ℂ))
      (by rw [mul_one]; exact hjs.symm)
      (HomogeneousLocalization.Away.map (cGH i₀ hi₀) (genH s) (aR s t))) =
    p1E j (cGH i₀ hi₀ (genH t)) := by
  dsimp only [aR]
  rw [hAMk, hAwM,
    show HomogeneousLocalization.Away.mk p1P (p1X j) 1 _ _ =
      HomogeneousLocalization.Away.mk p1P (p1X j) 1
        (cGH i₀ hi₀ (genH t))
        ((cGH i₀ hi₀).map_mem (gHm t)) by
      apply hVIn; rw [ hVMk, hVMk, one_pow, mul_one]]
  exact p1T2 j 1 _ _
lemma p1C9 : p1C 0 ≫ iCM = Spec.map (ofHom eC0) ≫ chartι 2 :=
  p1C5 (cGH 2 (Or.inl rfl)) (cGH3 2 (Or.inl rfl))
    (fun c => by rw [cGH4, AlgHom.commutes]; rfl) 0 2 (by simpa using cGH1 2) eC0
    (fun c => by simp [eC0])
    (fun k => by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        cS, cS2, cv0, cv1, Matrix.cons_val,
        tPa, cGH1, eC0, e2X, map_zero]
      exact p1E2 0)
lemma p1C10 : p1C 1 ≫ iCM = Spec.map (ofHom eC3) ≫ chartι 3 :=
  p1C5 (cGH 2 (Or.inl rfl)) (cGH3 2 (Or.inl rfl))
    (fun c => by rw [cGH4, AlgHom.commutes]; rfl) 1 3 (by simpa using cGH1 3) eC3
    (fun c => by simp [eC3])
    (fun k => by
      fin_cases k
      · change _ = eC3 (MvPolynomial.X 0)
        exact (tPa1 2 (Or.inl rfl) 1 3 (by simpa using cGH1 3) rZ).trans (by
          rw [rZ, eOR1, map_zero]; simp [eC3])
      · change _ = eC3 (MvPolynomial.X 1)
        exact (tPa 2 (Or.inl rfl) 1 3 2 (by simpa using cGH1 3)).trans
          (by rw [cGH1]; simpa [eC3] using p1E2 1)
      · simp only [Fin.reduceFinMk, Fin.isValue, cS, cS3, Matrix.cons_val,
          tPa, cGH1, eC3, e2X, map_zero])
lemma p1C11 : p1C 0 ≫ iDM = Spec.map (ofHom eC0) ≫ chartι 4 :=
  p1C5 (cGH 4 (Or.inr rfl)) (cGH3 4 (Or.inr rfl))
    (fun c => by rw [cGH4, AlgHom.commutes]; rfl) 0 4 (by simpa using cGH2 4) eC0
    (fun c => by simp [eC0])
    (fun k => by
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        cS, cS4, cv0, cv1, Matrix.cons_val,
        tPa, cGH2, eC0, e2X, map_zero]
      exact p1E2 0)
lemma p1C12 : p1C 1 ≫ iDM = Spec.map (ofHom eC31) ≫ chartι 3 :=
  p1C5 (cGH 4 (Or.inr rfl)) (cGH3 4 (Or.inr rfl))
    (fun c => by rw [cGH4, AlgHom.commutes]; rfl) 1 3 (by simpa using cGH2 3) eC31
    (fun c => by simp [eC31])
    (fun k => by
      fin_cases k
      · change _ = eC31 (MvPolynomial.X 0)
        exact (tPa1 4 (Or.inr rfl) 1 3 (by simpa using cGH2 3) rZ).trans (by
          rw [rZ, eOR1, map_zero]; simp [eC31])
      · change _ = eC31 (MvPolynomial.X 1)
        exact (tPa 4 (Or.inr rfl) 1 3 2 (by simpa using cGH2 3)).trans
          (by rw [cGH2]; simp [eC31])
      · simp only [Fin.reduceFinMk, Fin.isValue, cS, cS3, Matrix.cons_val, tPa, cGH2, eC31, e2X]
        exact p1E2 1)
lemma iCI (g : P1S ⟶ YS) (j : Fin 2) (s : Fin 7)
    (hpre : g ⁻¹ᵁ Proj.basicOpen rP (genH s) = Proj.basicOpen p1P (MvPolynomial.X j))
    (ev : P31 →+* Polynomial ℂ) (hsurj : Function.Surjective ev)
    (hcomm : p1C j ≫ g = Spec.map (ofHom ev) ≫ chartι s) :
    IsClosedImmersion (g ∣_ Proj.basicOpen rP (genH s)) := by
  let Us : YS.Opens := Proj.basicOpen rP (genH s)
  let Vj : P1S.Opens := g ⁻¹ᵁ Us
  let pS : Spec (.of (Polynomial ℂ)) ⟶ (Vj : Scheme.{0}) := IsOpenImmersion.lift Vj.ι (p1C j)
      (by
        rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, p1C1 j]
        exact le_of_eq (congrArg (fun U : P1S.Opens => (U : Set P1S)) hpre.symm))
  have _ : IsIso pS := (isIso_iff_isOpenImmersion_and_epi_base pS).mpr
    ⟨inferInstance, (TopCat.epi_iff_surjective pS.base).mpr fun ⟨y, hy⟩ => by
      have hy' : y ∈ (p1C j).opensRange := by rw [p1C1 j, ← hpre]; exact hy
      rcases hy' with ⟨q, hq⟩
      exact ⟨q, Subtype.ext (show (pS ≫ Vj.ι).base q =
          y by rw [IsOpenImmersion.lift_fac]; exact hq)⟩⟩
  let pT : Spec (.of P31) ⟶ (Us : Scheme.{0}) := IsOpenImmersion.lift Us.ι (chartι s)
      (by rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, chartι_opensRange s])
  have _ : IsIso pT := (isIso_iff_isOpenImmersion_and_epi_base pT).mpr
    ⟨inferInstance, (TopCat.epi_iff_surjective pT.base).mpr fun ⟨y, hy⟩ => by
      have hy' : y ∈ (chartι s).opensRange := by rw [chartι_opensRange s]; exact hy
      rcases hy' with ⟨q, hq⟩
      exact ⟨q, Subtype.ext (show (pT ≫ Us.ι).base q =
          y by rw [IsOpenImmersion.lift_fac]; exact hq)⟩⟩
  have hsq : pS ≫ (g ∣_ Us) = Spec.map (ofHom ev) ≫ pT := (cancel_mono Us.ι).mp (by
      rw [cAs, cAs, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
        IsOpenImmersion.lift_fac, hcomm])
  have heq : (g ∣_ Us) = inv pS ≫ Spec.map (ofHom ev) ≫ pT := by
    rw [← hsq, IsIso.inv_hom_id_assoc]
  have _ : IsClosedImmersion (Spec.map (ofHom ev)) :=
    IsClosedImmersion.spec_of_surjective (ofHom ev) hsurj
  rw [heq]
  have _ : IsClosedImmersion (Spec.map (ofHom ev) ≫ pT) := IsClosedImmersion.comp _ _
  exact IsClosedImmersion.comp _ _
lemma eso (ev : P31 →+* Polynomial ℂ) (a : Fin 3)
    (hC : ∀ c : ℂ, ev (MvPolynomial.C c) = Polynomial.C c)
    (hX : ev (MvPolynomial.X a) = Polynomial.X) : Function.Surjective ev := fun f =>
  ⟨Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X a) f, by
    have hh : ev.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X a)) =
        RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · ext c; simp [hC]
      · simp [hX]
    exact RingHom.congr_fun hh f⟩
lemma iCI1 : IsClosedImmersion iCM := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ iSc).mpr ?_
  intro s
  have hpre : iCM ⁻¹ᵁ Proj.basicOpen rP (genH s) =
      Proj.basicOpen p1P (cGH 2 (Or.inl rfl) (genH s)) := rfl
  have hempty : ∀ h0 : cGH 2 (Or.inl rfl) (genH s) = 0,
      IsClosedImmersion (iCM ∣_ Proj.basicOpen rP (genH s)) := fun h0 => by
    have _ : IsEmpty ((iCM ⁻¹ᵁ Proj.basicOpen rP (genH s) : P1S.Opens) : Scheme.{0}) :=
      ⟨fun ⟨y, hy⟩ => by
        rw [hpre, h0] at hy
        exact hy y.asHomogeneousIdeal.toIdeal.zero_mem⟩
    infer_instance
  fin_cases s
  · exact hempty (by simpa using cGH1 0)
  · exact hempty (by simpa using cGH1 1)
  · exact iCI iCM 0 2
      (hpre.trans (congrArg (Proj.basicOpen p1P) (by simpa using cGH1 2))) eC0
      (eso eC0 0 (fun c => by simp [eC0]) (by simp [eC0])) p1C9
  · exact iCI iCM 1 3
      (hpre.trans (congrArg (Proj.basicOpen p1P) (by simpa using cGH1 3))) eC3
      (eso eC3 1 (fun c => by simp [eC3]) (by simp [eC3])) p1C10
  · exact hempty (by simpa using cGH1 4)
  · exact hempty (by simpa using cGH1 5)
  · exact hempty (by simpa using cGH1 6)
lemma iCI2 : IsClosedImmersion iDM := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ iSc).mpr ?_
  intro s
  have hpre : iDM ⁻¹ᵁ Proj.basicOpen rP (genH s) =
      Proj.basicOpen p1P (cGH 4 (Or.inr rfl) (genH s)) := rfl
  have hempty : ∀ h0 : cGH 4 (Or.inr rfl) (genH s) = 0,
      IsClosedImmersion (iDM ∣_ Proj.basicOpen rP (genH s)) := fun h0 => by
    have _ : IsEmpty ((iDM ⁻¹ᵁ Proj.basicOpen rP (genH s) : P1S.Opens) : Scheme.{0}) :=
      ⟨fun ⟨y, hy⟩ => by
        rw [hpre, h0] at hy
        exact hy y.asHomogeneousIdeal.toIdeal.zero_mem⟩
    infer_instance
  fin_cases s
  · exact hempty (by simpa using cGH2 0)
  · exact hempty (by simpa using cGH2 1)
  · exact hempty (by simpa using cGH2 2)
  · exact iCI iDM 1 3
      (hpre.trans (congrArg (Proj.basicOpen p1P) (by simpa using cGH2 3))) eC31
      (eso eC31 2 (fun c => by simp [eC31]) (by simp [eC31])) p1C12
  · exact iCI iDM 0 4
      (hpre.trans (congrArg (Proj.basicOpen p1P) (by simpa using cGH2 4))) eC0
      (eso eC0 0 (fun c => by simp [eC0]) (by simp [eC0])) p1C11
  · exact hempty (by simpa using cGH2 5)
  · exact hempty (by simpa using cGH2 6)
lemma p1h {Z : Scheme.{0}} {g₁ g₂ : P1S ⟶ Z}
    (h0 : p1C 0 ≫ g₁ = p1C 0 ≫ g₂) (h1 : p1C 1 ≫ g₁ = p1C 1 ≫ g₂) :
    g₁ = g₂ := by
  let cov : Scheme.OpenCover.{0} P1S :=
    { I₀ := Fin 2
      X := fun _ => Spec (.of (Polynomial ℂ))
      f := p1C
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y => ?_, inferInstance⟩
        rcases p1C7 y with hy0 | hy1
        · rw [← p1C1 0] at hy0; rcases hy0 with ⟨q, hq⟩; exact ⟨0, q, hq⟩
        · rw [← p1C1 1] at hy1; rcases hy1 with ⟨q, hq⟩; exact ⟨1, q, hq⟩ }
  exact cov.hom_ext _ _ fun j => by fin_cases j; exact h0; exact h1
lemma iCM1 :
    iCM ≫ fMor = p1T ≫ Spec.map (ofHom eOR.toRingHom) := by
  refine p1h ?_ ?_
  · rw [← cAs, p1C9, cAs, chartι_comp_fMor, ← cAs, p1C4, ← sMC, ← sMC, ← oHC, ← oHC]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (eC01 2 (Or.inl rfl))))
  · rw [← cAs, p1C10, cAs, chartι_comp_fMor, ← cAs, p1C4, ← sMC, ← sMC, ← oHC, ← oHC]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
      (rBr (eC3.comp (cS 3).phi)
        (Polynomial.C.comp eOR.toRingHom)
        (fun c => by simp [(cS 3).phi_alg, eC3, AlgHom.commutes])
        ?_ ?_ ?_ ?_)))
    all_goals (
      dsimp only [RingHom.comp_apply, cS, cS3]; simp only [mRH2, mRH3, mRH1, mRH]
      simp [eC3, eOR, rU, rV, rZ, rW, mkR])
lemma iDM1 :
    iDM ≫ fMor = p1T ≫ Spec.map (ofHom eOR.toRingHom) := by
  refine p1h ?_ ?_
  · rw [← cAs, p1C11, cAs, chartι_comp_fMor, ← cAs, p1C4, ← sMC, ← sMC, ← oHC, ← oHC]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (eC01 4 (Or.inr rfl))))
  · rw [← cAs, p1C12, cAs, chartι_comp_fMor, ← cAs, p1C4, ← sMC, ← sMC, ← oHC, ← oHC]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext
      (rBr (eC31.comp (cS 3).phi)
        (Polynomial.C.comp eOR.toRingHom)
        (fun c => by simp [(cS 3).phi_alg, eC31, AlgHom.commutes])
        ?_ ?_ ?_ ?_)))
    all_goals (
      dsimp only [RingHom.comp_apply, cS, cS3]; simp only [mRH2, mRH3, mRH1, mRH]
      simp [eC31, eOR, rU, rV, rZ, rW, mkR])
lemma icp :
    Spec.map (ofHom eOR.toRingHom) ≫ pXM = 𝟙 (Spec (.of ℂ)) := by
  dsimp only [pXM]
  rw [← sMC, ← oHC]
  have hid : eOR.toRingHom.comp (algebraMap ℂ RB1) = RingHom.id ℂ := RingHom.ext eOR.commutes
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]
lemma iSC : IsSmoothClosedCurve pYM iCM := ⟨iCI1, p1i, by
    have h : iCM ≫ pYM = p1T := by
      dsimp only [pYM]; rw [← cAs, iCM1, cAs, icp, Category.comp_id]
    rw [h]; exact p1s⟩
lemma iSC1 : IsSmoothClosedCurve pYM iDM := ⟨iCI2, p1i, by
    have h : iDM ≫ pYM = p1T := by
      dsimp only [pYM]; rw [← cAs, iDM1, cAs, icp, Category.comp_id]
    rw [h]; exact p1s⟩
lemma rse (ev : P31 →+* Polynomial ℂ) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hC : ∀ z : ℂ, ev (MvPolynomial.C z) = Polynomial.C z)
    (ha : ev (MvPolynomial.X a) = Polynomial.X)
    (hb : ev (MvPolynomial.X b) = 0) (hc : ev (MvPolynomial.X c) = 0) :
    Set.range (Spec.map (ofHom ev)).base =
      {q : PrimeSpectrum P31 | MvPolynomial.X b ∈ q.asIdeal ∧ MvPolynomial.X c ∈ q.asIdeal} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨show ev (MvPolynomial.X b) ∈ p.asIdeal by rw [hb]; exact p.asIdeal.zero_mem,
           show ev (MvPolynomial.X c) ∈ p.asIdeal by rw [hc]; exact p.asIdeal.zero_mem⟩
  · rintro ⟨hqb, hqc⟩
    let sec : Polynomial ℂ →+* P31 := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X a)
    have hcomp : ∀ f : P31, f - sec (ev f) ∈ q.asIdeal := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C z => simp [sec, hC]
      | add u v hu hv =>
        have := q.asIdeal.add_mem hu hv
        simpa only [map_add, add_sub_add_comm] using this
      | mul_X u k hu =>
        have hcov : k = a ∨ k = b ∨ k = c := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;>
            first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
              exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        rcases hcov with rfl | rfl | rfl
        · simp only [map_mul, ha, sec, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          have : u * MvPolynomial.X k - sec (ev u) * MvPolynomial.X k =
              (u - sec (ev u)) * MvPolynomial.X k := (sub_mul _ _ _).symm
          exact this.symm ▸ q.asIdeal.mul_mem_right _ hu
        · simp only [map_mul, hb, mul_zero, map_zero, sub_zero]
          exact q.asIdeal.mul_mem_left _ hqb
        · simp only [map_mul, hc, mul_zero, map_zero, sub_zero]
          exact q.asIdeal.mul_mem_left _ hqc
    have _ : q.asIdeal.IsPrime := q.isPrime
    let p : PrimeSpectrum (Polynomial ℂ) := ⟨Ideal.comap sec q.asIdeal, q.isPrime.comap sec⟩
    refine ⟨p, PrimeSpectrum.ext (Ideal.ext fun f => ?_)⟩
    change sec (ev f) ∈ q.asIdeal ↔ f ∈ q.asIdeal
    exact ⟨fun hs => by simpa using q.asIdeal.add_mem (hcomp f) hs,
      fun hf => by simpa using q.asIdeal.sub_mem hf (hcomp f)⟩
lemma riC :
    Set.range iCM.base =
      (chartι 2).base '' {q | MvPolynomial.X 1 ∈ q.asIdeal ∧ MvPolynomial.X 2 ∈ q.asIdeal} ∪
      (chartι 3).base '' {q | MvPolynomial.X 0 ∈ q.asIdeal ∧ MvPolynomial.X 2 ∈ q.asIdeal} := by
  have hr0 := rse eC0 0 1 2 (by omega) (by omega) (by omega)
    (fun z => by simp [eC0]) (by simp [eC0]) (by simp [eC0]) (by simp [eC0])
  have hr1 := rse eC3 1 0 2 (by omega) (by omega) (by omega)
    (fun z => by simp [eC3]) (by simp [eC3]) (by simp [eC3]) (by simp [eC3])
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    rcases p1C7 w with h0 | h1
    · rw [← p1C1 0] at h0; rcases h0 with ⟨p, rfl⟩
      refine Or.inl ?_
      have heq : iCM.base ((p1C 0).base p) =
          (chartι 2).base ((Spec.map (ofHom eC0)).base p) :=
        congrArg (fun φ => φ.base p) p1C9
      rw [heq]; refine ⟨_, ?_, rfl⟩; exact (Set.ext_iff.mp hr0 _).mp ⟨p, rfl⟩
    · rw [← p1C1 1] at h1; rcases h1 with ⟨p, rfl⟩
      refine Or.inr ?_
      have heq : iCM.base ((p1C 1).base p) =
          (chartι 3).base ((Spec.map (ofHom eC3)).base p) :=
        congrArg (fun φ => φ.base p) p1C10
      rw [heq]; refine ⟨_, ?_, rfl⟩; exact (Set.ext_iff.mp hr1 _).mp ⟨p, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨p, rfl⟩ := (Set.ext_iff.mp hr0 q).mpr hq
      exact ⟨(p1C 0).base p, congrArg (fun φ => φ.base p) p1C9⟩
    · obtain ⟨p, rfl⟩ := (Set.ext_iff.mp hr1 q).mpr hq
      exact ⟨(p1C 1).base p, congrArg (fun φ => φ.base p) p1C10⟩
lemma riD :
    Set.range iDM.base =
      (chartι 4).base '' {q | MvPolynomial.X 1 ∈ q.asIdeal ∧ MvPolynomial.X 2 ∈ q.asIdeal} ∪
      (chartι 3).base '' {q | MvPolynomial.X 0 ∈ q.asIdeal ∧ MvPolynomial.X 1 ∈ q.asIdeal} := by
  have hr0 := rse eC0 0 1 2 (by omega) (by omega) (by omega)
    (fun z => by simp [eC0]) (by simp [eC0]) (by simp [eC0]) (by simp [eC0])
  have hr1 := rse eC31 2 0 1 (by omega) (by omega) (by omega)
    (fun z => by simp [eC31]) (by simp [eC31]) (by simp [eC31]) (by simp [eC31])
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    rcases p1C7 w with h0 | h1
    · rw [← p1C1 0] at h0; rcases h0 with ⟨p, rfl⟩
      refine Or.inl ?_
      have heq : iDM.base ((p1C 0).base p) =
          (chartι 4).base ((Spec.map (ofHom eC0)).base p) :=
        congrArg (fun φ => φ.base p) p1C11
      rw [heq]; refine ⟨_, ?_, rfl⟩; exact (Set.ext_iff.mp hr0 _).mp ⟨p, rfl⟩
    · rw [← p1C1 1] at h1; rcases h1 with ⟨p, rfl⟩
      refine Or.inr ?_
      have heq : iDM.base ((p1C 1).base p) =
          (chartι 3).base ((Spec.map (ofHom eC31)).base p) :=
        congrArg (fun φ => φ.base p) p1C12
      rw [heq]; refine ⟨_, ?_, rfl⟩; exact (Set.ext_iff.mp hr1 _).mp ⟨p, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨p, rfl⟩ := (Set.ext_iff.mp hr0 q).mpr hq
      exact ⟨(p1C 0).base p, congrArg (fun φ => φ.base p) p1C11⟩
    · obtain ⟨p, rfl⟩ := (Set.ext_iff.mp hr1 q).mpr hq
      exact ⟨(p1C 1).base p, congrArg (fun φ => φ.base p) p1C12⟩
lemma uii : ∃! y : YS, y ∈ Set.range iCM.base ∧ y ∈ dE1 := by
  refine ⟨(chartι 2).base oP3, ⟨?_, ⟨2, Or.inr (Or.inr rfl), oP3, Xmo 0, rfl⟩⟩, ?_⟩
  · rw [riC]; exact Or.inl ⟨oP3, ⟨Xmo 1, Xmo 2⟩, rfl⟩
  · rintro y ⟨hyC, hyE⟩
    rw [riC] at hyC
    rcases hyC with ⟨q, ⟨hq1, hq2⟩, rfl⟩ | ⟨q, _, rfl⟩
    · have hm : q ∈ (chartι 2).base ⁻¹' dE1 := hyE
      rw [chartι_preimage_divE1 2, if_pos (Or.inr (Or.inr rfl))] at hm
      have hq0 : MvPolynomial.X 0 ∈ q.asIdeal := Set.singleton_subset_iff.mp hm
      rw [oP31 q hq0 hq1 hq2]
    · have hm : q ∈ (chartι 3).base ⁻¹' dE1 := hyE
      rw [chartι_preimage_divE1 3, if_neg (by simp [iD1])] at hm
      exact False.elim hm
lemma uii1 : ∃! y : YS, y ∈ Set.range iDM.base ∧ y ∈ dE2 := by
  refine ⟨(chartι 4).base oP3, ⟨?_, ⟨4, Or.inl rfl, oP3, Xmo 0, rfl⟩⟩, ?_⟩
  · rw [riD]; exact Or.inl ⟨oP3, ⟨Xmo 1, Xmo 2⟩, rfl⟩
  · rintro y ⟨hyD, hyE⟩
    rw [riD] at hyD
    rcases hyD with ⟨q, ⟨hq1, hq2⟩, rfl⟩ | ⟨q, _, rfl⟩
    · have hm : q ∈ (chartι 4).base ⁻¹' dE2 := hyE
      rw [chartι_preimage_divE2 4, if_pos (Or.inl rfl)] at hm
      have hq0 : MvPolynomial.X 0 ∈ q.asIdeal := Set.singleton_subset_iff.mp hm
      rw [oP31 q hq0 hq1 hq2]
    · have hm : q ∈ (chartι 3).base ⁻¹' dE2 := hyE
      rw [chartι_preimage_divE2 3, if_neg (by simp [iD2])] at hm
      exact False.elim hm
lemma diC : Disjoint (Set.range iCM.base) dE2 := Set.disjoint_left.mpr fun y hyC hyE => by
    rw [riC] at hyC
    rcases hyC with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
    · have hm : q ∈ (chartι 2).base ⁻¹' dE2 := hyE
      rw [chartι_preimage_divE2 2, if_neg (by simp [iD2])] at hm; exact hm
    · have hm : q ∈ (chartι 3).base ⁻¹' dE2 := hyE
      rw [chartι_preimage_divE2 3, if_neg (by simp [iD2])] at hm; exact hm
lemma diD : Disjoint (Set.range iDM.base) dE1 := Set.disjoint_left.mpr fun y hyD hyE => by
    rw [riD] at hyD
    rcases hyD with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
    · have hm : q ∈ (chartι 4).base ⁻¹' dE1 := hyE
      rw [chartι_preimage_divE1 4, if_neg (by simp [iD1])] at hm; exact hm
    · have hm : q ∈ (chartι 3).base ⁻¹' dE1 := hyE
      rw [chartι_preimage_divE1 3, if_neg (by simp [iD1])] at hm; exact hm
lemma riC1 : Set.range iCM.base ≠ Set.range iDM.base := fun h => by
  obtain ⟨y, ⟨hyC, hyE1⟩, _⟩ := uii
  exact Set.disjoint_left.mp diD (h ▸ hyC) hyE1
lemma eLs :
    exceptionalLocus fMor ⊆
      dE1 ∪ dE2 ∪ Set.range iCM.base ∪ Set.range iDM.base := by
  intro y hy
  rw [eLf] at hy
  obtain ⟨i, q, rfl⟩ := cc y
  have hphi : ∀ r ∈ oIR, (cS i).phi r ∈ q.asIdeal := fun r hr => by
    have hf : (chartι i ≫ fMor).base q = (x0Pt : XS) := hy
    rw [chartι_comp_fMor] at hf
    exact (congrArg (fun p : PrimeSpectrum RB1 => r ∈ p.asIdeal) hf).mpr hr
  have hrU : (cS i).phi rU ∈ q.asIdeal := by
    apply hphi; rw [oIR1]; exact Ideal.subset_span (Or.inl rfl)
  have hrV : (cS i).phi rV ∈ q.asIdeal := by
    apply hphi; rw [oIR1]; exact Ideal.subset_span (Or.inr (Or.inl rfl))
  have hrZ : (cS i).phi rZ ∈ q.asIdeal := by
    apply hphi; rw [oIR1]; exact Ideal.subset_span (Or.inr (Or.inr (Or.inl rfl)))
  have hrW : (cS i).phi rW ∈ q.asIdeal := by
    apply hphi; rw [oIR1]; exact Ideal.subset_span (Or.inr (Or.inr (Or.inr rfl)))
  fin_cases i
  · refine Or.inl (Or.inl (Or.inl ⟨0, Or.inl rfl, q, ?_, rfl⟩))
    simpa [cS, cS0, mRH2] using hrU
  · refine Or.inl (Or.inl (Or.inl ⟨1, Or.inr (Or.inl rfl), q, ?_, rfl⟩))
    simpa [cS, cS1, mRH] using hrW
  · simp only [cS, cS2, mRH2, mRH] at hrU hrW
    by_cases h0 : MvPolynomial.X 0 ∈ q.asIdeal
    · exact Or.inl (Or.inl (Or.inl ⟨2, Or.inr (Or.inr rfl), q, h0, rfl⟩))
    · have h1 : MvPolynomial.X 1 ∈ q.asIdeal := (q.isPrime.mem_or_mem hrU).resolve_left h0
      have h2 : MvPolynomial.X 2 ∈ q.asIdeal := (q.isPrime.mem_or_mem hrW).resolve_left h0
      refine Or.inl (Or.inr ?_); rw [riC]; exact Or.inl ⟨q, ⟨h1, h2⟩, rfl⟩
  · simp only [cS, cS3, mRH1, mRH] at hrZ hrW
    have h12 : MvPolynomial.X 1 * MvPolynomial.X 2 ∈ q.asIdeal := by
      simpa using q.asIdeal.sub_mem hrZ hrW
    rcases q.isPrime.mem_or_mem h12 with h1 | h2
    · refine Or.inr ?_; rw [riD]; exact Or.inr ⟨q, ⟨hrZ, h1⟩, rfl⟩
    · refine Or.inl (Or.inr ?_); rw [riC]; exact Or.inr ⟨q, ⟨hrZ, h2⟩, rfl⟩
  · have hrY : MvPolynomial.X 0 * MvPolynomial.X 2 ∈ q.asIdeal := by
      have hsub := q.asIdeal.sub_mem hrZ hrW
      simp only [cS, cS4, mRH1, mRH] at hsub
      have heq : MvPolynomial.X 0 * (hP31 * (MvPolynomial.X 2 + MvPolynomial.X 0 *
          MvPolynomial.X 1)) -
          MvPolynomial.X 0 * (hP31 * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2)) =
          MvPolynomial.X 0 * MvPolynomial.X 2 := by
        calc _ = (2 * hP31) * (MvPolynomial.X 0 * MvPolynomial.X 2) := by ring
          _ = _ := by rw [tmh, one_mul]
      rwa [heq] at hsub
    simp only [cS, cS4, mRH3] at hrV
    by_cases h0 : MvPolynomial.X 0 ∈ q.asIdeal
    · exact Or.inl (Or.inl (Or.inr ⟨4, Or.inl rfl, q, h0, rfl⟩))
    · have h1 : MvPolynomial.X 1 ∈ q.asIdeal := (q.isPrime.mem_or_mem hrV).resolve_left h0
      have h2 : MvPolynomial.X 2 ∈ q.asIdeal := (q.isPrime.mem_or_mem hrY).resolve_left h0
      refine Or.inr ?_; rw [riD]; exact Or.inl ⟨q, ⟨h1, h2⟩, rfl⟩
  · refine Or.inl (Or.inl (Or.inr ⟨5, Or.inr (Or.inl rfl), q, ?_, rfl⟩))
    simpa [cS, cS5, mRH3] using hrV
  · have hrY : MvPolynomial.X 0 ∈ q.asIdeal := by
      have hsub := q.asIdeal.sub_mem hrZ hrW
      simp only [cS, cS6, mRH1, mRH] at hsub
      have heq : MvPolynomial.X 0 * (hP31 * (1 + MvPolynomial.X 0 * MvPolynomial.X 1 *
          MvPolynomial.X 2)) -
          MvPolynomial.X 0 * (hP31 * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - 1)) =
          MvPolynomial.X 0 := by
        calc _ = (2 * hP31) * MvPolynomial.X 0 := by ring
          _ = _ := by rw [tmh, one_mul]
      rwa [heq] at hsub
    exact Or.inl (Or.inl (Or.inr ⟨6, Or.inr (Or.inr rfl), q, hrY, rfl⟩))
theorem eDC (E : Set YS)
    (hE : IsExceptionalDivisorComponent fMor E) : E = dE1 ∨ E = dE2 := by
  obtain ⟨hE_cl, hE_irr, ⟨η, hη_gen, hη_dim⟩, hE_exc⟩ := hE
  have hη_mem : η ∈ E := hη_gen.mem
  have hsub := hE_exc.trans eLs
  have _ : IsClosedImmersion iCM := iCI1
  have _ : IsClosedImmersion iDM := iCI2
  have hclC : IsClosed (Set.range iCM.base) := iCM.isClosedEmbedding.isClosed_range
  have hclD : IsClosed (Set.range iDM.base) := iDM.isClosedEmbedding.isClosed_range
  have split_irr : ∀ {A B : Set YS}, IsClosed A → IsClosed B → E ⊆ A ∪ B →
      E ⊆ A ∨ E ⊆ B := fun {A B} hA hB hAB =>
    isPreirreducible_iff_isClosed_union_isClosed.mp hE_irr.isPreirreducible A B hA hB hAB
  have h4 : (E ⊆ dE1 ∨ E ⊆ dE2) ∨ E ⊆ Set.range iCM.base ∨ E ⊆ Set.range iDM.base := by
    rcases split_irr ((iCd.union iCd1).union hclC) hclD hsub with h123 | hD
    · rcases split_irr (iCd.union iCd1) hclC h123 with h12 | hC
      · exact Or.inl (split_irr iCd iCd1 h12)
      · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr hD)
  rcases h4 with (h1 | h2) | hC | hD
  · refine Or.inl (le_antisymm h1 ?_)
    obtain ⟨i, hi, q, hq, hηq⟩ := h1 hη_mem
    have hqp : q = pX0 := by
      have hle : pX0.asIdeal ≤ q.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)
      by_contra hne
      have hlt : pX0 < q := lt_of_le_of_ne hle (fun h => hne (h.symm))
      have h01 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31) < pX0 :=
        lt_of_le_of_ne bot_le fun h => MvPolynomial.X_ne_zero (0 : Fin 3)
          (Ideal.mem_bot.mp (congrArg asIdeal h ▸ Xmp))
      exact rKD i ⟨⊥, Ideal.isPrime_bot⟩ pX0 q h01 hlt
        (hηq.symm ▸ hη_dim)
    subst hqp
    have hin2 : (chartι i).base pX0 ∈ (chartι 2).opensRange := by
      rw [chartι_opensRange 2]
      refine (mem_chartι_preimage_basicOpen i 2 pX0).mpr ?_
      rcases hi with rfl | rfl | rfl
      · simpa [cS, cS0] using X2n
      · simpa [cS, cS1] using X2n
      · simp [cS, cS2]; exact pX0.isPrime.one_notMem
    obtain ⟨q2, hq2⟩ := hin2
    have hq2E : q2 ∈ (chartι 2).base ⁻¹' E := by
      change (chartι 2).base q2 ∈ E; rw [hq2, hηq]; exact hη_mem
    have hq2_div : q2 ∈ (chartι 2).base ⁻¹' dE1 := h1 hq2E
    rw [chartι_preimage_divE1 2, if_pos (Or.inr (Or.inr rfl))] at hq2_div
    have hq2p : q2 = pX0 := by
      have hle : pX0.asIdeal ≤ q2.asIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Set.singleton_subset_iff.mp hq2_div))
      by_contra hne
      have hlt : pX0 < q2 := lt_of_le_of_ne hle (fun h => hne (h.symm))
      have h01 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31) < pX0 :=
        lt_of_le_of_ne bot_le fun h => MvPolynomial.X_ne_zero (0 : Fin 3)
          (Ideal.mem_bot.mp (congrArg asIdeal h ▸ Xmp))
      exact rKD 2 ⟨⊥, Ideal.isPrime_bot⟩ pX0 q2 h01 hlt
        (by rw [hq2, hηq]; exact hη_dim)
    subst hq2p
    rw [← iGP.def]
    exact hE_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hq2E)
  · refine Or.inr (le_antisymm h2 ?_)
    obtain ⟨i, hi, q, hq, hηq⟩ := h2 hη_mem
    have hqp : q = pX0 := by
      have hle : pX0.asIdeal ≤ q.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq)
      by_contra hne
      have hlt : pX0 < q := lt_of_le_of_ne hle (fun h => hne (h.symm))
      have h01 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31) < pX0 :=
        lt_of_le_of_ne bot_le fun h => MvPolynomial.X_ne_zero (0 : Fin 3)
          (Ideal.mem_bot.mp (congrArg asIdeal h ▸ Xmp))
      exact rKD i ⟨⊥, Ideal.isPrime_bot⟩ pX0 q h01 hlt
        (hηq.symm ▸ hη_dim)
    subst hqp
    have hin4 : (chartι i).base pX0 ∈ (chartι 4).opensRange := by
      rw [chartι_opensRange 4]
      refine (mem_chartι_preimage_basicOpen i 4 pX0).mpr ?_
      rcases hi with rfl | rfl | rfl
      · simp [cS, cS4]; exact pX0.isPrime.one_notMem
      · simpa [cS, cS5] using X2n
      · simpa [cS, cS6] using X2n
    obtain ⟨q4, hq4⟩ := hin4
    have hq4E : q4 ∈ (chartι 4).base ⁻¹' E := by
      change (chartι 4).base q4 ∈ E; rw [hq4, hηq]; exact hη_mem
    have hq4_div : q4 ∈ (chartι 4).base ⁻¹' dE2 := h2 hq4E
    rw [chartι_preimage_divE2 4, if_pos (Or.inl rfl)] at hq4_div
    have hq4p : q4 = pX0 := by
      have hle : pX0.asIdeal ≤ q4.asIdeal :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Set.singleton_subset_iff.mp hq4_div))
      by_contra hne
      have hlt : pX0 < q4 := lt_of_le_of_ne hle (fun h => hne (h.symm))
      have h01 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum P31) < pX0 :=
        lt_of_le_of_ne bot_le fun h => MvPolynomial.X_ne_zero (0 : Fin 3)
          (Ideal.mem_bot.mp (congrArg asIdeal h ▸ Xmp))
      exact rKD 4 ⟨⊥, Ideal.isPrime_bot⟩ pX0 q4 h01 hlt
        (by rw [hq4, hηq]; exact hη_dim)
    subst hq4p
    rw [← iGP1.def]
    exact hE_cl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hq4E)
  · exfalso
    have hηC := hC hη_mem; rw [riC] at hηC
    rcases hηC with ⟨q, ⟨h1, h2⟩, rfl⟩ | ⟨q, ⟨h0, h2⟩, rfl⟩
    · exact rKD1 2 q 1 2 (by omega) h1 h2 hη_dim
    · exact rKD1 3 q 0 2 (by omega) h0 h2 hη_dim
  · exfalso
    have hηD := hD hη_mem; rw [riD] at hηD
    rcases hηD with ⟨q, ⟨h1, h2⟩, rfl⟩ | ⟨q, ⟨h0, h1⟩, rfl⟩
    · exact rKD1 4 q 1 2 (by omega) h1 h2 hη_dim
    · exact rKD1 3 q 0 1 (by omega) h0 h1 hη_dim
end Section3
end
open OMA.S_mo_445447 SR FD PG PC in
theorem OMA.solution : type_of% @OMA.S_mo_445447.main := by
  have : EnoughInjectives YS.Modules := instEnoughInjectivesSchemeModules YS
  let _ : HasDerivedCategory.{1} XS.Modules := HasDerivedCategory.standard XS.Modules
  refine ⟨XS, YS, pXM, pYM, (x0Pt : XS), fMor, instEnoughInjectivesSchemeModules YS,
    dE1, dE2, P1S, P1S, iCM, iDM,
    xSi,
    fMi,
    dE11,
    dE21,
    dE12,
    iSC,
    iSC1,
    riC1,
    uii,
    fun E hE hne => by
      rcases eDC E hE with rfl | rfl
      · exact absurd rfl hne
      · exact diC,
    uii1,
    fun E hE hne => by
      rcases eDC E hE with rfl | rfl
      · exact diD
      · exact absurd rfl hne,
    ?_⟩
  let M0 : XS.Modules :=
    AlgebraicGeometry.tilde (R := .of RB1)
      (ModuleCat.of RB1 (RB1 ⧸ RingHom.ker eOR.toRingHom))
  have hfpM0 : SheafOfModules.IsFinitePresentation.{0} M0 := by
    have hsp : RingHom.ker eOR.toRingHom =
        Ideal.span (Set.range (![rU, rV, rZ, rW] : Fin 4 → RB1)) := by
      change oIR = _; rw [oIR1]; congr 1
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
          Fin.isValue, cv0, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
      tauto
    let eQ : (RB1 ⧸ Ideal.span (Set.range (![rU, rV, rZ, rW] : Fin 4 → RB1))) ≃ₗ[RB1]
        (RB1 ⧸ RingHom.ker eOR.toRingHom) :=
      Submodule.quotEquivOfEq _ _ hsp.symm
    let eT : AlgebraicGeometry.tilde (R := .of RB1)
        (ModuleCat.of RB1 (RB1 ⧸ Ideal.span (Set.range (![rU, rV, rZ, rW] : Fin 4 → RB1)))) ≅
        M0 :=
      (AlgebraicGeometry.tilde.functor (R := .of RB1)).mapIso eQ.toModuleIso
    exact (ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := SheafOfModules.isFinitePresentation XS.ringCatSheaf) eT)
      (iFP (![rU, rV, rZ, rW] : Fin 4 → RB1))
  let skyPkg := mBD (X := XS) M0 hfpM0
    (iFP1 (R := RB1))
  let skyCoh : BoundedDerivedCoh XS := ⟨skyPkg.1, skyPkg.2.1⟩
  have hsky_eq : (boundedDerivedCohToDerived XS).obj skyCoh =
      (DerivedCategory.singleFunctor XS.Modules 0).obj M0 := skyPkg.2.2
  obtain ⟨eC⟩ := PD.dPp eOR.toRingHom
    eOR.commutes fMor iCM iCM1
  obtain ⟨eD⟩ := PD.dPp eOR.toRingHom
    eOR.commutes fMor iDM iDM1
  exact ⟨skyCoh, skyCoh, ⟨eqToIso hsky_eq ≪≫ eC⟩, ⟨eqToIso hsky_eq ≪≫ eD⟩, ⟨Iso.refl skyCoh⟩⟩
