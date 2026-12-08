import OMAStatements.S_mo_379742
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.TensorProduct.Basic

namespace MO379742

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial TensorProduct

universe u

section CounterexampleRings

variable (K : Type u) [Field K]

abbrev BaseRing : Type u := Polynomial K

noncomputable def nodePoly : Polynomial (BaseRing K) :=
  X ^ 2 - C (X : BaseRing K) * X

lemma nodePoly_monic : (nodePoly K).Monic := by
  unfold nodePoly
  apply Polynomial.monic_X_pow_sub
  calc (C (X : BaseRing K) * X).degree
      ≤ (C (X : BaseRing K)).degree + (X : Polynomial (BaseRing K)).degree := degree_mul_le _ _
    _ ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
    _ < (2 : WithBot ℕ) := by norm_num

lemma nodePoly_natDegree : (nodePoly K).natDegree = 2 := by
  unfold nodePoly
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 2
  rw [natDegree_X_pow]
  calc (C (X : BaseRing K) * X).natDegree
      ≤ (C (X : BaseRing K)).natDegree + (X : Polynomial (BaseRing K)).natDegree :=
        natDegree_mul_le
    _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
    _ < 2 := by omega

abbrev NodeRing : Type u := AdjoinRoot (nodePoly K)

noncomputable def nodeBasis : Module.Basis (Fin 2) (BaseRing K) (NodeRing K) :=
  (AdjoinRoot.powerBasis' (nodePoly_monic K)).basis.reindex
    (finCongr (nodePoly_natDegree K))

lemma nodeBasis_zero : nodeBasis K 0 = 1 := by
  simp [nodeBasis]; rfl

lemma nodeBasis_one : nodeBasis K 1 = AdjoinRoot.root (nodePoly K) := by
  simp [nodeBasis]; exact pow_one _

lemma nodeRoot_sq :
    (AdjoinRoot.root (nodePoly K)) ^ 2 =
      algebraMap (BaseRing K) (NodeRing K) X * AdjoinRoot.root (nodePoly K) := by
  have h := AdjoinRoot.eval₂_root (nodePoly K)
  change eval₂ (AdjoinRoot.of (nodePoly K)) (AdjoinRoot.root (nodePoly K))
    (X ^ 2 - C (X : BaseRing K) * X) = 0 at h
  rw [eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X] at h
  exact sub_eq_zero.mp h

lemma nodeRing_free : Module.Free (BaseRing K) (NodeRing K) :=
  Module.Free.of_basis (nodeBasis K)

lemma nodeRing_finite : Module.Finite (BaseRing K) (NodeRing K) :=
  Module.Finite.of_basis (nodeBasis K)

lemma nodeRing_flat : Module.Flat (BaseRing K) (NodeRing K) :=
  have := nodeRing_free K
  inferInstance

lemma nodeRing_finitePresentation : Algebra.FinitePresentation (BaseRing K) (NodeRing K) := by
  refine Algebra.FinitePresentation.quotient ⟨{nodePoly K}, ?_⟩
  simp

noncomputable def autRel0 : MvPolynomial (Fin 3) (BaseRing K) :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - 1

noncomputable def autRel1 : MvPolynomial (Fin 3) (BaseRing K) :=
  MvPolynomial.X 0 * (MvPolynomial.X 0 - MvPolynomial.C (X : BaseRing K))

noncomputable def autRel2 : MvPolynomial (Fin 3) (BaseRing K) :=
  2 * MvPolynomial.X 0 + (MvPolynomial.X 1 - 1) * MvPolynomial.C (X : BaseRing K)

noncomputable def autIdeal : Ideal (MvPolynomial (Fin 3) (BaseRing K)) :=
  Ideal.span {autRel0 K, autRel1 K, autRel2 K}

def AutRing : Type u := MvPolynomial (Fin 3) (BaseRing K) ⧸ autIdeal K

noncomputable instance instCommRingAutRing : CommRing (AutRing K) :=
  Ideal.Quotient.commRing (autIdeal K)

noncomputable instance instAlgebraAutRing : Algebra (BaseRing K) (AutRing K) :=
  Ideal.Quotient.algebra (BaseRing K)

noncomputable def autGen (i : Fin 3) : AutRing K :=
  Ideal.Quotient.mk (autIdeal K) (MvPolynomial.X i)

noncomputable def autMkHom {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (a b b' : E)
    (h0 : b * b' = 1)
    (h1 : a * (a - algebraMap (BaseRing K) E X) = 0)
    (h2 : 2 * a + (b - 1) * algebraMap (BaseRing K) E X = 0) :
    AutRing K →ₐ[BaseRing K] E :=
  Ideal.Quotient.liftₐ (autIdeal K) (MvPolynomial.aeval ![a, b, b']) (by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [autRel0, h0]
      · simp [autRel1, h1]
      · simp [autRel2, map_ofNat, ← h2]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro r x _ hx; simp [hx])

lemma autMkHom_gen {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (a b b' : E) (h0 : b * b' = 1)
    (h1 : a * (a - algebraMap (BaseRing K) E X) = 0)
    (h2 : 2 * a + (b - 1) * algebraMap (BaseRing K) E X = 0) (i : Fin 3) :
    autMkHom K a b b' h0 h1 h2 (autGen K i) = ![a, b, b'] i :=
  MvPolynomial.aeval_X ![a, b, b'] i

lemma autRing_hom_ext {E : Type*} [CommRing E] [Algebra (BaseRing K) E]
    {f g : AutRing K →ₐ[BaseRing K] E} (h : ∀ i : Fin 3, f (autGen K i) = g (autGen K i)) :
    f = g := by
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (f.comp (Ideal.Quotient.mkₐ (BaseRing K) (autIdeal K))) p =
    (g.comp (Ideal.Quotient.mkₐ (BaseRing K) (autIdeal K))) p
  congr 1
  exact MvPolynomial.algHom_ext h

lemma autGen_rel0 : autGen K 1 * autGen K 2 = 1 := by
  rw [← sub_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [autRel0]))

lemma autGen_rel1 :
    autGen K 0 * (autGen K 0 - algebraMap (BaseRing K) (AutRing K) X) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [autRel1]))

lemma autGen_rel2 :
    2 * autGen K 0 + (autGen K 1 - 1) * algebraMap (BaseRing K) (AutRing K) X = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [autRel2]))

noncomputable def autIdHom : AutRing K →ₐ[BaseRing K] BaseRing K :=
  autMkHom K 0 1 1 (by ring) (by ring) (by ring)

lemma autHom_rel0 {E : Type*} [CommRing E] [Algebra (BaseRing K) E]
    (f : AutRing K →ₐ[BaseRing K] E) : f (autGen K 1) * f (autGen K 2) = 1 := by
  rw [← map_mul, autGen_rel0, map_one]

lemma autHom_rel1 {E : Type*} [CommRing E] [Algebra (BaseRing K) E]
    (f : AutRing K →ₐ[BaseRing K] E) :
    f (autGen K 0) * (f (autGen K 0) - algebraMap (BaseRing K) E X) = 0 := by
  have h := congrArg f (autGen_rel1 K)
  simpa [map_mul, map_sub, AlgHom.commutes] using h

lemma autHom_rel2 {E : Type*} [CommRing E] [Algebra (BaseRing K) E]
    (f : AutRing K →ₐ[BaseRing K] E) :
    2 * f (autGen K 0) + (f (autGen K 1) - 1) * algebraMap (BaseRing K) E X = 0 := by
  have h := congrArg f (autGen_rel2 K)
  rw [map_add, map_mul, map_ofNat, map_mul, map_sub, map_one, AlgHom.commutes, map_zero] at h
  exact h

noncomputable def baseNodeBasis (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    Module.Basis (Fin 2) E (E ⊗[BaseRing K] NodeRing K) :=
  (nodeBasis K).baseChange E

lemma baseNodeBasis_zero (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    baseNodeBasis K E 0 = 1 := by
  simp [baseNodeBasis, nodeBasis_zero, Algebra.TensorProduct.one_def]

lemma baseNodeBasis_one (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    baseNodeBasis K E 1 = 1 ⊗ₜ[BaseRing K] AdjoinRoot.root (nodePoly K) := by
  simp [baseNodeBasis, nodeBasis_one]

lemma baseNodeRoot_sq {E : Type u} [CommRing E] [Algebra (BaseRing K) E] :
    ((1 : E) ⊗ₜ[BaseRing K] AdjoinRoot.root (nodePoly K)) ^ 2 =
      algebraMap E _ (algebraMap (BaseRing K) E X) *
        ((1 : E) ⊗ₜ[BaseRing K] AdjoinRoot.root (nodePoly K)) := by
  rw [sq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← sq, nodeRoot_sq, ← Algebra.smul_def,
    tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
  symm
  change (algebraMap (BaseRing K) E X) ⊗ₜ[BaseRing K] (1 : NodeRing K) *
    (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

noncomputable def nodeEndOfPair {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (a b : E)
    (h1 : a * (a - algebraMap (BaseRing K) E X) = 0)
    (h2 : b * (2 * a + (b - 1) * algebraMap (BaseRing K) E X) = 0) :
    E ⊗[BaseRing K] NodeRing K →ₐ[E] E ⊗[BaseRing K] NodeRing K :=
  Algebra.TensorProduct.lift (Algebra.ofId E _)
    (AdjoinRoot.liftAlgHom (nodePoly K) (Algebra.ofId (BaseRing K) _)
      (algebraMap E _ a + algebraMap E _ b * (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) (by
        set τ := algebraMap (BaseRing K) E X
        set w : E ⊗[BaseRing K] NodeRing K := 1 ⊗ₜ AdjoinRoot.root (nodePoly K)
        have hw : w ^ 2 = algebraMap E _ τ * w := baseNodeRoot_sq K
        have ha : a ^ 2 - τ * a = 0 := by linear_combination h1
        have hb : 2 * a * b + b ^ 2 * τ - τ * b = 0 := by linear_combination h2
        change aeval (algebraMap E _ a + algebraMap E _ b * w)
          (X ^ 2 - C (X : BaseRing K) * X : Polynomial (BaseRing K)) = 0
        rw [map_sub, map_pow, map_mul, aeval_X, aeval_C,
          IsScalarTower.algebraMap_apply (BaseRing K) E (E ⊗[BaseRing K] NodeRing K) X]
        calc (algebraMap E _ a + algebraMap E _ b * w) ^ 2 -
              algebraMap E _ τ * (algebraMap E _ a + algebraMap E _ b * w)
            = algebraMap E _ a ^ 2 +
                (2 * algebraMap E _ a * algebraMap E _ b) * w +
                algebraMap E _ b ^ 2 * w ^ 2 -
                (algebraMap E _ τ * algebraMap E _ a +
                  algebraMap E _ τ * algebraMap E _ b * w) := by ring
          _ = algebraMap E _ (a ^ 2 - τ * a) +
                algebraMap E _ (2 * a * b + b ^ 2 * τ - τ * b) * w := by
              rw [hw]; simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
              ring
          _ = 0 := by rw [ha, hb, map_zero, zero_mul, add_zero]))
    (fun _ _ => Commute.all _ _)

lemma nodeEndOfPair_root {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (a b : E) (h1 : a * (a - algebraMap (BaseRing K) E X) = 0)
    (h2 : b * (2 * a + (b - 1) * algebraMap (BaseRing K) E X) = 0) :
    nodeEndOfPair K a b h1 h2 (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) =
      algebraMap E _ a + algebraMap E _ b * (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) := by
  unfold nodeEndOfPair
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AdjoinRoot.liftAlgHom_root]

lemma nodeEndOfPair_comp {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (a₁ b₁ a₂ b₂ : E)
    (h1₁ : a₁ * (a₁ - algebraMap (BaseRing K) E X) = 0)
    (h2₁ : b₁ * (2 * a₁ + (b₁ - 1) * algebraMap (BaseRing K) E X) = 0)
    (h1₂ : a₂ * (a₂ - algebraMap (BaseRing K) E X) = 0)
    (h2₂ : b₂ * (2 * a₂ + (b₂ - 1) * algebraMap (BaseRing K) E X) = 0)
    (x : E ⊗[BaseRing K] NodeRing K) :
    nodeEndOfPair K a₁ b₁ h1₁ h2₁ (nodeEndOfPair K a₂ b₂ h1₂ h2₂ x) =
      nodeEndOfPair K (a₂ + b₂ * a₁) (b₂ * b₁)
        (by linear_combination h1₂ + b₂ ^ 2 * h1₁ + a₁ * h2₂)
        (by linear_combination b₁ * h2₂ + b₂ ^ 2 * h2₁) x := by
  have heq :
      (nodeEndOfPair K a₁ b₁ h1₁ h2₁).comp (nodeEndOfPair K a₂ b₂ h1₂ h2₂) =
        nodeEndOfPair K (a₂ + b₂ * a₁) (b₂ * b₁)
          (by linear_combination h1₂ + b₂ ^ 2 * h1₁ + a₁ * h2₂)
          (by linear_combination b₁ * h2₂ + b₂ ^ 2 * h2₁) := by
    apply Algebra.TensorProduct.ext'
    intro e nr
    have hnr : nodeEndOfPair K a₁ b₁ h1₁ h2₁ (nodeEndOfPair K a₂ b₂ h1₂ h2₂ (1 ⊗ₜ nr)) =
        nodeEndOfPair K (a₂ + b₂ * a₁) (b₂ * b₁)
          (by linear_combination h1₂ + b₂ ^ 2 * h1₁ + a₁ * h2₂)
          (by linear_combination b₁ * h2₂ + b₂ ^ 2 * h2₁) (1 ⊗ₜ nr) := by
      let l1 : NodeRing K →ₐ[BaseRing K] E ⊗[BaseRing K] NodeRing K :=
        (((nodeEndOfPair K a₁ b₁ h1₁ h2₁).comp (nodeEndOfPair K a₂ b₂ h1₂ h2₂)).restrictScalars
          (BaseRing K)).comp Algebra.TensorProduct.includeRight
      have hp1 : (a₂ + b₂ * a₁) * (a₂ + b₂ * a₁ - algebraMap (BaseRing K) E X) = 0 := by
        linear_combination h1₂ + b₂ ^ 2 * h1₁ + a₁ * h2₂
      have hp2 : (b₂ * b₁) * (2 * (a₂ + b₂ * a₁) + (b₂ * b₁ - 1) * algebraMap (BaseRing K) E X) =
          0 := by linear_combination b₁ * h2₂ + b₂ ^ 2 * h2₁
      let l2 : NodeRing K →ₐ[BaseRing K] E ⊗[BaseRing K] NodeRing K :=
        ((nodeEndOfPair K (a₂ + b₂ * a₁) (b₂ * b₁) hp1 hp2).restrictScalars (BaseRing K)).comp
          Algebra.TensorProduct.includeRight
      suffices l1 = l2 from DFunLike.congr_fun this nr
      apply AdjoinRoot.algHom_ext
      change nodeEndOfPair K a₁ b₁ h1₁ h2₁
          (nodeEndOfPair K a₂ b₂ h1₂ h2₂ (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) =
        nodeEndOfPair K (a₂ + b₂ * a₁) (b₂ * b₁) hp1 hp2 (1 ⊗ₜ AdjoinRoot.root (nodePoly K))
      rw [nodeEndOfPair_root, nodeEndOfPair_root, map_add, map_mul, AlgHom.commutes,
        AlgHom.commutes, nodeEndOfPair_root, map_add, map_mul, map_mul]
      ring
    have hsplit : e ⊗ₜ[BaseRing K] nr = algebraMap E _ e * (1 ⊗ₜ nr) := by
      change e ⊗ₜ nr = (e ⊗ₜ 1) * (1 ⊗ₜ nr)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, AlgHom.comp_apply, map_mul, AlgHom.commutes, map_mul, AlgHom.commutes,
      map_mul, AlgHom.commutes, hnr]
  exact DFunLike.congr_fun heq x

lemma nodeEndOfPair_zero_one {E : Type u} [CommRing E] [Algebra (BaseRing K) E]
    (x : E ⊗[BaseRing K] NodeRing K) :
    nodeEndOfPair K (0 : E) 1 (by ring) (by ring) x = x := by
  have heq : nodeEndOfPair K (0 : E) 1 (by ring) (by ring) = AlgHom.id E _ := by
    refine Algebra.TensorProduct.ext' fun e nr => ?_
    have hnr : nodeEndOfPair K (0 : E) 1 (by ring) (by ring) (1 ⊗ₜ nr) = 1 ⊗ₜ nr := by
      have hp1 : (0 : E) * (0 - algebraMap (BaseRing K) E X) = 0 := by ring
      have hp2 : (1 : E) * (2 * 0 + (1 - 1) * algebraMap (BaseRing K) E X) = 0 := by ring
      let lhs : NodeRing K →ₐ[BaseRing K] E ⊗[BaseRing K] NodeRing K :=
        ((nodeEndOfPair K (0 : E) 1 hp1 hp2).restrictScalars (BaseRing K)).comp
          Algebra.TensorProduct.includeRight
      have hl : lhs = Algebra.TensorProduct.includeRight := by
        apply AdjoinRoot.algHom_ext
        change nodeEndOfPair K (0 : E) 1 hp1 hp2 (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) = _
        simp [nodeEndOfPair_root]
      exact DFunLike.congr_fun hl nr
    have hsplit : e ⊗ₜ[BaseRing K] nr = algebraMap E _ e * (1 ⊗ₜ nr) := by
      change e ⊗ₜ nr = (e ⊗ₜ 1) * (1 ⊗ₜ nr)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, map_mul, AlgHom.commutes, hnr]; rfl
  exact DFunLike.congr_fun heq x

noncomputable def autEquivAlgEquiv (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    (AutRing K →ₐ[BaseRing K] E) ≃
      (E ⊗[BaseRing K] NodeRing K ≃ₐ[E] E ⊗[BaseRing K] NodeRing K) where
  toFun f :=
    let a := f (autGen K 0)
    let b := f (autGen K 1)
    let b' := f (autGen K 2)
    have h0 : b * b' = 1 := autHom_rel0 K f
    have h1 : a * (a - algebraMap (BaseRing K) E X) = 0 := autHom_rel1 K f
    have h2 : 2 * a + (b - 1) * algebraMap (BaseRing K) E X = 0 := autHom_rel2 K f
    have h1' : (-b' * a) * (-b' * a - algebraMap (BaseRing K) E X) = 0 := by
      linear_combination -b' ^ 2 * h1 + b' ^ 2 * a * h2 -
        b' * a * algebraMap (BaseRing K) E X * h0
    have h2' : 2 * (-b' * a) + (b' - 1) * algebraMap (BaseRing K) E X = 0 := by
      linear_combination -b' * h2 + algebraMap (BaseRing K) E X * h0
    AlgEquiv.ofAlgHom
      (nodeEndOfPair K a b h1 (by rw [h2, mul_zero]))
      (nodeEndOfPair K (-b' * a) b' h1' (by rw [h2', mul_zero]))
      (AlgHom.ext fun x => by
        rw [AlgHom.comp_apply, nodeEndOfPair_comp]
        have ha : -b' * a + b' * a = 0 := by ring
        have hb : b' * b = 1 := by rw [mul_comm, h0]
        simp_rw [ha, hb, nodeEndOfPair_zero_one, AlgHom.id_apply])
      (AlgHom.ext fun x => by
        rw [AlgHom.comp_apply, nodeEndOfPair_comp]
        have ha : a + b * (-b' * a) = 0 := by linear_combination -a * h0
        simp_rw [ha, h0, nodeEndOfPair_zero_one, AlgHom.id_apply])
  invFun e :=
    let B := baseNodeBasis K E
    let w : E ⊗[BaseRing K] NodeRing K := 1 ⊗ₜ AdjoinRoot.root (nodePoly K)
    let a := B.repr (e w) 0
    let b := B.repr (e w) 1
    let a' := B.repr (e.symm w) 0
    let b' := B.repr (e.symm w) 1
    have hrepr_two : ∀ c d : E,
        B.repr (algebraMap E _ c + algebraMap E _ d * w) =
          Finsupp.single 0 c + Finsupp.single 1 d := fun c d => by
      have : algebraMap E _ c + algebraMap E _ d * w = c • B 0 + d • B 1 := by
        rw [baseNodeBasis_zero, baseNodeBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [this, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    have hew : e w = algebraMap E _ a + algebraMap E _ b * w := by
      have h := (B.sum_repr (e w)).symm
      rw [Fin.sum_univ_two, baseNodeBasis_zero, baseNodeBasis_one] at h
      simpa [a, b, w, Algebra.smul_def] using h
    have hesw : e.symm w = algebraMap E _ a' + algebraMap E _ b' * w := by
      have h := (B.sum_repr (e.symm w)).symm
      rw [Fin.sum_univ_two, baseNodeBasis_zero, baseNodeBasis_one] at h
      simpa [a', b', w, Algebra.smul_def] using h
    have h0 : b * b' = 1 := by
      have hcomp : e (e.symm w) = w := e.apply_symm_apply w
      rw [hesw, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hew] at hcomp
      have hexp :
          algebraMap E _ (a' + b' * a) + algebraMap E _ (b' * b) * w =
            algebraMap E _ 0 + algebraMap E _ 1 * w := by
        rw [map_zero, map_one, one_mul, zero_add]
        calc algebraMap E _ (a' + b' * a) + algebraMap E _ (b' * b) * w
            = algebraMap E _ a' +
                algebraMap E _ b' * (algebraMap E _ a + algebraMap E _ b * w) := by
              rw [map_add, map_mul, map_mul]; ring
          _ = w := hcomp
      have h1 := congrArg (fun z => B.repr z 1) hexp
      rw [hrepr_two, hrepr_two] at h1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by omega), zero_add] at h1
      rw [mul_comm]; exact h1
    have hrel : a * (a - algebraMap (BaseRing K) E X) = 0 ∧
        b * (2 * a + (b - 1) * algebraMap (BaseRing K) E X) = 0 := by
      set τ := algebraMap (BaseRing K) E X
      have hw : w ^ 2 = algebraMap E _ τ * w := baseNodeRoot_sq K
      have hew2 : (e w) ^ 2 = algebraMap E _ τ * e w := by
        rw [← map_pow, hw, map_mul, AlgEquiv.commutes]
      rw [hew] at hew2
      have hlin :
          algebraMap E _ (a ^ 2) + algebraMap E _ (2 * a * b + b ^ 2 * τ) * w =
            algebraMap E _ (τ * a) + algebraMap E _ (τ * b) * w := by
        calc algebraMap E _ (a ^ 2) + algebraMap E _ (2 * a * b + b ^ 2 * τ) * w
            = algebraMap E _ a ^ 2 + (2 * algebraMap E _ a * algebraMap E _ b) * w +
                algebraMap E _ b ^ 2 * (algebraMap E _ τ * w) := by
              rw [map_pow, map_add, map_mul, map_mul, map_mul, map_pow, map_ofNat]; ring
          _ = (algebraMap E _ a + algebraMap E _ b * w) ^ 2 := by rw [← hw]; ring
          _ = algebraMap E _ τ * (algebraMap E _ a + algebraMap E _ b * w) := hew2
          _ = algebraMap E _ (τ * a) + algebraMap E _ (τ * b) * w := by
              rw [map_mul, map_mul]; ring
      have hc0 := congrArg (fun z => B.repr z 0) hlin
      have hc1 := congrArg (fun z => B.repr z 1) hlin
      rw [hrepr_two, hrepr_two] at hc0 hc1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by omega), add_zero] at hc0
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by omega), zero_add] at hc1
      exact ⟨by linear_combination hc0, by linear_combination hc1⟩
    have h2 : 2 * a + (b - 1) * algebraMap (BaseRing K) E X = 0 := by
      have : b' * (b * (2 * a + (b - 1) * algebraMap (BaseRing K) E X)) = 0 := by
        rw [hrel.2, mul_zero]
      linear_combination this - (2 * a + (b - 1) * algebraMap (BaseRing K) E X) * h0
    autMkHom K a b b' h0 hrel.1 h2
  left_inv f := by
    apply autRing_hom_ext
    have hrepr0 : ∀ c d : E,
        (baseNodeBasis K E).repr
          (algebraMap E _ c + algebraMap E _ d * (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) 0 = c := by
      intro c d
      have heq : algebraMap E _ c + algebraMap E _ d * (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) =
          c • baseNodeBasis K E 0 + d • baseNodeBasis K E 1 := by
        rw [baseNodeBasis_zero, baseNodeBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [heq, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      simp
    have hrepr1 : ∀ c d : E,
        (baseNodeBasis K E).repr
          (algebraMap E _ c + algebraMap E _ d * (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) 1 = d := by
      intro c d
      have heq : algebraMap E _ c + algebraMap E _ d * (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) =
          c • baseNodeBasis K E 0 + d • baseNodeBasis K E 1 := by
        rw [baseNodeBasis_zero, baseNodeBasis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
      rw [heq, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
      simp
    let w : E ⊗[BaseRing K] NodeRing K := 1 ⊗ₜ AdjoinRoot.root (nodePoly K)
    have hfw : nodeEndOfPair K (f (autGen K 0)) (f (autGen K 1))
        (autHom_rel1 K f) (by rw [autHom_rel2 K f, mul_zero]) w =
        algebraMap E _ (f (autGen K 0)) + algebraMap E _ (f (autGen K 1)) * w :=
      nodeEndOfPair_root K _ _ _ _
    have hsw : ∀ p1 p2, nodeEndOfPair K (-f (autGen K 2) * f (autGen K 0)) (f (autGen K 2))
        p1 p2 w =
        algebraMap E _ (-f (autGen K 2) * f (autGen K 0)) +
          algebraMap E _ (f (autGen K 2)) * w :=
      fun p1 p2 => nodeEndOfPair_root K _ _ p1 p2
    intro i
    dsimp only
    rw [autMkHom_gen]
    fin_cases i
    · exact (congrArg (fun z => (baseNodeBasis K E).repr z 0) hfw).trans (hrepr0 _ _)
    · exact (congrArg (fun z => (baseNodeBasis K E).repr z 1) hfw).trans (hrepr1 _ _)
    · have hp1 : (-f (autGen K 2) * f (autGen K 0)) *
          (-f (autGen K 2) * f (autGen K 0) - algebraMap (BaseRing K) E X) = 0 := by
        linear_combination -(f (autGen K 2)) ^ 2 * autHom_rel1 K f +
          (f (autGen K 2)) ^ 2 * f (autGen K 0) * autHom_rel2 K f -
          f (autGen K 2) * f (autGen K 0) * algebraMap (BaseRing K) E X * autHom_rel0 K f
      have hp2 : f (autGen K 2) * (2 * (-f (autGen K 2) * f (autGen K 0)) +
          (f (autGen K 2) - 1) * algebraMap (BaseRing K) E X) = 0 := by
        linear_combination -(f (autGen K 2)) ^ 2 * autHom_rel2 K f +
          f (autGen K 2) * algebraMap (BaseRing K) E X * autHom_rel0 K f
      exact (congrArg (fun z => (baseNodeBasis K E).repr z 1) (hsw hp1 hp2)).trans (hrepr1 _ _)
  right_inv e := by
    have hroot : ∀ (h0 h1 h2),
        let g := autMkHom K ((baseNodeBasis K E).repr (e (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) 0)
          ((baseNodeBasis K E).repr (e (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) 1)
          ((baseNodeBasis K E).repr (e.symm (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) 1) h0 h1 h2
        nodeEndOfPair K (g (autGen K 0)) (g (autGen K 1))
          (autHom_rel1 K g) (by rw [autHom_rel2 K g, mul_zero]) = e.toAlgHom := by
      intro h0 h1 h2 g
      refine Algebra.TensorProduct.ext' fun c nr => ?_
      have hnr : nodeEndOfPair K (g (autGen K 0)) (g (autGen K 1))
          (autHom_rel1 K g) (by rw [autHom_rel2 K g, mul_zero]) (1 ⊗ₜ nr) = e (1 ⊗ₜ nr) := by
        let l1 : NodeRing K →ₐ[BaseRing K] E ⊗[BaseRing K] NodeRing K :=
          ((nodeEndOfPair K (g (autGen K 0)) (g (autGen K 1))
            (autHom_rel1 K g) (by rw [autHom_rel2 K g, mul_zero])).restrictScalars
            (BaseRing K)).comp Algebra.TensorProduct.includeRight
        let l2 : NodeRing K →ₐ[BaseRing K] E ⊗[BaseRing K] NodeRing K :=
          (e.toAlgHom.restrictScalars (BaseRing K)).comp Algebra.TensorProduct.includeRight
        suffices l1 = l2 from DFunLike.congr_fun this nr
        apply AdjoinRoot.algHom_ext
        change nodeEndOfPair K (g (autGen K 0)) (g (autGen K 1))
          (autHom_rel1 K g) (by rw [autHom_rel2 K g, mul_zero])
          (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) = e (1 ⊗ₜ AdjoinRoot.root (nodePoly K))
        rw [nodeEndOfPair_root, autMkHom_gen, autMkHom_gen, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have h := ((baseNodeBasis K E).sum_repr (e (1 ⊗ₜ AdjoinRoot.root (nodePoly K)))).symm
        rw [Fin.sum_univ_two, baseNodeBasis_zero, baseNodeBasis_one,
          Algebra.smul_def, Algebra.smul_def, mul_one] at h
        exact h.symm
      have hsplit : c ⊗ₜ[BaseRing K] nr = algebraMap E _ c * (1 ⊗ₜ nr) := by
        change c ⊗ₜ nr = (c ⊗ₜ 1) * (1 ⊗ₜ nr)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, map_mul, AlgHom.commutes, hnr]; change _ = e (algebraMap E _ c * (1 ⊗ₜ nr)); rw [map_mul, AlgEquiv.commutes]
    exact AlgEquiv.ext fun x => DFunLike.congr_fun (hroot _ _ _) x

lemma autEquivAlgEquiv_natural {E₁ E₂ : Type u} [CommRing E₁] [CommRing E₂]
    [Algebra (BaseRing K) E₁] [Algebra (BaseRing K) E₂] (φ : E₁ →ₐ[BaseRing K] E₂)
    (f : AutRing K →ₐ[BaseRing K] E₁) (x : E₁ ⊗[BaseRing K] NodeRing K) :
    Algebra.TensorProduct.map φ (AlgHom.id (BaseRing K) (NodeRing K))
      (autEquivAlgEquiv K E₁ f x) =
      autEquivAlgEquiv K E₂ (φ.comp f)
        (Algebra.TensorProduct.map φ (AlgHom.id (BaseRing K) (NodeRing K)) x) := by
  have hnr : ∀ nr : NodeRing K,
      Algebra.TensorProduct.map φ (AlgHom.id (BaseRing K) (NodeRing K))
        (autEquivAlgEquiv K E₁ f (1 ⊗ₜ nr)) =
      autEquivAlgEquiv K E₂ (φ.comp f) (1 ⊗ₜ nr) := by
    let l1 : NodeRing K →ₐ[BaseRing K] E₂ ⊗[BaseRing K] NodeRing K :=
      (Algebra.TensorProduct.map φ (AlgHom.id (BaseRing K) (NodeRing K))).comp
        (((autEquivAlgEquiv K E₁ f).toAlgHom.restrictScalars (BaseRing K)).comp
          Algebra.TensorProduct.includeRight)
    let l2 : NodeRing K →ₐ[BaseRing K] E₂ ⊗[BaseRing K] NodeRing K :=
      ((autEquivAlgEquiv K E₂ (φ.comp f)).toAlgHom.restrictScalars (BaseRing K)).comp
        Algebra.TensorProduct.includeRight
    suffices l1 = l2 from fun nr => DFunLike.congr_fun this nr
    apply AdjoinRoot.algHom_ext
    have hL : l1 (AdjoinRoot.root (nodePoly K)) =
        Algebra.TensorProduct.map φ (AlgHom.id _ _)
          (algebraMap E₁ _ (f (autGen K 0)) +
            algebraMap E₁ _ (f (autGen K 1)) * (1 ⊗ₜ AdjoinRoot.root (nodePoly K))) :=
      congrArg (Algebra.TensorProduct.map φ (AlgHom.id _ _))
        (nodeEndOfPair_root K (f (autGen K 0)) (f (autGen K 1))
          (autHom_rel1 K f) (by rw [autHom_rel2 K f, mul_zero]))
    have hR : l2 (AdjoinRoot.root (nodePoly K)) =
        algebraMap E₂ _ (φ (f (autGen K 0))) +
          algebraMap E₂ _ (φ (f (autGen K 1))) * (1 ⊗ₜ AdjoinRoot.root (nodePoly K)) :=
      nodeEndOfPair_root K ((φ.comp f) (autGen K 0)) ((φ.comp f) (autGen K 1))
        (autHom_rel1 K (φ.comp f)) (by rw [autHom_rel2 K (φ.comp f), mul_zero])
    rw [hL, hR, map_add, map_mul]
    have hmap_alg : ∀ c : E₁,
        Algebra.TensorProduct.map φ (AlgHom.id (BaseRing K) (NodeRing K)) (algebraMap E₁ _ c) =
          algebraMap E₂ _ (φ c) := fun c => Algebra.TensorProduct.map_tmul φ _ c 1
    rw [hmap_alg, hmap_alg, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e nr =>
    have hs1 : e ⊗ₜ[BaseRing K] nr = algebraMap E₁ _ e * (1 ⊗ₜ nr) := by
      change e ⊗ₜ nr = (e ⊗ₜ 1) * (1 ⊗ₜ nr)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hs2 : φ e ⊗ₜ[BaseRing K] nr = algebraMap E₂ _ (φ e) * (1 ⊗ₜ nr) := by
      change φ e ⊗ₜ nr = (φ e ⊗ₜ 1) * (1 ⊗ₜ nr)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hs1, hs2,
      map_mul, AlgEquiv.commutes, map_mul, map_mul, AlgEquiv.commutes, hnr]
    rfl
  | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]

lemma autEquivAlgEquiv_id (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    autEquivAlgEquiv K E ((Algebra.ofId (BaseRing K) E).comp (autIdHom K)) = AlgEquiv.refl := by
  ext x
  simp [autEquivAlgEquiv, autIdHom, autMkHom_gen, nodeEndOfPair_zero_one]

noncomputable def specialFiberAutEquiv [CharZero K] (C : Type u) [CommRing C] [Algebra K C]
    [Algebra (BaseRing K) C] [IsScalarTower K (BaseRing K) C]
    (ht : algebraMap (BaseRing K) C X = 0) :
    C ⊗[BaseRing K] AutRing K ≃ₐ[C] AddMonoidAlgebra C ℤ := by
  have h2C : (2 : C ⊗[BaseRing K] AutRing K) * (1 ⊗ₜ autGen K 0) = 0 := by
    have h' : (1 : C) ⊗ₜ[BaseRing K]
        (2 * autGen K 0 + (autGen K 1 - 1) * algebraMap (BaseRing K) (AutRing K) X) = 0 := by
      rw [autGen_rel2 K, tmul_zero]
    have hkill : (1 : C) ⊗ₜ[BaseRing K]
        ((autGen K 1 - 1) * algebraMap (BaseRing K) (AutRing K) X) = 0 := by
      rw [mul_comm (autGen K 1 - 1), ← Algebra.smul_def, tmul_smul, smul_tmul',
        Algebra.smul_def, ht, zero_mul, zero_tmul]
    rw [tmul_add, hkill, add_zero] at h'
    have htwo_g : (1 : C) ⊗ₜ[BaseRing K] (autGen K 0) + (1 : C) ⊗ₜ (autGen K 0) =
        (1 : C) ⊗ₜ (2 * autGen K 0) := by
      have h2g : 2 * autGen K 0 = autGen K 0 + autGen K 0 := two_mul (autGen K 0)
      rw [h2g, tmul_add]
    rw [two_mul ((1 : C) ⊗ₜ[BaseRing K] autGen K 0), htwo_g, h']
  have ha0 : (1 : C) ⊗ₜ[BaseRing K] autGen K 0 = 0 := by
    have hinv : (algebraMap K (C ⊗[BaseRing K] AutRing K) (2⁻¹ : K)) *
        ((2 : C ⊗[BaseRing K] AutRing K) * (1 ⊗ₜ autGen K 0)) = 0 := by
      rw [h2C, mul_zero]
    have htwo : (algebraMap K (C ⊗[BaseRing K] AutRing K) (2⁻¹ : K)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap K (C ⊗[BaseRing K] AutRing K)) 2, ← map_mul,
        inv_mul_cancel₀ two_ne_zero, map_one]
    rwa [← mul_assoc, htwo, one_mul] at hinv
  let u1 : AddMonoidAlgebra C ℤ := AddMonoidAlgebra.single 1 1
  let um1 : AddMonoidAlgebra C ℤ := AddMonoidAlgebra.single (-1) 1
  have hu : u1 * um1 = 1 := by
    change AddMonoidAlgebra.single (1 : ℤ) (1 : C) * AddMonoidAlgebra.single (-1 : ℤ) 1 =
      AddMonoidAlgebra.single 0 1
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
  have htA : algebraMap (BaseRing K) (AddMonoidAlgebra C ℤ) X = 0 := by
    rw [IsScalarTower.algebraMap_apply (BaseRing K) C (AddMonoidAlgebra C ℤ) X, ht, map_zero]
  let toF : C ⊗[BaseRing K] AutRing K →ₐ[C] AddMonoidAlgebra C ℤ :=
    Algebra.TensorProduct.lift (Algebra.ofId C _)
      (autMkHom K (E := AddMonoidAlgebra C ℤ) 0 u1 um1 hu (zero_mul _)
        (by rw [htA, mul_zero, mul_zero, add_zero]))
      (fun _ _ => Commute.all _ _)
  let unitB : (C ⊗[BaseRing K] AutRing K)ˣ :=
    { val := 1 ⊗ₜ autGen K 1
      inv := 1 ⊗ₜ autGen K 2
      val_inv := by
        let ιR : AutRing K →ₐ[BaseRing K] C ⊗[BaseRing K] AutRing K :=
          Algebra.TensorProduct.includeRight
        change ιR (autGen K 1) * ιR (autGen K 2) = 1
        rw [← map_mul, autGen_rel0, map_one]
      inv_val := by
        let ιR : AutRing K →ₐ[BaseRing K] C ⊗[BaseRing K] AutRing K :=
          Algebra.TensorProduct.includeRight
        change ιR (autGen K 2) * ιR (autGen K 1) = 1
        rw [← map_mul, mul_comm, autGen_rel0, map_one] }
  let unitHom : Multiplicative ℤ →* (C ⊗[BaseRing K] AutRing K) :=
    { toFun := fun n => (unitB ^ Multiplicative.toAdd n).val
      map_one' := by change (unitB ^ (0 : ℤ)).val = 1; simp
      map_mul' := fun x y => by
        change (unitB ^ (Multiplicative.toAdd x + Multiplicative.toAdd y)).val = _
        rw [zpow_add, Units.val_mul] }
  let invF : AddMonoidAlgebra C ℤ →ₐ[C] C ⊗[BaseRing K] AutRing K :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId C _) unitHom
      (fun c n => Algebra.commutes c (unitHom n))
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply AlgHom.ext; intro p
    refine @AddMonoidAlgebra.induction_on C ℤ _ _ (fun q => (toF.comp invF) q = AlgHom.id C _ q) p
      (fun n => ?_) (fun _ _ h1 h2 => by rw [map_add, map_add, h1, h2])
      (fun c q hq => by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, hq, AlgHom.id_apply, ← Algebra.smul_def]; rfl)
    have hinv_s : invF (AddMonoidAlgebra.single n (1 : C)) = (unitB ^ n).val := by
      change AddMonoidAlgebra.liftNC (algebraMap C (C ⊗[BaseRing K] AutRing K)).toAddMonoidHom
        unitHom (AddMonoidAlgebra.single n (1 : C)) = (unitB ^ n).val
      rw [AddMonoidAlgebra.liftNC_single]
      change algebraMap C (C ⊗[BaseRing K] AutRing K) 1 * (unitB ^ n).val = (unitB ^ n).val
      rw [map_one, one_mul]
    change toF (invF (AddMonoidAlgebra.single n (1 : C))) = AddMonoidAlgebra.single n (1 : C)
    rw [hinv_s]; clear hinv_s
    have hunit : toF unitB.val = u1 := by simp [toF, unitB, autMkHom_gen]
    have hunit_inv : toF ((unitB⁻¹).val) = um1 := by simp [toF, unitB, autMkHom_gen]
    cases n with
    | ofNat m =>
      induction m with
      | zero => exact map_one toF
      | succ m ih =>
        have ih' : toF ((unitB ^ (m : ℤ)).val) = AddMonoidAlgebra.single (m : ℤ) 1 := ih
        change toF ((unitB ^ ((m : ℤ) + 1)).val) =
          AddMonoidAlgebra.single ((m : ℤ) + 1) 1
        rw [zpow_add_one, Units.val_mul, map_mul, ih', hunit,
          AddMonoidAlgebra.single_mul_single, one_mul]
    | negSucc m =>
      induction m with
      | zero =>
        change toF ((unitB ^ (-1 : ℤ)).val) = um1
        rw [zpow_neg_one]; exact hunit_inv
      | succ m ih =>
        have hneg : Int.negSucc (m + 1) = Int.negSucc m + (-1) := rfl
        rw [hneg, zpow_add, zpow_neg_one, Units.val_mul, map_mul, ih, hunit_inv,
          AddMonoidAlgebra.single_mul_single, one_mul]
  · refine Algebra.TensorProduct.ext' fun c g => ?_
    have hg : invF (toF (1 ⊗ₜ g)) = 1 ⊗ₜ g := by
      let l1 : AutRing K →ₐ[BaseRing K] C ⊗[BaseRing K] AutRing K :=
        ((invF.comp toF).restrictScalars (BaseRing K)).comp Algebra.TensorProduct.includeRight
      suffices l1 = Algebra.TensorProduct.includeRight from DFunLike.congr_fun this g
      apply @autRing_hom_ext K _ (C ⊗[BaseRing K] AutRing K) _ _
      intro i
      change invF (toF (1 ⊗ₜ autGen K i)) = 1 ⊗ₜ autGen K i
      have hinv1 : ∀ m : ℤ, invF (AddMonoidAlgebra.single m (1 : C)) = (unitB ^ m).val := fun m => by
        change AddMonoidAlgebra.liftNC (algebraMap C (C ⊗[BaseRing K] AutRing K)).toAddMonoidHom
          unitHom (AddMonoidAlgebra.single m (1 : C)) = (unitB ^ m).val
        rw [AddMonoidAlgebra.liftNC_single]
        change algebraMap C (C ⊗[BaseRing K] AutRing K) 1 * (unitB ^ m).val = (unitB ^ m).val
        rw [map_one, one_mul]
      fin_cases i
      · change invF (toF (1 ⊗ₜ autGen K 0)) = 1 ⊗ₜ autGen K 0
        have : toF (1 ⊗ₜ autGen K 0) = 0 := by simp [toF, autMkHom_gen]
        rw [this, map_zero]; exact ha0.symm
      · change invF (toF (1 ⊗ₜ autGen K 1)) = 1 ⊗ₜ autGen K 1
        have : toF (1 ⊗ₜ autGen K 1) = u1 := by simp [toF, autMkHom_gen]
        rw [this, hinv1 1, zpow_one]
      · change invF (toF (1 ⊗ₜ autGen K 2)) = 1 ⊗ₜ autGen K 2
        have : toF (1 ⊗ₜ autGen K 2) = um1 := by simp [toF, autMkHom_gen]
        rw [this, hinv1 (-1), zpow_neg_one]; rfl
    have hsplit : c ⊗ₜ[BaseRing K] g = algebraMap C _ c * (1 ⊗ₜ g) := by
      rw [← Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one]
    rw [hsplit, AlgHom.comp_apply, map_mul, AlgHom.commutes, map_mul, AlgHom.commutes, hg]; rfl

lemma specialFiberAut_flat [CharZero K] (C : Type u) [CommRing C] [Algebra K C]
    [Algebra (BaseRing K) C] [IsScalarTower K (BaseRing K) C]
    (ht : algebraMap (BaseRing K) C X = 0) :
    Module.Flat C (C ⊗[BaseRing K] AutRing K) :=
  Module.Flat.of_linearEquiv (specialFiberAutEquiv K C ht).toLinearEquiv

noncomputable def specialFiberTangent (L : Type u) [Field L] [Algebra (BaseRing K) L]
    (ht : algebraMap (BaseRing K) L X = 0) :
    AutRing K →ₐ[BaseRing K] DualNumber L :=
  autMkHom K 0 (1 + DualNumber.eps) (1 - DualNumber.eps)
    (by
      calc (1 + (DualNumber.eps : DualNumber L)) * (1 - DualNumber.eps)
          = 1 - DualNumber.eps * DualNumber.eps := by ring
        _ = 1 := by rw [DualNumber.eps_mul_eps, sub_zero])
    (by simp)
    (by
      have : algebraMap (BaseRing K) (DualNumber L) X = 0 := by
        rw [IsScalarTower.algebraMap_apply (BaseRing K) L (DualNumber L) X, ht, map_zero]
      simp [this])

lemma specialFiberTangent_fst (L : Type u) [Field L] [Algebra (BaseRing K) L]
    (ht : algebraMap (BaseRing K) L X = 0) (g : AutRing K) :
    (specialFiberTangent K L ht g).fst = algebraMap (BaseRing K) L (autIdHom K g) := by
  let fstA : DualNumber L →ₐ[BaseRing K] L :=
    { toRingHom := (TrivSqZeroExt.fstHom L L L).toRingHom
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply (BaseRing K) L (DualNumber L) r]; rfl }
  have heq : fstA.comp (specialFiberTangent K L ht) =
      (Algebra.ofId (BaseRing K) L).comp (autIdHom K) := by
    apply autRing_hom_ext
    intro i
    fin_cases i <;> simp [fstA, specialFiberTangent, autIdHom, autMkHom_gen]
  exact DFunLike.congr_fun heq g

lemma specialFiberTangent_gen1_snd (L : Type u) [Field L] [Algebra (BaseRing K) L]
    (ht : algebraMap (BaseRing K) L X = 0) :
    (specialFiberTangent K L ht (autGen K 1)).snd = 1 := by
  simp [specialFiberTangent, autMkHom_gen]

lemma genericFiberTangent_unique (L : Type u) [Field L] [Algebra (BaseRing K) L]
    (ht : algebraMap (BaseRing K) L X ≠ 0)
    (ψ : AutRing K →ₐ[BaseRing K] DualNumber L)
    (hfst : ∀ g : AutRing K, (ψ g).fst = algebraMap (BaseRing K) L (autIdHom K g)) :
    ψ = ((TrivSqZeroExt.inlAlgHom L L L).restrictScalars (BaseRing K)).comp
      ((Algebra.ofId (BaseRing K) L).comp (autIdHom K)) := by
  set τ := algebraMap (BaseRing K) L X
  have hτ : algebraMap (BaseRing K) (DualNumber L) X = TrivSqZeroExt.inl τ :=
    IsScalarTower.algebraMap_apply (BaseRing K) L (DualNumber L) X
  have hf0 : (ψ (autGen K 0)).fst = 0 := by simp [hfst, autIdHom, autMkHom_gen]
  have hf1 : (ψ (autGen K 1)).fst = 1 := by simp [hfst, autIdHom, autMkHom_gen]
  have hf2 : (ψ (autGen K 2)).fst = 1 := by simp [hfst, autIdHom, autMkHom_gen]
  have hs0 : (ψ (autGen K 0)).snd = 0 := by
    have h := congrArg TrivSqZeroExt.snd (autHom_rel1 K ψ)
    rw [hτ] at h
    change (ψ (autGen K 0)).fst * ((ψ (autGen K 0)).snd - 0) +
      (ψ (autGen K 0)).snd * ((ψ (autGen K 0)).fst - τ) = 0 at h
    rw [hf0] at h
    have h' : (ψ (autGen K 0)).snd * τ = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h').resolve_right ht
  have hs1 : (ψ (autGen K 1)).snd = 0 := by
    have h := congrArg TrivSqZeroExt.snd (autHom_rel2 K ψ)
    rw [hτ] at h
    change (2 : L) * (ψ (autGen K 0)).snd + 0 * (ψ (autGen K 0)).fst +
      (((ψ (autGen K 1)).fst - 1) * 0 + ((ψ (autGen K 1)).snd - 0) * τ) = 0 at h
    rw [hs0] at h
    have h' : (ψ (autGen K 1)).snd * τ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_right ht
  have hs2 : (ψ (autGen K 2)).snd = 0 := by
    have h := congrArg TrivSqZeroExt.snd (autHom_rel0 K ψ)
    simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_one, hf1, hf2, hs1,
      one_mul, zero_mul, add_zero] at h
    exact h
  apply autRing_hom_ext
  intro i
  fin_cases i
  · apply TrivSqZeroExt.ext
    · simpa [autIdHom, autMkHom_gen] using hf0
    · simpa [autIdHom, autMkHom_gen] using hs0
  · apply TrivSqZeroExt.ext
    · simpa [autIdHom, autMkHom_gen] using hf1
    · simpa [autIdHom, autMkHom_gen] using hs1
  · apply TrivSqZeroExt.ext
    · simpa [autIdHom, autMkHom_gen] using hf2
    · simpa [autIdHom, autMkHom_gen] using hs2

end CounterexampleRings

section CommAlgNoGo

lemma isDomain_atPrime_of_smooth_field (K : Type u) [Field K]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra.Smooth K B]
    (p : Ideal B) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) := by
  have : Algebra.IsSmoothAt K p := inferInstance
  obtain ⟨f, hfp, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  let R₀ := MvPolynomial (Fin n) K
  let Bf := Localization.Away f
  let K₀ := FractionRing R₀
  have : Algebra.Etale R₀ Bf := inferInstance
  have : Algebra.Smooth R₀ Bf := inferInstance
  have : Module.Flat R₀ Bf := inferInstance
  let E := Bf ⊗[R₀] K₀
  let algK0E : Algebra K₀ E :=
    ((Algebra.TensorProduct.includeRight (R := R₀) (A := Bf) (B := K₀)).toRingHom).toAlgebra
  have : IsScalarTower R₀ K₀ E := IsScalarTower.of_algebraMap_eq fun r => by
    change (algebraMap R₀ Bf r) ⊗ₜ[R₀] (1 : K₀) = (1 : Bf) ⊗ₜ[R₀] (algebraMap R₀ K₀ r)
    have h1 : algebraMap R₀ Bf r = r • (1 : Bf) := by rw [Algebra.smul_def, mul_one]
    rw [h1, smul_tmul, Algebra.smul_def, mul_one]
  have : Algebra.Etale K₀ (K₀ ⊗[R₀] Bf) := inferInstance
  let eSwap : K₀ ⊗[R₀] Bf ≃ₐ[K₀] E :=
    { (Algebra.TensorProduct.comm R₀ K₀ Bf).toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.Etale K₀ E := Algebra.Etale.of_equiv eSwap
  have : Algebra.FormallyEtale K₀ E := inferInstance
  have : Algebra.FiniteType K₀ E := inferInstance
  have : Algebra.EssFiniteType K₀ E := inferInstance
  let ι : Bf →+* E := Algebra.TensorProduct.includeLeftRingHom
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have hlin :
        LinearMap.lTensor Bf (Algebra.linearMap R₀ K₀) (x ⊗ₜ[R₀] (1 : R₀)) =
          LinearMap.lTensor Bf (Algebra.linearMap R₀ K₀) (y ⊗ₜ[R₀] (1 : R₀)) := by
      change x ⊗ₜ[R₀] algebraMap R₀ K₀ 1 = y ⊗ₜ[R₀] algebraMap R₀ K₀ 1
      rw [map_one]; exact hxy
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := Bf)
      (Algebra.linearMap R₀ K₀) (IsFractionRing.injective R₀ K₀)
    simpa using congrArg (TensorProduct.rid R₀ Bf) (hinj hlin)
  have hbij := TensorProduct.toIntegralClosure_bijective_of_smooth (R := R₀) (S := Bf) (B := K₀)
  have hint_surj : ∀ z : E, IsIntegral Bf z → ∃ b : Bf, ι b = z := by
    intro z hz
    obtain ⟨w, hw⟩ := hbij.2 ⟨z, hz⟩
    rw [show z = (Algebra.TensorProduct.map (AlgHom.id R₀ Bf) (integralClosure R₀ K₀).val) w from
      (congrArg Subtype.val hw).symm]
    clear hw z hz
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero ι⟩
    | tmul b y =>
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp y.2
      refine ⟨algebraMap R₀ Bf r * b, ?_⟩
      change (algebraMap R₀ Bf r * b) ⊗ₜ[R₀] (1 : K₀) = b ⊗ₜ y.1
      rw [← Algebra.smul_def, smul_tmul, Algebra.smul_def, mul_one, hr]
    | add w₁ w₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨b₁, hb₁⟩
      rcases ih₂ with ⟨b₂, hb₂⟩
      exact ⟨b₁ + b₂, by rw [map_add, map_add, hb₁, hb₂]⟩
  let hprod := (Algebra.FormallyEtale.iff_exists_algEquiv_prod K₀ E).mp inferInstance
  obtain ⟨I, hIfin, Li, hLfield, hLalg, eProd, _⟩ := hprod
  let : Fintype I := Fintype.ofFinite I
  let : DecidableEq I := Classical.decEq I
  have he_ex : ∀ i : I, ∃ b : Bf, eProd (ι b) = Pi.single i 1 := by
    intro i
    have hidem : (eProd.symm (Pi.single i 1)) ^ 2 = eProd.symm (Pi.single i 1) := by
      apply eProd.injective
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    have hint : IsIntegral Bf (eProd.symm (Pi.single i 1)) := by
      refine ⟨X ^ 2 - X, ?_, by simp [hidem]⟩
      refine Polynomial.monic_X_pow_sub ?_
      exact lt_of_le_of_lt Polynomial.degree_X_le
        (WithBot.coe_lt_coe.mpr (by omega) : ((1 : ℕ) : WithBot ℕ) < ((2 : ℕ) : WithBot ℕ))
    obtain ⟨b, hb⟩ := hint_surj _ hint
    exact ⟨b, by rw [hb, eProd.apply_symm_apply]⟩
  choose e he using he_ex
  have hsum : ∑ i : I, e i = 1 := by
    apply hι_inj; apply eProd.injective
    ext j
    simp [map_sum, he]
  let pf : Ideal Bf := Ideal.map (algebraMap B Bf) p
  have : pf.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) Bf p inferInstance
      (Set.disjoint_left.mpr fun x hx hfk => by
        rcases hx with ⟨k, rfl⟩
        exact hfp (Ideal.IsPrime.mem_of_pow_mem inferInstance k hfk))
  have hex_i : ∃ i₀ : I, e i₀ ∉ pf := by
    by_contra hall
    have h1 : (1 : Bf) ∈ pf := by
      rw [← hsum]
      exact Submodule.sum_mem pf fun i _ => not_not.mp fun hi => hall ⟨i, hi⟩
    exact Ideal.IsPrime.ne_top ‹pf.IsPrime› (Ideal.eq_top_of_isUnit_mem pf h1 isUnit_one)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hker : ∀ b : Bf, eProd (ι b) i₀ = 0 → e i₀ * b = 0 := by
    intro b hb
    apply hι_inj; apply eProd.injective
    ext j
    simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, he]
    by_cases hj : j = i₀
    · subst hj; simp [hb]
    · simp [Pi.single_eq_of_ne hj]
  have hdom_pf : IsDomain (Localization.AtPrime pf) := by
    let _ : Field (Li i₀) := hLfield i₀
    suffices NoZeroDivisors (Localization.AtPrime pf) from
      NoZeroDivisors.to_isDomain (Localization.AtPrime pf)
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq pf.primeCompl x
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq pf.primeCompl y
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
    obtain ⟨⟨u, hu⟩, huab⟩ := hxy
    have hψ : eProd (ι u) i₀ * (eProd (ι a) i₀ * eProd (ι b) i₀) = 0 := by
      have := congrArg (fun z => eProd (ι z) i₀) huab
      simpa [map_mul] using this
    have hu0 : eProd (ι u) i₀ ≠ 0 := by
      intro h0
      have heu : e i₀ * u ∈ pf := by rw [hker u h0]; exact pf.zero_mem
      exact (Ideal.IsPrime.mem_or_mem ‹pf.IsPrime› heu).elim hi₀ hu
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hψ).resolve_left hu0) with ha0 | hb0
    · left
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨e i₀, hi₀⟩, hker a ha0⟩
    · right
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨e i₀, hi₀⟩, hker b hb0⟩
  have hcomp : pf.comap (algebraMap B Bf) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) Bf inferInstance
      (Set.disjoint_left.mpr fun x hx hfk => by
        rcases hx with ⟨k, rfl⟩
        exact hfp (Ideal.IsPrime.mem_of_pow_mem inferInstance k hfk))
  let toL : Localization.AtPrime p →+* Localization.AtPrime pf :=
    IsLocalization.lift (M := p.primeCompl)
      (g := (algebraMap Bf (Localization.AtPrime pf)).comp (algebraMap B Bf))
      (fun s => IsLocalization.map_units (Localization.AtPrime pf)
        (⟨algebraMap B Bf s.1, fun h => s.2 ((SetLike.ext_iff.mp hcomp s.1).mp h)⟩ :
          pf.primeCompl))
  have htoL_inj : Function.Injective toL := by
    intro x y hxy
    have h0 : toL (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices x - y = 0 from sub_eq_zero.mp this
    obtain ⟨a, s, hs⟩ := IsLocalization.exists_mk'_eq p.primeCompl (x - y)
    rw [← hs] at h0 ⊢
    have hmul : toL (algebraMap B _ s.1 * IsLocalization.mk' _ a s) = 0 := by
      rw [map_mul, h0, mul_zero]
    rw [IsLocalization.mk'_spec', IsLocalization.lift_eq] at hmul
    change algebraMap Bf (Localization.AtPrime pf) (algebraMap B Bf a) = 0 at hmul
    rw [IsLocalization.map_eq_zero_iff pf.primeCompl] at hmul
    rcases hmul with ⟨⟨u, hu⟩, hua⟩
    obtain ⟨b, ⟨_, ⟨k, rfl⟩⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) u
    have hbp : b ∉ p := fun hb => hu (by
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact pf.mul_mem_right _ (Ideal.mem_map_of_mem _ hb))
    have hba : algebraMap B Bf (b * a) = 0 := by
      have : IsLocalization.mk' Bf (b * a) (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f) = 0 := by
        rw [← IsLocalization.mk'_one (M := Submonoid.powers f) Bf a,
          ← IsLocalization.mk'_mul, mul_one] at hua
        exact hua
      rw [IsLocalization.mk'_eq_zero_iff] at this
      rcases this with ⟨⟨_, ⟨m, rfl⟩⟩, hfm⟩
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)]
      exact ⟨⟨f ^ m, ⟨m, rfl⟩⟩, hfm⟩
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hba
    rcases hba with ⟨⟨_, ⟨m, rfl⟩⟩, hfm⟩
    have hfmp : f ^ m * b ∉ p :=
      p.primeCompl.mul_mem (p.primeCompl.pow_mem hfp m) hbp
    have hzero : IsLocalization.mk' (Localization.AtPrime p) a s = 0 := by
      rw [IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨f ^ m * b, hfmp⟩, by rwa [mul_assoc]⟩
    exact hzero
  exact Function.Injective.isDomain toL htoL_inj

lemma flat_of_faithfullyFlat_baseChange (R S M : Type u) [CommRing R] [CommRing S] [CommRing M]
    [Algebra R S] [Algebra R M] [Module.FaithfullyFlat R S] [Module.Flat S (S ⊗[R] M)] :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective R S]
  intro x y hxy
  let e1 : S ⊗[R] (M ⊗[R] I) ≃ₗ[R] (S ⊗[R] M) ⊗[S] (S ⊗[R] I) :=
    (TensorProduct.assoc R S M I).symm.trans
      (((AlgebraTensorModule.cancelBaseChange R S S (S ⊗[R] M) I).symm.restrictScalars R).trans
        (LinearEquiv.refl R _))
  let e2 : S ⊗[R] (M ⊗[R] R) ≃ₗ[R] (S ⊗[R] M) ⊗[S] (S ⊗[R] R) :=
    (TensorProduct.assoc R S M R).symm.trans
      ((AlgebraTensorModule.cancelBaseChange R S S (S ⊗[R] M) R).symm.restrictScalars R)
  let jS : S ⊗[R] I →ₗ[S] S ⊗[R] R :=
    AlgebraTensorModule.lTensor S S I.subtype
  have hjS : Function.Injective jS :=
    Module.Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective
  have hjSM : Function.Injective (LinearMap.lTensor (S ⊗[R] M) jS) :=
    Module.Flat.lTensor_preserves_injective_linearMap jS hjS
  have hcomm : ∀ z : S ⊗[R] (M ⊗[R] I),
      e2 (LinearMap.lTensor S (LinearMap.lTensor M I.subtype) z) =
        LinearMap.lTensor (S ⊗[R] M) jS (e1 z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m i => simp [e1, e2, jS]
      | add _ _ ih1 ih2 => rw [tmul_add, map_add, map_add, map_add, map_add, ih1, ih2]
    | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, map_add, ih1, ih2]
  apply e1.injective
  apply hjSM
  rw [← hcomm, ← hcomm, hxy]

lemma isUnit_dualNumber_of_fst_ne_zero {L : Type u} [Field L] {w : DualNumber L}
    (hw : w.fst ≠ 0) : IsUnit w :=
  ⟨{ val := w
     inv := ⟨w.fst⁻¹, -(w.fst⁻¹ * w.snd * w.fst⁻¹)⟩
     val_inv := by
       apply TrivSqZeroExt.ext
       · exact mul_inv_cancel₀ hw
       · change w.fst * -(w.fst⁻¹ * w.snd * w.fst⁻¹) + w.snd * w.fst⁻¹ = 0
         rw [mul_neg, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hw, one_mul, neg_add_cancel]
     inv_val := by
       apply TrivSqZeroExt.ext
       · exact inv_mul_cancel₀ hw
       · change w.fst⁻¹ * w.snd + -(w.fst⁻¹ * w.snd * w.fst⁻¹) * w.fst = 0
         rw [neg_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one, add_neg_cancel] }, rfl⟩

lemma dualNumber_ker_fst_sq_eq_bot (L : Type u) [CommRing L] :
    (RingHom.ker (TrivSqZeroExt.fstHom L L L : DualNumber L →+* L)) ^ 2 = ⊥ := by
  rw [sq, Submodule.eq_bot_iff]
  intro z hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    apply TrivSqZeroExt.ext
    · change x.fst * y.fst = 0; simp [hx]
    · change x.fst * y.snd + x.snd * y.fst = 0; simp [hx, hy]
  · intro a b ha hb; rw [ha, hb, add_zero]

lemma exists_dualNumber_lift_of_transcendental {L : Type u} [Field L] [CharZero L]
    (F : Subfield L) (z : L)
    (htr : ∀ P : Polynomial F, P ≠ 0 → Polynomial.aeval z P ≠ 0) :
    ∃ Φ : L →ₐ[F] DualNumber L,
      (∀ y : L, (Φ y).fst = y) ∧ (Φ z).snd = 1 := by
  let K₁ := FractionRing (Polynomial F)
  have : CharZero F := inferInstance
  have : CharZero (Polynomial F) := inferInstance
  have : CharZero K₁ := charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial F) K₁)
  have : PerfectField K₁ := inferInstance
  let ev₀ : Polynomial F →+* L := (Polynomial.aeval z).toRingHom
  have hev₀_unit : ∀ s : nonZeroDivisors (Polynomial F), IsUnit (ev₀ s) := fun s =>
    IsUnit.mk0 _ (htr s.1 (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
  let ψ : K₁ →+* L := IsLocalization.lift hev₀_unit
  let φ₀ : Polynomial F →+* DualNumber L :=
    { toFun := fun P => ⟨ev₀ P, ev₀ (Polynomial.derivative P)⟩
      map_zero' := TrivSqZeroExt.ext (map_zero ev₀) (by rw [Polynomial.derivative_zero, map_zero]; rfl)
      map_one' := TrivSqZeroExt.ext (map_one ev₀) (by rw [Polynomial.derivative_one, map_zero]; rfl)
      map_add' := fun P Q => TrivSqZeroExt.ext (map_add ev₀ P Q) (by
        change ev₀ (Polynomial.derivative (P + Q)) =
          ev₀ (Polynomial.derivative P) + ev₀ (Polynomial.derivative Q)
        rw [Polynomial.derivative_add, map_add])
      map_mul' := fun P Q => by
        apply TrivSqZeroExt.ext
        · exact map_mul ev₀ P Q
        · change ev₀ (Polynomial.derivative (P * Q)) =
            ev₀ P * ev₀ (Polynomial.derivative Q) + ev₀ (Polynomial.derivative P) * ev₀ Q
          rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm] }
  have hφ₀_unit : ∀ s : nonZeroDivisors (Polynomial F), IsUnit (φ₀ s) := fun s =>
    isUnit_dualNumber_of_fst_ne_zero (htr s.1 (mem_nonZeroDivisors_iff_ne_zero.mp s.2))
  let φ : K₁ →+* DualNumber L := IsLocalization.lift hφ₀_unit
  let algL : Algebra K₁ L := ψ.toAlgebra
  let algD : Algebra K₁ (DualNumber L) := φ.toAlgebra
  let fstA : DualNumber L →ₐ[K₁] L :=
    { toRingHom := (TrivSqZeroExt.fstHom L L L).toRingHom
      commutes' := fun r => by
        obtain ⟨P, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors (Polynomial F)) r
        change ((TrivSqZeroExt.fstHom L L L).toRingHom.comp φ) (IsLocalization.mk' K₁ P s) =
          ψ (IsLocalization.mk' K₁ P s)
        have hcomp : (TrivSqZeroExt.fstHom L L L).toRingHom.comp φ = ψ := by
          apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
          apply Polynomial.ringHom_ext'
          · apply RingHom.ext; intro c
            change (φ (algebraMap (Polynomial F) K₁ (Polynomial.C c))).fst =
              ψ (algebraMap (Polynomial F) K₁ (Polynomial.C c))
            rw [IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl
          · change (φ (algebraMap (Polynomial F) K₁ Polynomial.X)).fst =
              ψ (algebraMap (Polynomial F) K₁ Polynomial.X)
            rw [IsLocalization.lift_eq, IsLocalization.lift_eq]; rfl
        exact DFunLike.congr_fun hcomp _ }
  let I : Ideal (DualNumber L) := RingHom.ker fstA.toRingHom
  have hI : I ^ 2 = ⊥ := dualNumber_ker_fst_sq_eq_bot L
  have hsurj : Function.Surjective fstA := fun y => ⟨TrivSqZeroExt.inl y, rfl⟩
  let qEquiv : (DualNumber L ⧸ I) ≃ₐ[K₁] L := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have : FaithfulSMul K₁ L := (faithfulSMul_iff_algebraMap_injective K₁ L).mpr (algebraMap K₁ L).injective
  obtain ⟨trS, htrS⟩ := exists_isTranscendenceBasis K₁ L
  let K₂ := IntermediateField.adjoin K₁ (Set.range ((↑) : trS → L))
  have : CharZero K₂ := inferInstance
  have : Algebra.IsAlgebraic K₂ L := by
    refine ⟨fun y => ?_⟩
    obtain ⟨p, hp0, hpy⟩ := htrS.isAlgebraic.1 y
    let subToK₂ : Algebra.adjoin K₁ (Set.range ((↑) : trS → L)) →+* K₂ :=
      { toFun := fun w => ⟨w.1, Algebra.adjoin_le (fun t ht =>
          IntermediateField.subset_adjoin K₁ _ ht) w.2⟩
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }
    have hsub_inj : Function.Injective subToK₂ := fun _ _ h => Subtype.ext (congrArg (Subtype.val : K₂ → L) h)
    refine ⟨p.map subToK₂, (Polynomial.map_ne_zero_iff hsub_inj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpy
  have : Algebra.IsSeparable K₂ L := inferInstance
  have : Algebra.FormallySmooth K₁ L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable htrS.1
  obtain ⟨Φ₀, hΦ₀⟩ :=
    Algebra.FormallySmooth.comp_surjective K₁ L I hI qEquiv.symm.toAlgHom
  have hfst : ∀ y : L, (Φ₀ y).fst = y := by
    intro y
    have h := congrArg qEquiv (DFunLike.congr_fun hΦ₀ y)
    change qEquiv (Ideal.Quotient.mk I (Φ₀ y)) = qEquiv (qEquiv.symm y) at h
    rw [qEquiv.apply_symm_apply] at h
    exact h
  have hcommF : ∀ c : F, Φ₀ (c : L) = algebraMap F (DualNumber L) c := by
    intro c
    have hc : (c : L) = ψ (algebraMap (Polynomial F) K₁ (Polynomial.C c)) := by
      rw [IsLocalization.lift_eq]; symm
      exact Polynomial.aeval_C z c
    rw [hc]
    change Φ₀ (algebraMap K₁ L (algebraMap (Polynomial F) K₁ (Polynomial.C c))) = _
    rw [AlgHom.commutes]
    change φ (algebraMap (Polynomial F) K₁ (Polynomial.C c)) = _
    rw [IsLocalization.lift_eq]
    exact TrivSqZeroExt.ext (Polynomial.aeval_C z c) (by change ev₀ (Polynomial.derivative (C c)) = 0; rw [Polynomial.derivative_C, map_zero])
  have hz : (Φ₀ z).snd = 1 := by
    have hzeq : z = ψ (algebraMap (Polynomial F) K₁ Polynomial.X) := by simp [ψ, ev₀]
    rw [hzeq]
    change (Φ₀ (algebraMap K₁ L (algebraMap (Polynomial F) K₁ Polynomial.X))).snd = 1
    rw [AlgHom.commutes]
    change (φ (algebraMap (Polynomial F) K₁ Polynomial.X)).snd = 1
    rw [IsLocalization.lift_eq]
    change ev₀ (Polynomial.derivative Polynomial.X) = 1
    rw [Polynomial.derivative_X, map_one]
  exact ⟨{ toRingHom := Φ₀.toRingHom, commutes' := hcommF }, hfst, hz⟩

lemma poly_aeval_dualNumber {L : Type u} [CommRing L] (P : Polynomial L) (w : DualNumber L) :
    (Polynomial.aeval w P).snd =
      Polynomial.aeval w.fst (Polynomial.derivative P) * w.snd := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul]
  | monomial n c =>
    cases n with
    | zero => simp; rfl
    | succ n =>
      have hpow : ∀ m : ℕ, (w ^ (m + 1)).snd = ((m + 1 : ℕ) : L) * w.fst ^ m * w.snd := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hfst_pow : ∀ k : ℕ, (w ^ k).fst = w.fst ^ k := fun k =>
            map_pow (TrivSqZeroExt.fstHom L L L).toRingHom w k
          rw [pow_succ w (m + 1), DualNumber.snd_mul, ih, hfst_pow]
          push_cast
          ring
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Nat.add_sub_cancel,
        Polynomial.aeval_monomial]
      rw [DualNumber.snd_mul, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, zero_mul, add_zero, hpow, map_mul, map_natCast,
        Nat.cast_add, Nat.cast_one]
      change c * (((n : L) + 1) * w.fst ^ n * w.snd) =
        c * ((n : L) + 1) * w.fst ^ n * w.snd
      ring

lemma map_quotient_isPrime {R : Type u} [CommRing R] (I p : Ideal R) [hp : p.IsPrime]
    (hIp : I ≤ p) : (Ideal.map (Ideal.Quotient.mk I) p).IsPrime := by
  have hcom : (Ideal.map (Ideal.Quotient.mk I) p).comap (Ideal.Quotient.mk I) = p := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    have : y + (x - y) = x := add_sub_cancel y x
    rw [← this]; exact p.add_mem hy (hIp (Ideal.Quotient.eq.mp hyx.symm))
  refine ⟨fun htop => hp.ne_top ?_, fun {a b} hab => ?_⟩
  · rw [← hcom, htop]; rfl
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hxy : x * y ∈ p := by rw [← hcom]; exact hab
    exact (hp.mem_or_mem hxy).imp (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)

lemma quotient_span_atPrime_equiv {R : Type u} [CommRing R] (r : R)
    (p : Ideal R) [p.IsPrime] (hr : r ∈ p) :
    ∀ (_ : (Ideal.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R))) p).IsPrime),
    Nonempty
      ((Localization.AtPrime p ⧸
          Ideal.span ({algebraMap R (Localization.AtPrime p) r} : Set (Localization.AtPrime p)))
        ≃+* Localization.AtPrime
          (Ideal.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R))) p)) := by
  intro _
  let Rbar := R ⧸ Ideal.span ({r} : Set R)
  let pbar : Ideal Rbar := Ideal.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R))) p
  have : pbar.IsPrime := map_quotient_isPrime _ p (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| hr)
  let mkR : R →+* Rbar := Ideal.Quotient.mk (Ideal.span ({r} : Set R))
  let Iloc : Ideal (Localization.AtPrime p) :=
    Ideal.span ({algebraMap R (Localization.AtPrime p) r} : Set (Localization.AtPrime p))
  have hcomap : pbar.comap mkR = p := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective mkR Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hsub : x - y ∈ Ideal.span ({r} : Set R) :=
        Ideal.Quotient.eq.mp hyx.symm
      rw [Ideal.mem_span_singleton] at hsub
      rcases hsub with ⟨c, hc⟩
      have : x = y + r * c := by linear_combination hc
      rw [this]
      exact p.add_mem hy (p.mul_mem_right c hr)
    · intro hx; exact ⟨x, hx, rfl⟩
  let toF₀ : R →+* Localization.AtPrime pbar := (algebraMap Rbar _).comp mkR
  have htoF₀ : ∀ s : p.primeCompl, IsUnit (toF₀ s) := fun s =>
    IsLocalization.map_units (Localization.AtPrime pbar)
      (⟨mkR s.1, fun hs => s.2 ((SetLike.ext_iff.mp hcomap s.1).mp hs)⟩ : pbar.primeCompl)
  let toF₁ : Localization.AtPrime p →+* Localization.AtPrime pbar := IsLocalization.lift htoF₀
  let toF : (Localization.AtPrime p ⧸ Iloc) →+* Localization.AtPrime pbar :=
    Ideal.Quotient.lift Iloc toF₁ (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [map_mul, IsLocalization.lift_eq]
      have : mkR r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp [toF₀, this])
  let invF₀ : Rbar →+* (Localization.AtPrime p ⧸ Iloc) :=
    Ideal.Quotient.lift (Ideal.span ({r} : Set R))
      ((Ideal.Quotient.mk Iloc).comp (algebraMap R (Localization.AtPrime p))) (by
        intro x hx
        rw [Ideal.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        simp only [RingHom.comp_apply, map_mul]
        have : Ideal.Quotient.mk Iloc (algebraMap R (Localization.AtPrime p) r) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [this, zero_mul])
  have hinvF₀ : ∀ s : pbar.primeCompl, IsUnit (invF₀ s) := by
    rintro ⟨sbar, hsbar⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective sbar
    have hsp : s ∉ p := fun h => hsbar ((SetLike.ext_iff.mp hcomap s).mpr h)
    exact IsUnit.map (Ideal.Quotient.mk Iloc)
      (IsLocalization.map_units (Localization.AtPrime p) (⟨s, hsp⟩ : p.primeCompl))
  let invF : Localization.AtPrime pbar →+* (Localization.AtPrime p ⧸ Iloc) :=
    IsLocalization.lift hinvF₀
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
      have hs : toF₁ (algebraMap R _ s.1) = algebraMap Rbar _ (mkR s.1) :=
        IsLocalization.lift_eq htoF₀ s.1
      have hmul : toF₁ (IsLocalization.mk' _ a s) =
          IsLocalization.mk' (Localization.AtPrime pbar) (mkR a)
            (⟨mkR s.1, fun h => s.2 ((SetLike.ext_iff.mp hcomap s.1).mp h)⟩ : pbar.primeCompl) := by
        rw [IsLocalization.eq_mk'_iff_mul_eq, ← hs, ← map_mul, IsLocalization.mk'_spec,
          IsLocalization.lift_eq]; rfl
      change invF (toF₁ (IsLocalization.mk' _ a s)) =
        Ideal.Quotient.mk Iloc (IsLocalization.mk' _ a s)
      rw [hmul, IsLocalization.lift_mk'_spec]
      change Ideal.Quotient.mk Iloc (algebraMap R _ a) =
        Ideal.Quotient.mk Iloc (algebraMap R _ s.1) *
          Ideal.Quotient.mk Iloc (IsLocalization.mk' _ a s)
      rw [← map_mul, IsLocalization.mk'_spec']
    right_inv := fun z => by
      obtain ⟨abar, ⟨sbar, hsbar⟩, rfl⟩ := IsLocalization.exists_mk'_eq pbar.primeCompl z
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective sbar
      let sbar : pbar.primeCompl := ⟨mkR s, hsbar⟩
      have hsp : s ∉ p := fun h => sbar.2 ((SetLike.ext_iff.mp hcomap s).mpr h)
      let sp : p.primeCompl := ⟨s, hsp⟩
      have hinv_mk : invF (IsLocalization.mk' (Localization.AtPrime pbar) (mkR a) sbar) =
          Ideal.Quotient.mk Iloc (IsLocalization.mk' (Localization.AtPrime p) a sp) := by
        rw [IsLocalization.lift_mk'_spec]
        change Ideal.Quotient.mk Iloc (algebraMap R _ a) =
          Ideal.Quotient.mk Iloc (algebraMap R _ sp.1) *
            Ideal.Quotient.mk Iloc (IsLocalization.mk' _ a sp)
        rw [← map_mul, IsLocalization.mk'_spec']
      rw [hinv_mk]
      change toF₁ (IsLocalization.mk' (Localization.AtPrime p) a sp) = _
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      have hs : algebraMap Rbar (Localization.AtPrime pbar) sbar.1 =
          toF₁ (algebraMap R _ s) := (IsLocalization.lift_eq htoF₀ s).symm
      rw [hs, ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]; rfl
    map_mul' := map_mul toF
    map_add' := map_add toF }⟩

lemma quotient_span_atPrime_injective
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (tA : A) (q₀ : Ideal A) [q₀.IsPrime] (p₀ : Ideal B) [p₀.IsPrime]
    (hpq : p₀.comap (algebraMap A B) = q₀) (htq : tA ∈ q₀)
    (hflat_loc :
      let Abar := A ⧸ Ideal.span ({tA} : Set A)
      let Bbar := B ⧸ Ideal.span ({algebraMap A B tA} : Set B)
      let qbar : Ideal Abar := Ideal.map (Ideal.Quotient.mk _) q₀
      let pbar : Ideal Bbar := Ideal.map (Ideal.Quotient.mk _) p₀
      let fbar : Abar →+* Bbar :=
        Ideal.quotientMap (Ideal.span ({algebraMap A B tA} : Set B)) (algebraMap A B)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
      letI : Algebra Abar Bbar := fbar.toAlgebra
      ∀ [qbar.IsPrime] [pbar.IsPrime] (hcom : pbar.comap fbar = qbar),
        letI : Algebra (Localization.AtPrime qbar) (Localization.AtPrime pbar) :=
          (Localization.localRingHom qbar pbar fbar hcom.symm).toAlgebra
        Function.Injective (algebraMap (Localization.AtPrime qbar) (Localization.AtPrime pbar)))
    (a : Localization.AtPrime q₀)
    (hdvd : algebraMap A (Localization.AtPrime p₀) tA ∣
      Localization.localRingHom q₀ p₀ (algebraMap A B) hpq.symm a) :
    algebraMap A (Localization.AtPrime q₀) tA ∣ a := by
  let Abar := A ⧸ Ideal.span ({tA} : Set A)
  let Bbar := B ⧸ Ideal.span ({algebraMap A B tA} : Set B)
  let mkA : A →+* Abar := Ideal.Quotient.mk _
  let mkB : B →+* Bbar := Ideal.Quotient.mk _
  let qbar : Ideal Abar := Ideal.map mkA q₀
  let pbar : Ideal Bbar := Ideal.map mkB p₀
  have htp : algebraMap A B tA ∈ p₀ := by rw [← hpq] at htq; exact htq
  have hqb : qbar.IsPrime :=
    map_quotient_isPrime _ q₀ (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| htq)
  have hpb : pbar.IsPrime :=
    map_quotient_isPrime _ p₀ (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| htp)
  let fbar : Abar →+* Bbar :=
    Ideal.quotientMap _ (algebraMap A B)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
  have hqb_comap : qbar.comap mkA = q₀ := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective mkA Ideal.Quotient.mk_surjective]
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hyx.symm) with ⟨c, hc⟩
    have : x = y + tA * c := by linear_combination hc
    rw [this]; exact q₀.add_mem hy (q₀.mul_mem_right c htq)
  have hpb_comap : pbar.comap mkB = p₀ := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective mkB Ideal.Quotient.mk_surjective]
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hyx.symm) with ⟨c, hc⟩
    have : x = y + algebraMap A B tA * c := by linear_combination hc
    rw [this]; exact p₀.add_mem hy (p₀.mul_mem_right c htp)
  have hcom : pbar.comap fbar = qbar := by
    ext xbar
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
    change mkB (algebraMap A B x) ∈ pbar ↔ mkA x ∈ qbar
    change algebraMap A B x ∈ pbar.comap mkB ↔ x ∈ qbar.comap mkA
    rw [hpb_comap, hqb_comap, ← hpq, Ideal.mem_comap]
  have hinj := @hflat_loc hqb hpb hcom
  obtain ⟨a₀, s₀, ha₀⟩ := IsLocalization.exists_mk'_eq q₀.primeCompl a
  have hdvd' : algebraMap A (Localization.AtPrime p₀) tA ∣
      Localization.localRingHom q₀ p₀ (algebraMap A B) hpq.symm
        (IsLocalization.mk' (Localization.AtPrime q₀) a₀ s₀) := by rwa [ha₀]
  clear hdvd; rename' hdvd' => hdvd
  rw [← ha₀]; clear ha₀ a
  let sb : qbar.primeCompl :=
    ⟨mkA s₀.1, fun h => s₀.2 ((SetLike.ext_iff.mp hqb_comap s₀.1).mp h)⟩
  have himg0 :
      Localization.localRingHom qbar pbar fbar hcom.symm
        (IsLocalization.mk' (Localization.AtPrime qbar) (mkA a₀) sb) = 0 := by
    rcases hdvd with ⟨c, hc⟩
    rw [Localization.localRingHom_mk'] at hc ⊢
    obtain ⟨c₀, u₀, rfl⟩ := IsLocalization.exists_mk'_eq p₀.primeCompl c
    have htA_eq : algebraMap A (Localization.AtPrime p₀) tA =
        algebraMap B (Localization.AtPrime p₀) (algebraMap A B tA) := rfl
    rw [htA_eq] at hc
    rw [← IsLocalization.mk'_one (M := p₀.primeCompl) (Localization.AtPrime p₀)
      (algebraMap A B tA), ← IsLocalization.mk'_mul, one_mul, IsLocalization.eq] at hc
    rcases hc with ⟨⟨v₀, hv₀⟩, hv_eq⟩
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨mkB (u₀.1 * v₀), fun h =>
      (p₀.primeCompl.mul_mem u₀.2 hv₀) ((SetLike.ext_iff.mp hpb_comap _).mp h)⟩, ?_⟩
    change mkB ((u₀.1 * v₀) * algebraMap A B a₀) = 0
    have hmul : (u₀.1 * v₀) * algebraMap A B a₀ =
        algebraMap A B tA * (v₀ * c₀ * algebraMap A B s₀.1) := by
      linear_combination hv_eq
    rw [hmul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨_, rfl⟩
  have hmk0 : IsLocalization.mk' (Localization.AtPrime qbar) (mkA a₀) sb = 0 :=
    hinj (by rw [map_zero]; exact himg0)
  rw [IsLocalization.mk'_eq_zero_iff] at hmk0
  rcases hmk0 with ⟨⟨wbar, hwbar⟩, hwa⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective wbar
  have hwp : w ∉ q₀ := fun h => hwbar ((by rw [← hqb_comap] at h; exact h))
  change mkA (w * a₀) = 0 at hwa
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hwa
  rcases hwa with ⟨d, hd⟩
  refine ⟨IsLocalization.mk' (Localization.AtPrime q₀) d
    ⟨w * s₀.1, q₀.primeCompl.mul_mem hwp s₀.2⟩, ?_⟩
  rw [← IsLocalization.mk'_one (M := q₀.primeCompl) (Localization.AtPrime q₀) tA,
    ← IsLocalization.mk'_mul, one_mul]
  apply IsLocalization.mk'_eq_of_eq
  dsimp only
  linear_combination -s₀.1 * hd

lemma smooth_mod_t (K : Type u) [Field K] (B : Type u) [CommRing B]
    [Algebra K B] [Algebra (BaseRing K) B] [IsScalarTower K (BaseRing K) B]
    [Algebra.Smooth (BaseRing K) B] :
    Algebra.Smooth K (B ⧸ Ideal.span ({algebraMap (BaseRing K) B X} : Set B)) := by
  let I : Ideal B := Ideal.span ({algebraMap (BaseRing K) B X} : Set B)
  let algK : Algebra (BaseRing K) K := (Polynomial.aeval (0 : K)).toRingHom.toAlgebra
  have : IsScalarTower K (BaseRing K) K :=
    IsScalarTower.of_algebraMap_eq fun c => by
      symm; exact Polynomial.aeval_C (0 : K) c
  have : Algebra.Smooth K (K ⊗[BaseRing K] B) :=
    Algebra.Smooth.baseChange (R := BaseRing K) (A := B) (B := K)
  let toF : K ⊗[BaseRing K] B →ₐ[K] B ⧸ I :=
    { toRingHom :=
        (Algebra.TensorProduct.lift
          { toRingHom := algebraMap K (B ⧸ I)
            commutes' := fun p => by
              change algebraMap K (B ⧸ I) (Polynomial.aeval (0 : K) p) =
                Ideal.Quotient.mk I (algebraMap (BaseRing K) B p)
              induction p using Polynomial.induction_on' with
              | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
              | monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                  map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
                cases n with
                | zero =>
                  simp only [pow_zero, mul_one]
                  have hC : algebraMap (BaseRing K) B (Polynomial.C c) = algebraMap K B c :=
                    (IsScalarTower.algebraMap_apply K (BaseRing K) B c).symm
                  change algebraMap K (B ⧸ I) c =
                    Ideal.Quotient.mk I (algebraMap (BaseRing K) B (Polynomial.C c))
                  rw [hC]; rfl
                | succ n =>
                  have ht0 : Ideal.Quotient.mk I (algebraMap (BaseRing K) B X) = 0 :=
                    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
                  simp [zero_pow (Nat.succ_ne_zero n), ht0] }
          (Ideal.Quotient.mkₐ (BaseRing K) I)
          (fun _ _ => Commute.all _ _)).toRingHom
      commutes' := fun c => by
        change algebraMap K (B ⧸ I) c * 1 = algebraMap K (B ⧸ I) c
        exact mul_one _ }
  let invF : (B ⧸ I) →ₐ[K] K ⊗[BaseRing K] B :=
    Ideal.Quotient.liftₐ I
      ((Algebra.TensorProduct.includeRight (R := BaseRing K) (A := K) (B := B)).restrictScalars K)
      (by
        intro b hb
        rw [Ideal.mem_span_singleton] at hb
        rcases hb with ⟨d, rfl⟩
        change (1 : K) ⊗ₜ[BaseRing K] (algebraMap (BaseRing K) B X * d) = 0
        rw [← Algebra.smul_def, tmul_smul, smul_tmul']
        have : (X : BaseRing K) • (1 : K) = 0 := by
          change Polynomial.aeval (0 : K) X * 1 = 0; simp
        rw [this, zero_tmul])
  let e : K ⊗[BaseRing K] B ≃ₐ[K] B ⧸ I :=
    AlgEquiv.ofAlgHom toF invF
      (AlgHom.ext fun x => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change toF (1 ⊗ₜ b) = Ideal.Quotient.mk I b
        change (algebraMap K (B ⧸ I) 1) * Ideal.Quotient.mk I b = _
        rw [map_one, one_mul])
      (AlgHom.ext fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul c b =>
          change (1 : K) ⊗ₜ[BaseRing K] (algebraMap K B c * b) = c ⊗ₜ b
          rw [show algebraMap K B c = algebraMap (BaseRing K) B (Polynomial.C c) from
            IsScalarTower.algebraMap_apply K (BaseRing K) B c,
            ← Algebra.smul_def, ← smul_tmul]
          congr 1
          change Polynomial.aeval (0 : K) (Polynomial.C c) * 1 = c
          simp
        | add _ _ ih1 ih2 => simp [map_add, ih1, ih2])
  exact Algebra.Smooth.of_equiv e

lemma flat_quot_mod_t {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    [Module.Flat A C] (tA : A) :
    let Abar := A ⧸ Ideal.span ({tA} : Set A)
    let Cbar := C ⧸ Ideal.span ({algebraMap A C tA} : Set C)
    let fbar : Abar →+* Cbar :=
      Ideal.quotientMap _ (algebraMap A C)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
    letI : Algebra Abar Cbar := fbar.toAlgebra
    Module.Flat Abar Cbar := by
  let Abar := A ⧸ Ideal.span ({tA} : Set A)
  let Cbar := C ⧸ Ideal.span ({algebraMap A C tA} : Set C)
  let fbar : Abar →+* Cbar :=
    Ideal.quotientMap _ (algebraMap A C)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
  let : Algebra Abar Cbar := fbar.toAlgebra
  have : Module.Flat Abar (Abar ⊗[A] C) := Module.Flat.baseChange A Abar C
  have : IsScalarTower A Abar Cbar := IsScalarTower.of_algebraMap_eq' rfl
  let cToCbar : C →ₐ[A] Cbar :=
    { toRingHom := Ideal.Quotient.mk _, commutes' := fun _ => rfl }
  let toFalg : Abar ⊗[A] C →ₐ[Abar] Cbar :=
    Algebra.TensorProduct.lift (Algebra.ofId Abar Cbar) cToCbar (fun _ _ => Commute.all _ _)
  let toF : Abar ⊗[A] C →ₗ[Abar] Cbar := toFalg.toLinearMap
  let invF : Cbar →+* Abar ⊗[A] C :=
    Ideal.Quotient.lift _ ((Algebra.TensorProduct.includeRight (R := A) (A := Abar) (B := C)).toRingHom)
      (by
        intro c hc
        rw [Ideal.mem_span_singleton] at hc
        rcases hc with ⟨d, rfl⟩
        change (1 : Abar) ⊗ₜ[A] (algebraMap A C tA * d) = 0
        rw [← Algebra.smul_def, ← smul_tmul, Algebra.smul_def, mul_one]
        have ht0 : (algebraMap A Abar tA) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [ht0, zero_tmul])
  have hli : Function.LeftInverse invF toF := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [toF]
    | tmul r c =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change invF (Ideal.Quotient.mk _ (algebraMap A C a * c)) = _
      change (1 : Abar) ⊗ₜ[A] (algebraMap A C a * c) = _
      rw [← Algebra.smul_def, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
      rfl
    | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  have hri : Function.RightInverse invF toF := fun z => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    change toFalg ((1 : Abar) ⊗ₜ[A] c) = cToCbar c
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective toF ⟨hli.injective, hri.surjective⟩).symm

lemma tmul_split {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (a : A) (b : B) :
    (a ⊗ₜ[R] b : A ⊗[R] B) = (a ⊗ₜ[R] 1) * (1 ⊗ₜ[R] b) :=
  ((Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).trans (by rw [mul_one, one_mul])).symm

noncomputable def tensorRingHom {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (fA : A →+* T) (fB : B →+* T)
    (hcomm : ∀ r : R, fA (algebraMap R A r) = fB (algebraMap R B r)) :
    A ⊗[R] B →+* T :=
  let _ : Algebra R T := RingHom.toAlgebra (fA.comp (algebraMap R A))
  (Algebra.TensorProduct.lift
    ({ toRingHom := fA, commutes' := fun _ => rfl } : A →ₐ[R] T)
    ({ toRingHom := fB, commutes' := fun r => (hcomm r).symm } : B →ₐ[R] T)
    (fun _ _ => Commute.all _ _)).toRingHom

lemma tensorRingHom_tmul {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing T] [Algebra R A] [Algebra R B]
    (fA : A →+* T) (fB : B →+* T)
    (hcomm : ∀ r : R, fA (algebraMap R A r) = fB (algebraMap R B r)) (a : A) (b : B) :
    tensorRingHom fA fB hcomm (a ⊗ₜ[R] b) = fA a * fB b := rfl

lemma flat_specialFiber_tensor (K : Type u) [Field K] [CharZero K]
    (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra (BaseRing K) C]
    [Algebra A B] [Algebra A C]
    [IsScalarTower (BaseRing K) A B] [IsScalarTower (BaseRing K) A C]
    (ψ : C ⊗[BaseRing K] AutRing K →ₐ[C] C ⊗[A] B)
    (algCB : Algebra (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B))
    (halgCB : ∀ z, @algebraMap _ _ _ _ algCB z = ψ z)
    (hflatψ : @Module.Flat (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) _ _ algCB.toModule) :
    let tA := algebraMap (BaseRing K) A X
    let Abar := A ⧸ Ideal.span ({tA} : Set A)
    let Bbar := B ⧸ Ideal.span ({algebraMap A B tA} : Set B)
    let Cbar := C ⧸ Ideal.span ({algebraMap A C tA} : Set C)
    let fAB : Abar →+* Bbar :=
      Ideal.quotientMap _ (algebraMap A B)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
    let fAC : Abar →+* Cbar :=
      Ideal.quotientMap _ (algebraMap A C)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
    letI : Algebra Abar Bbar := fAB.toAlgebra
    letI : Algebra Abar Cbar := fAC.toAlgebra
    Module.Flat Cbar (Cbar ⊗[Abar] Bbar) := by
  let tA := algebraMap (BaseRing K) A X
  let Abar := A ⧸ Ideal.span ({tA} : Set A)
  let Bbar := B ⧸ Ideal.span ({algebraMap A B tA} : Set B)
  let Cbar := C ⧸ Ideal.span ({algebraMap A C tA} : Set C)
  let fAB : Abar →+* Bbar :=
    Ideal.quotientMap _ (algebraMap A B)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
  let fAC : Abar →+* Cbar :=
    Ideal.quotientMap _ (algebraMap A C)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
  let : Algebra Abar Bbar := fAB.toAlgebra
  let : Algebra Abar Cbar := fAC.toAlgebra
  let _ : Algebra (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) := algCB
  have : Module.Flat (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) := hflatψ
  let _ : Algebra K C := ((algebraMap (BaseRing K) C).comp Polynomial.C).toAlgebra
  have : IsScalarTower K (BaseRing K) C :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K (BaseRing K) Cbar := inferInstance
  have : IsScalarTower (BaseRing K) C Cbar := inferInstance
  have htCbar : algebraMap (BaseRing K) Cbar X = 0 := by
    change Ideal.Quotient.mk (Ideal.span ({algebraMap A C tA} : Set C))
      (algebraMap (BaseRing K) C X) = 0
    rw [IsScalarTower.algebraMap_apply (BaseRing K) A C X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have : Module.Flat Cbar (Cbar ⊗[BaseRing K] AutRing K) :=
    specialFiberAut_flat K Cbar htCbar
  let Gbar := Cbar ⊗[BaseRing K] AutRing K
  let gmap : C ⊗[BaseRing K] AutRing K →+* Gbar :=
    (Algebra.TensorProduct.map (Algebra.ofId C Cbar)
      (AlgHom.id (BaseRing K) (AutRing K))).toRingHom
  let : Algebra (C ⊗[BaseRing K] AutRing K) Gbar := RingHom.toAlgebra gmap
  have : IsScalarTower C (C ⊗[BaseRing K] AutRing K) Gbar :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Cbar Gbar Gbar :=
    ⟨fun a b c => Algebra.smul_mul_assoc a b c⟩
  have : IsScalarTower Cbar Gbar (Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B)) :=
    ⟨fun r g z => by
      let T0 := Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B)
      induction z using TensorProduct.induction_on with
      | zero =>
        rw [smul_zero (r • g) (A := T0), smul_zero g (A := T0), smul_zero r (A := T0)]
      | tmul g' w =>
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, smul_eq_mul, smul_mul_assoc]
      | add x y h1 h2 =>
        exact (smul_add (r • g) x y).trans ((congrArg₂ (· + ·) h1 h2).trans
          ((smul_add r (g • x) (g • y)).symm.trans (congrArg (r • ·) (smul_add g x y).symm)))⟩
  have : Module.Flat Gbar (Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B)) :=
    Module.Flat.baseChange (C ⊗[BaseRing K] AutRing K) Gbar (C ⊗[A] B)
  have : Module.Flat Cbar (Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B)) :=
    Module.Flat.trans Cbar Gbar _
  let qCB : C ⊗[A] B →+* Cbar ⊗[Abar] Bbar :=
    (Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := Abar) (A := Cbar) (B := Bbar)).comp
        { toRingHom := Ideal.Quotient.mk _, commutes' := fun _ => rfl })
      { toRingHom :=
          ((Algebra.TensorProduct.includeRight (R := Abar) (A := Cbar) (B := Bbar)).toRingHom).comp
            (Ideal.Quotient.mk _)
        commutes' := fun a => by
          let abar : Abar := Ideal.Quotient.mk _ a
          have hB : fAB abar = abar • (1 : Bbar) := (mul_one (fAB abar)).symm
          have hC : fAC abar = abar • (1 : Cbar) := (mul_one (fAC abar)).symm
          change (1 : Cbar) ⊗ₜ[Abar] fAB abar = fAC abar ⊗ₜ[Abar] (1 : Bbar)
          rw [hB, hC, tmul_smul, smul_tmul'] }
      (fun _ _ => Commute.all _ _)).toRingHom
  let qG : Gbar →+* Cbar ⊗[Abar] Bbar :=
    (Algebra.TensorProduct.lift
      ({ toRingHom := Algebra.TensorProduct.includeLeftRingHom
         commutes' := fun _ => rfl } : Cbar →ₐ[BaseRing K] Cbar ⊗[Abar] Bbar)
      { toRingHom := qCB.comp (ψ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
        commutes' := fun r => by
          change qCB (ψ (1 ⊗ₜ algebraMap (BaseRing K) (AutRing K) r)) =
            (algebraMap (BaseRing K) Cbar r) ⊗ₜ[Abar] (1 : Bbar)
          have h1 : (1 : C) ⊗ₜ[BaseRing K] algebraMap (BaseRing K) (AutRing K) r =
              algebraMap C (C ⊗[BaseRing K] AutRing K) (algebraMap (BaseRing K) C r) := by
            rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]; rfl
          rw [h1, AlgHom.commutes]
          have hq1 : qCB (algebraMap C (C ⊗[A] B) (algebraMap (BaseRing K) C r)) =
              (Ideal.Quotient.mk _ (algebraMap (BaseRing K) C r) : Cbar) ⊗ₜ[Abar] (1 : Bbar) := by
            let c0 := algebraMap (BaseRing K) C r
            change ((Ideal.Quotient.mk _ c0 : Cbar) ⊗ₜ[Abar] (1 : Bbar)) * (1 ⊗ₜ 1) = _
            exact mul_one _
          rw [hq1]; rfl }
      (fun _ _ => Commute.all _ _)).toRingHom
  let : Algebra (C ⊗[BaseRing K] AutRing K) (Cbar ⊗[Abar] Bbar) :=
    RingHom.toAlgebra (qCB.comp ψ.toRingHom)
  let qG_alg : Gbar →ₐ[C ⊗[BaseRing K] AutRing K] Cbar ⊗[Abar] Bbar :=
      { toRingHom := qG
        commutes' := fun (z : C ⊗[BaseRing K] AutRing K) => by
          induction z using TensorProduct.induction_on with
          | zero =>
            change qG (gmap 0) = qCB (ψ 0)
            rw [map_zero, qG.map_zero, map_zero, qCB.map_zero]
          | tmul c g =>
            change qG ((algebraMap C Cbar c) ⊗ₜ[BaseRing K] g) = qCB (ψ (c ⊗ₜ[BaseRing K] g))
            have hc : (c ⊗ₜ[BaseRing K] g : C ⊗[BaseRing K] AutRing K) =
                (c ⊗ₜ[BaseRing K] 1) * (1 ⊗ₜ[BaseRing K] g) := tmul_split c g
            have hc' : ((algebraMap C Cbar c) ⊗ₜ[BaseRing K] g : Gbar) =
                ((algebraMap C Cbar c) ⊗ₜ[BaseRing K] 1) * (1 ⊗ₜ[BaseRing K] g) :=
              tmul_split (algebraMap C Cbar c) g
            have hL : qG ((algebraMap C Cbar c) ⊗ₜ[BaseRing K] 1) = qCB (ψ (c ⊗ₜ[BaseRing K] 1)) := by
              have hψc : ψ (c ⊗ₜ[BaseRing K] 1) = c ⊗ₜ[A] 1 := AlgHom.commutes ψ c
              have hq1 : qG ((algebraMap C Cbar c) ⊗ₜ[BaseRing K] 1) =
                  (algebraMap C Cbar c) ⊗ₜ[Abar] (1 : Bbar) :=
                (Algebra.TensorProduct.lift_tmul _ _ _ (algebraMap C Cbar c) 1).trans
                  ((congrArg (_ * ·) (map_one _)).trans (mul_one _))
              have hq2 : qCB (c ⊗ₜ[A] 1) = (algebraMap C Cbar c) ⊗ₜ[Abar] (1 : Bbar) :=
                (Algebra.TensorProduct.lift_tmul _ _ _ c 1).trans
                  ((congrArg (_ * ·) (map_one _)).trans (mul_one _))
              rw [hψc, hq1, hq2]
            have hR : qG (1 ⊗ₜ[BaseRing K] g) = qCB (ψ (1 ⊗ₜ[BaseRing K] g)) :=
              (Algebra.TensorProduct.lift_tmul _ _ _ 1 g).trans (one_mul _)
            exact (congrArg qG hc').trans ((qG.map_mul _ _).trans
              ((congrArg₂ (· * ·) hL hR).trans
                ((qCB.map_mul _ _).symm.trans (congrArg qCB ((ψ.map_mul _ _).symm.trans
                  (congrArg ψ hc.symm))))))
          | add x y ih1 ih2 =>
            change qG (gmap (x + y)) = qCB (ψ (x + y))
            rw [map_add, qG.map_add, map_add, qCB.map_add]
            exact congrArg₂ (· + ·) ih1 ih2 }
  let qCB_alg : C ⊗[A] B →ₐ[C ⊗[BaseRing K] AutRing K] Cbar ⊗[Abar] Bbar :=
    { toRingHom := qCB, commutes' := fun z => congrArg qCB (halgCB z) }
  let toF_alg : Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B) →+* Cbar ⊗[Abar] Bbar :=
    (Algebra.TensorProduct.lift qG_alg qCB_alg (fun _ _ => Commute.all _ _)).toRingHom
  have htoF_tmul : ∀ (g : Gbar) (w : C ⊗[A] B), toF_alg (g ⊗ₜ w) = qG g * qCB w :=
    fun g w => Algebra.TensorProduct.lift_tmul qG_alg qCB_alg _ g w
  have hqG_left : ∀ r : Cbar, qG (r ⊗ₜ[BaseRing K] 1) = r ⊗ₜ[Abar] 1 := fun r =>
    (Algebra.TensorProduct.lift_tmul _ _ _ r 1).trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _))
  let toF : Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B) →ₗ[Cbar] Cbar ⊗[Abar] Bbar :=
    { toFun := toF_alg
      map_add' := toF_alg.map_add
      map_smul' := fun r z => by
        induction z using TensorProduct.induction_on with
        | zero => rw [smul_zero, toF_alg.map_zero, smul_zero]
        | tmul g w =>
          have hrhs : (RingHom.id Cbar) r • toF_alg (g ⊗ₜ w) = (r ⊗ₜ[Abar] 1) * toF_alg (g ⊗ₜ w) :=
            Algebra.smul_def r (toF_alg (g ⊗ₜ w))
          rw [TensorProduct.smul_tmul', Algebra.smul_def r g, hrhs]
          change toF_alg (((r ⊗ₜ[BaseRing K] 1 : Gbar) * g) ⊗ₜ w) =
            (r ⊗ₜ[Abar] 1) * toF_alg (g ⊗ₜ w)
          rw [htoF_tmul, htoF_tmul, qG.map_mul, hqG_left r, mul_assoc]
        | add x y ih1 ih2 =>
          rw [smul_add, toF_alg.map_add, ih1, ih2, ← smul_add, ← toF_alg.map_add] }
  let invC : Cbar →+* Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B) :=
    Algebra.TensorProduct.includeLeftRingHom.comp Algebra.TensorProduct.includeLeftRingHom
  let invB : Bbar →+* Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B) :=
    Ideal.Quotient.lift _
      (Algebra.TensorProduct.includeRight.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
      (by
        intro b hb
        rw [Ideal.mem_span_singleton] at hb
        rcases hb with ⟨d, rfl⟩
        change (1 : Gbar) ⊗ₜ[C ⊗[BaseRing K] AutRing K]
          ((1 : C) ⊗ₜ[A] (algebraMap A B tA * d)) = 0
        have hstep : (1 : C) ⊗ₜ[A] (algebraMap A B tA * d) =
            (algebraMap A C tA) ⊗ₜ[A] d := by
          rw [← Algebra.smul_def, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
        have hstep2 : (algebraMap A C tA) ⊗ₜ[A] d =
            ψ (algebraMap C _ (algebraMap A C tA)) * (1 ⊗ₜ d) := by
          rw [AlgHom.commutes]; simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hstep, hstep2, ← halgCB, ← Algebra.smul_def, ← smul_tmul]
        have hzero : algebraMap C (C ⊗[BaseRing K] AutRing K) (algebraMap A C tA) • (1 : Gbar) =
            0 := by
          change gmap ((algebraMap A C tA) ⊗ₜ[BaseRing K] (1 : AutRing K)) * 1 = 0
          rw [mul_one]
          change (algebraMap C Cbar (algebraMap A C tA)) ⊗ₜ[BaseRing K] (1 : AutRing K) = 0
          have : algebraMap C Cbar (algebraMap A C tA) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [this, zero_tmul]
        rw [hzero, zero_tmul])
  have hinvB_comm : ∀ abar : Abar, invB (algebraMap Abar Bbar abar) = invC (fAC abar) := by
    intro abar
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective abar
    rw [← ha]
    change (1 : Gbar) ⊗ₜ[C ⊗[BaseRing K] AutRing K] ((1 : C) ⊗ₜ[A] algebraMap A B a) =
      ((algebraMap C Cbar (algebraMap A C a)) ⊗ₜ[BaseRing K] (1 : AutRing K)) ⊗ₜ[C ⊗[BaseRing K] AutRing K]
        (1 : C ⊗[A] B)
    have h1' : (1 : C) ⊗ₜ[A] algebraMap A B a =
        (algebraMap C (C ⊗[BaseRing K] AutRing K) (algebraMap A C a)) • (1 : C ⊗[A] B) := by
      rw [Algebra.smul_def, mul_one, halgCB, AlgHom.commutes ψ (algebraMap A C a)]
      have hcb : (1 : C) ⊗ₜ[A] algebraMap A B a = (algebraMap A C a) ⊗ₜ[A] (1 : B) := by
        rw [Algebra.algebraMap_eq_smul_one a, ← smul_tmul, Algebra.smul_def, mul_one]
      exact hcb
    rw [h1', ← smul_tmul]
    refine congrArg (· ⊗ₜ (1 : C ⊗[A] B)) ?_
    change gmap ((algebraMap A C a) ⊗ₜ[BaseRing K] (1 : AutRing K)) * 1 = _
    exact mul_one _
  let invF0 := @tensorRingHom Abar Cbar Bbar (Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B))
    _ _ _ _ _ _
    { toFun := invC, map_one' := invC.map_one, map_mul' := invC.map_mul,
      map_zero' := invC.map_zero, map_add' := invC.map_add }
    { toFun := invB, map_one' := invB.map_one, map_mul' := invB.map_mul,
      map_zero' := invB.map_zero, map_add' := invB.map_add }
    (fun x => (hinvB_comm x).symm)
  let invF : Cbar ⊗[Abar] Bbar →+* Gbar ⊗[C ⊗[BaseRing K] AutRing K] (C ⊗[A] B) :=
    { toFun := invF0, map_one' := invF0.map_one, map_mul' := invF0.map_mul,
      map_zero' := invF0.map_zero, map_add' := invF0.map_add }
  have hinv_tm : ∀ (x : Cbar) (y : Bbar), invF (x ⊗ₜ[Abar] y) = invC x * invB y :=
    fun _ _ => rfl
  have hqCB_tm : ∀ (c : C) (b : B),
      qCB (c ⊗ₜ[A] b) = (Ideal.Quotient.mk _ c : Cbar) ⊗ₜ[Abar] (Ideal.Quotient.mk _ b : Bbar) :=
    fun c b => (Algebra.TensorProduct.lift_tmul _ _ _ c b).trans
      ((Algebra.TensorProduct.tmul_mul_tmul _ 1 1 _).trans (by rw [mul_one, one_mul]; rfl))
  have hcb_all : ∀ w : C ⊗[A] B, invF (qCB w) = (1 : Gbar) ⊗ₜ w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, tmul_zero]
    | tmul c b =>
      rw [hqCB_tm c b, hinv_tm]
      have h1 : invC (Ideal.Quotient.mk _ c) = (1 : Gbar) ⊗ₜ ψ (c ⊗ₜ[BaseRing K] 1) := by
        have hsm : ((Ideal.Quotient.mk _ c : Cbar) ⊗ₜ[BaseRing K] (1 : AutRing K)) =
            (c ⊗ₜ[BaseRing K] (1 : AutRing K)) • (1 : Gbar) :=
          (mul_one ((Ideal.Quotient.mk _ c : Cbar) ⊗ₜ[BaseRing K] (1 : AutRing K))).symm
        have hst : ((c ⊗ₜ[BaseRing K] (1 : AutRing K)) • (1 : Gbar)) ⊗ₜ[C ⊗[BaseRing K] AutRing K]
            (1 : C ⊗[A] B) = (1 : Gbar) ⊗ₜ ((c ⊗ₜ[BaseRing K] (1 : AutRing K)) • (1 : C ⊗[A] B)) :=
          TensorProduct.smul_tmul (R := C ⊗[BaseRing K] AutRing K)
            (c ⊗ₜ[BaseRing K] (1 : AutRing K)) (1 : Gbar) (1 : C ⊗[A] B)
        have hsr : (c ⊗ₜ[BaseRing K] (1 : AutRing K)) • (1 : C ⊗[A] B) = ψ (c ⊗ₜ[BaseRing K] 1) :=
          (Algebra.smul_def _ _).trans ((mul_one _).trans (halgCB _))
        exact (congrArg (· ⊗ₜ (1 : C ⊗[A] B)) hsm).trans (hst.trans (congrArg ((1 : Gbar) ⊗ₜ ·) hsr))
      have h2 : invB (Ideal.Quotient.mk _ b) = (1 : Gbar) ⊗ₜ ((1 : C) ⊗ₜ[A] b) := rfl
      have hψc : ψ (c ⊗ₜ[BaseRing K] 1) = c ⊗ₜ[A] 1 := AlgHom.commutes ψ c
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hψc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y ih1 ih2 => rw [map_add, map_add, ih1, ih2, ← tmul_add]
  have hli : Function.LeftInverse invF toF := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact (congrArg invF toF_alg.map_zero).trans invF.map_zero
    | tmul gz cb =>
      have hgz : invF (qG gz) = gz ⊗ₜ (1 : C ⊗[A] B) := by
        induction gz using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, zero_tmul]
        | tmul cbar g =>
          have hqg : qG (cbar ⊗ₜ[BaseRing K] g) =
              (cbar ⊗ₜ[Abar] (1 : Bbar)) * qCB (ψ (1 ⊗ₜ[BaseRing K] g)) :=
            Algebra.TensorProduct.lift_tmul _ _ _ cbar g
          have hlc : invF (cbar ⊗ₜ[Abar] (1 : Bbar)) =
              (cbar ⊗ₜ[BaseRing K] (1 : AutRing K)) ⊗ₜ (1 : C ⊗[A] B) :=
            (hinv_tm cbar 1).trans ((congrArg (_ * ·) invB.map_one).trans (mul_one (invC cbar)))
          have hsm : ψ (1 ⊗ₜ[BaseRing K] g) =
              ((1 : C) ⊗ₜ[BaseRing K] g) • (1 : C ⊗[A] B) := by
            rw [Algebra.smul_def, mul_one, halgCB]
          have hgm : ((1 : C) ⊗ₜ[BaseRing K] g) • (cbar ⊗ₜ[BaseRing K] (1 : AutRing K)) =
              cbar ⊗ₜ[BaseRing K] g := by
            change gmap ((1 : C) ⊗ₜ[BaseRing K] g) * (cbar ⊗ₜ[BaseRing K] 1) = _
            have hg1 : gmap ((1 : C) ⊗ₜ[BaseRing K] g) = (1 : Cbar) ⊗ₜ[BaseRing K] g := by
              change (algebraMap C Cbar 1) ⊗ₜ[BaseRing K] g = _
              rw [map_one]
            rw [hg1, mul_comm]; exact (tmul_split (R := BaseRing K) cbar g).symm
          rw [hqg, invF.map_mul, hlc, hcb_all, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, hsm, ← smul_tmul, hgm]
        | add x y ih1 ih2 => rw [qG.map_add, invF.map_add, ih1, ih2, ← add_tmul]
      change invF (toF_alg (gz ⊗ₜ cb)) = gz ⊗ₜ cb
      rw [htoF_tmul, invF.map_mul, hgz, hcb_all, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    | add x y ih1 ih2 =>
      exact (congrArg invF (toF_alg.map_add x y)).trans
        ((invF.map_add _ _).trans (congrArg₂ (· + ·) ih1 ih2))
  have hri : Function.RightInverse invF toF := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact (congrArg toF_alg invF.map_zero).trans toF_alg.map_zero
    | tmul cbar bbar =>
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective bbar
      rw [← hb]
      change toF_alg (invF (cbar ⊗ₜ[Abar] Ideal.Quotient.mk _ b)) = _
      have hmul : invF (cbar ⊗ₜ[Abar] Ideal.Quotient.mk _ b) =
          (cbar ⊗ₜ[BaseRing K] (1 : AutRing K)) ⊗ₜ ((1 : C) ⊗ₜ[A] b) :=
        (hinv_tm cbar _).trans
          ((Algebra.TensorProduct.tmul_mul_tmul _ 1 1 _).trans (by rw [mul_one, one_mul]; rfl))
      have hqcb1 : qCB ((1 : C) ⊗ₜ[A] b) = (1 : Cbar) ⊗ₜ[Abar] Ideal.Quotient.mk _ b :=
        (hqCB_tm 1 b).trans rfl
      rw [hmul, htoF_tmul, hqG_left cbar, hqcb1,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y ih1 ih2 =>
      exact (congrArg toF_alg (invF.map_add x y)).trans
        ((toF_alg.map_add _ _).trans (congrArg₂ (· + ·) ih1 ih2))
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective toF ⟨hli.injective, hri.surjective⟩).symm

lemma flat_of_ringEquiv_over {C D E F : Type u} [CommRing C] [CommRing D] [CommRing E]
    [CommRing F] [Algebra C D] [Algebra D E] [Algebra C F]
    [Module.Flat C D] [Module.Flat D E]
    (f : E →+* F) (g : F →+* E)
    (hfg : Function.LeftInverse g f) (hgf : Function.RightInverse g f)
    (hc : ∀ c : C, f (algebraMap D E (algebraMap C D c)) = algebraMap C F c) :
    Module.Flat C F := by
  let _ : Algebra C E := RingHom.toAlgebra ((algebraMap D E).comp (algebraMap C D))
  have : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat C E := Module.Flat.trans C D E
  let e : E ≃ₗ[C] F :=
    { toFun := f
      invFun := g
      left_inv := hfg
      right_inv := hgf
      map_add' := f.map_add
      map_smul' := fun c x => by
        have hL : c • x = algebraMap D E (algebraMap C D c) * x := Algebra.smul_def c x
        have hR : (RingHom.id C) c • f x = algebraMap C F c * f x := Algebra.smul_def c (f x)
        rw [hL, hR, f.map_mul, hc c] }
  exact Module.Flat.of_linearEquiv e.symm

lemma flat_descend_atPrime {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Module.Flat A C]
    [Module.Flat C (C ⊗[A] B)]
    (q : Ideal A) [q.IsPrime] (p : Ideal B) [p.IsPrime] (r : Ideal C) [r.IsPrime]
    (hpq : p.comap (algebraMap A B) = q) (hrq : r.comap (algebraMap A C) = q) :
    letI : Algebra (Localization.AtPrime q) (Localization.AtPrime p) :=
      (Localization.localRingHom q p (algebraMap A B) hpq.symm).toAlgebra
    Function.Injective (algebraMap (Localization.AtPrime q) (Localization.AtPrime p)) := by
  let Aq := Localization.AtPrime q
  let Bp := Localization.AtPrime p
  let Cr := Localization.AtPrime r
  let : Algebra Aq Bp := (Localization.localRingHom q p (algebraMap A B) hpq.symm).toAlgebra
  let : Algebra Aq Cr := (Localization.localRingHom q r (algebraMap A C) hrq.symm).toAlgebra
  have : IsScalarTower A Aq Bp := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap B Bp (algebraMap A B a) =
      Localization.localRingHom q p (algebraMap A B) hpq.symm (algebraMap A Aq a)
    rw [Localization.localRingHom_to_map]
  have : IsScalarTower A Aq Cr := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap C Cr (algebraMap A C a) =
      Localization.localRingHom q r (algebraMap A C) hrq.symm (algebraMap A Aq a)
    rw [Localization.localRingHom_to_map]
  have : Module.Flat A Cr := Module.Flat.trans A C Cr
  have : Module.Flat Aq Cr :=
    (Module.flat_iff_of_isLocalization (R := A) (S := Aq) (p := q.primeCompl) Cr).mpr inferInstance
  have : IsLocalHom (algebraMap Aq Cr) :=
    Localization.isLocalHom_localRingHom q r (algebraMap A C) hrq.symm
  have : Module.FaithfullyFlat Aq Cr := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hflat_CrB : Module.Flat Cr (Cr ⊗[A] B) := by
    have : Module.Flat Cr (Cr ⊗[C] (C ⊗[A] B)) := Module.Flat.baseChange C Cr (C ⊗[A] B)
    exact Module.Flat.of_linearEquiv
      (AlgebraTensorModule.cancelBaseChange A C Cr Cr B).symm
  let M : Submonoid (Cr ⊗[A] B) :=
    p.primeCompl.map ((Algebra.TensorProduct.includeRight (R := A) (A := Cr) (B := B)).toRingHom)
  let toLoc : Cr ⊗[A] B →+* Cr ⊗[Aq] Bp :=
    (Algebra.TensorProduct.lift
      { toRingHom := Algebra.TensorProduct.includeLeftRingHom
        commutes' := fun a => by
          rw [IsScalarTower.algebraMap_apply A Aq Cr a,
            IsScalarTower.algebraMap_apply A Aq (Cr ⊗[Aq] Bp) a]; rfl }
      { toRingHom :=
          Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap B Bp)
        commutes' := fun a => by
          change (1 : Cr) ⊗ₜ[Aq] (algebraMap B Bp (algebraMap A B a)) =
            (algebraMap A Cr a) ⊗ₜ[Aq] (1 : Bp)
          rw [← IsScalarTower.algebraMap_apply A B Bp a,
            IsScalarTower.algebraMap_apply A Aq Bp a,
            IsScalarTower.algebraMap_apply A Aq Cr a]
          have h1 : (algebraMap Aq Bp (algebraMap A Aq a)) = (algebraMap A Aq a) • (1 : Bp) := by
            rw [Algebra.smul_def, mul_one]
          rw [h1, tmul_smul, smul_tmul', Algebra.smul_def, mul_one] }
      (fun _ _ => Commute.all _ _)).toRingHom
  have hM_units : ∀ m : M, IsUnit (toLoc m) := by
    rintro ⟨_, ⟨s, hs, rfl⟩⟩
    have heq : toLoc ((1 : Cr) ⊗ₜ[A] s) = (1 : Cr) ⊗ₜ[Aq] (algebraMap B Bp s) := by
      change (1 : Cr) ⊗ₜ[Aq] (1 : Bp) * ((1 : Cr) ⊗ₜ[Aq] algebraMap B Bp s) = _
      exact one_mul _
    change IsUnit (toLoc ((1 : Cr) ⊗ₜ[A] s))
    rw [heq]
    exact IsUnit.map
      ((Algebra.TensorProduct.includeRight (R := Aq) (A := Cr) (B := Bp)).toRingHom)
      (IsLocalization.map_units Bp ⟨s, hs⟩)
  let fromLoc := IsLocalization.lift (M := M) (S := Localization M) hM_units
  let toM_C : Cr →+* Localization M :=
    (algebraMap (Cr ⊗[A] B) (Localization M)).comp Algebra.TensorProduct.includeLeftRingHom
  have htoM_B_units : ∀ s : p.primeCompl,
      IsUnit ((algebraMap (Cr ⊗[A] B) (Localization M)) ((1 : Cr) ⊗ₜ[A] s.1)) :=
    fun s => IsLocalization.map_units (M := M) (Localization M)
      ⟨(1 : Cr) ⊗ₜ[A] s.1, Submonoid.mem_map_of_mem
        (Algebra.TensorProduct.includeRight (R := A) (A := Cr) (B := B)).toRingHom.toMonoidHom s.2⟩
  let gMB : @RingHom B (Localization M) _ CommSemiring.toSemiring.toNonAssocSemiring :=
    { toFun := fun b => algebraMap (Cr ⊗[A] B) (Localization M) ((1 : Cr) ⊗ₜ[A] b)
      map_one' := by
        change algebraMap (Cr ⊗[A] B) (Localization M) (1 : Cr ⊗[A] B) = 1
        exact map_one _
      map_mul' := fun x y => by
        have h : ((1 : Cr) ⊗ₜ[A] (x * y)) = ((1 : Cr) ⊗ₜ[A] x) * ((1 : Cr) ⊗ₜ[A] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        change algebraMap (Cr ⊗[A] B) (Localization M) ((1 : Cr) ⊗ₜ[A] (x * y)) = _
        rw [h, map_mul]
      map_zero' := by rw [tmul_zero, map_zero]
      map_add' := fun x y => by rw [tmul_add, map_add] }
  have htoM_Bu : ∀ y : p.primeCompl, IsUnit (gMB y) := fun y => htoM_B_units y
  let toM_B0 := @IsLocalization.lift B _ p.primeCompl Bp _ _ (Localization M) _ _ gMB htoM_Bu
  let toM_B : Bp →+* Localization M :=
    { toFun := toM_B0
      map_one' := toM_B0.map_one
      map_mul' := toM_B0.map_mul
      map_zero' := toM_B0.map_zero
      map_add' := toM_B0.map_add }
  have htoM_comm : ∀ x : Aq, toM_C (algebraMap Aq Cr x) = toM_B (algebraMap Aq Bp x) := by
    intro x
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    have hsp : algebraMap A B s.1 ∈ p.primeCompl :=
      fun h => s.2 ((SetLike.ext_iff.mp hpq s.1).mp h)
    have hsr : algebraMap A C s.1 ∈ r.primeCompl :=
      fun h => s.2 ((SetLike.ext_iff.mp hrq s.1).mp h)
    have hunit : IsUnit (toM_C (algebraMap C Cr (algebraMap A C s.1))) :=
      IsUnit.map toM_C (IsLocalization.map_units Cr (⟨_, hsr⟩ : r.primeCompl))
    have heq_s : toM_C (algebraMap C Cr (algebraMap A C s.1)) =
        toM_B (algebraMap B Bp (algebraMap A B s.1)) := by
      have hl : toM_B (algebraMap B Bp (algebraMap A B s.1)) = gMB (algebraMap A B s.1) :=
        IsLocalization.lift_eq (M := p.primeCompl) (S := Bp) htoM_Bu _
      rw [hl]
      change algebraMap (Cr ⊗[A] B) (Localization M) ((algebraMap A Cr s.1) ⊗ₜ 1) =
        algebraMap (Cr ⊗[A] B) (Localization M) (1 ⊗ₜ algebraMap A B s.1)
      congr 1
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_one]
    apply hunit.mul_left_cancel
    have hmkC : algebraMap C Cr (algebraMap A C s.1) *
        algebraMap Aq Cr (IsLocalization.mk' Aq a s) = algebraMap C Cr (algebraMap A C a) := by
      rw [show algebraMap Aq Cr (IsLocalization.mk' Aq a s) =
          IsLocalization.mk' Cr (algebraMap A C a) (⟨_, hsr⟩ : r.primeCompl) from
            Localization.localRingHom_mk' q r (algebraMap A C) hrq.symm a s]
      exact IsLocalization.mk'_spec' Cr (algebraMap A C a) ⟨algebraMap A C s.1, hsr⟩
    have hmkB : algebraMap B Bp (algebraMap A B s.1) *
        algebraMap Aq Bp (IsLocalization.mk' Aq a s) = algebraMap B Bp (algebraMap A B a) := by
      rw [show algebraMap Aq Bp (IsLocalization.mk' Aq a s) =
          IsLocalization.mk' Bp (algebraMap A B a) (⟨_, hsp⟩ : p.primeCompl) from
            Localization.localRingHom_mk' q p (algebraMap A B) hpq.symm a s]
      exact IsLocalization.mk'_spec' Bp (algebraMap A B a) ⟨algebraMap A B s.1, hsp⟩
    have hlB : toM_B (algebraMap B Bp (algebraMap A B a)) = gMB (algebraMap A B a) :=
      IsLocalization.lift_eq (M := p.primeCompl) (S := Bp) htoM_Bu _
    rw [← map_mul, hmkC, heq_s, ← map_mul, hmkB, hlB]
    change algebraMap (Cr ⊗[A] B) (Localization M) ((algebraMap A Cr a) ⊗ₜ 1) =
      algebraMap (Cr ⊗[A] B) (Localization M) (1 ⊗ₜ algebraMap A B a)
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, Algebra.smul_def, mul_one]
  let invLoc0 := @tensorRingHom Aq Cr Bp (Localization M) _ _ _ _ _ _
    { toFun := toM_C, map_one' := toM_C.map_one, map_mul' := toM_C.map_mul,
      map_zero' := toM_C.map_zero, map_add' := toM_C.map_add }
    { toFun := toM_B, map_one' := toM_B.map_one, map_mul' := toM_B.map_mul,
      map_zero' := toM_B.map_zero, map_add' := toM_B.map_add }
    htoM_comm
  let invLoc : Cr ⊗[Aq] Bp →+* Localization M :=
    { toFun := invLoc0, map_one' := invLoc0.map_one, map_mul' := invLoc0.map_mul,
      map_zero' := invLoc0.map_zero, map_add' := invLoc0.map_add }
  have hinv_tmul : ∀ (c : Cr) (b : Bp), invLoc (c ⊗ₜ[Aq] b) = toM_C c * toM_B b :=
    fun _ _ => rfl
  have hli : Function.LeftInverse invLoc fromLoc := by
    intro z
    obtain ⟨w, m, rfl⟩ := IsLocalization.exists_mk'_eq M z
    have hmu : IsUnit (algebraMap (Cr ⊗[A] B) (Localization M) m.1) :=
      IsLocalization.map_units (Localization M) m
    apply hmu.mul_left_cancel
    have h1 : ∀ u : Cr ⊗[A] B, invLoc (fromLoc (algebraMap (Cr ⊗[A] B) (Localization M) u)) =
        algebraMap (Cr ⊗[A] B) (Localization M) u := fun u => by
      rw [IsLocalization.lift_eq]
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | tmul cr b =>
        have htl : toLoc (cr ⊗ₜ[A] b) = cr ⊗ₜ[Aq] algebraMap B Bp b :=
          (Algebra.TensorProduct.lift_tmul _ _ _ cr b).trans
            ((Algebra.TensorProduct.tmul_mul_tmul cr 1 1 (algebraMap B Bp b)).trans
              (by rw [mul_one, one_mul]))
        rw [htl, hinv_tmul]
        have hl : toM_B (algebraMap B Bp b) = gMB b :=
          IsLocalization.lift_eq (M := p.primeCompl) (S := Bp) htoM_Bu b
        rw [hl]
        change algebraMap (Cr ⊗[A] B) (Localization M) (cr ⊗ₜ 1) *
          algebraMap (Cr ⊗[A] B) (Localization M) (1 ⊗ₜ b) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    have h2 : algebraMap (Cr ⊗[A] B) (Localization M) m.1 *
        invLoc (fromLoc (IsLocalization.mk' (Localization M) w m)) =
        invLoc (fromLoc (algebraMap (Cr ⊗[A] B) (Localization M) w)) := by
      conv_lhs => rw [← h1 m.1]
      rw [← map_mul, ← map_mul, IsLocalization.mk'_spec' (Localization M) w m]
    rw [h2, h1, IsLocalization.mk'_spec' (Localization M) w m]
  have hri : Function.RightInverse invLoc fromLoc := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul cr bp =>
      obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl bp
      rw [hinv_tmul, map_mul]
      have hc : fromLoc (toM_C cr) = cr ⊗ₜ 1 :=
        (IsLocalization.lift_eq hM_units (cr ⊗ₜ 1)).trans
          ((Algebra.TensorProduct.lift_tmul _ _ _ cr 1).trans
            (by rw [map_one, mul_one]; rfl))
      have hb : fromLoc (toM_B (IsLocalization.mk' Bp b s)) =
          (1 : Cr) ⊗ₜ[Aq] IsLocalization.mk' Bp b s := by
        have hsu : IsUnit ((1 : Cr) ⊗ₜ[Aq] algebraMap B Bp s.1) :=
          IsUnit.map ((Algebra.TensorProduct.includeRight (R := Aq) (A := Cr) (B := Bp)).toRingHom)
            (IsLocalization.map_units Bp s)
        apply hsu.mul_left_cancel
        have hfl_b : ∀ x : B, fromLoc (toM_B (algebraMap B Bp x)) =
            (1 : Cr) ⊗ₜ[Aq] algebraMap B Bp x := fun x => by
          have h1 : toM_B (algebraMap B Bp x) = gMB x :=
            IsLocalization.lift_eq (M := p.primeCompl) (S := Bp) htoM_Bu x
          have h2 : fromLoc (gMB x) = toLoc ((1 : Cr) ⊗ₜ[A] x) :=
            IsLocalization.lift_eq hM_units ((1 : Cr) ⊗ₜ[A] x)
          have h3 : toLoc ((1 : Cr) ⊗ₜ[A] x) = (1 : Cr) ⊗ₜ[Aq] algebraMap B Bp x :=
            (Algebra.TensorProduct.lift_tmul _ _ _ 1 x).trans (one_mul _)
          exact (congrArg fromLoc h1).trans (h2.trans h3)
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          IsLocalization.mk'_spec' Bp b s, ← hfl_b b,
          ← IsLocalization.mk'_spec' Bp b s, toM_B.map_mul, fromLoc.map_mul, hfl_b s.1]
      rw [hc, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  have : Module.Flat Cr (Cr ⊗[A] B) := hflat_CrB
  have : Module.Flat (Cr ⊗[A] B) (Localization M) := Localization.flat (Cr ⊗[A] B) M
  have : Module.Flat Cr (Cr ⊗[Aq] Bp) :=
    @flat_of_ringEquiv_over Cr (Cr ⊗[A] B) (Localization M) (Cr ⊗[Aq] Bp) _ _ _ _ _ _ _ _ _
      { toFun := fromLoc, map_one' := fromLoc.map_one, map_mul' := fromLoc.map_mul,
        map_zero' := fromLoc.map_zero, map_add' := fromLoc.map_add }
      { toFun := invLoc, map_one' := invLoc.map_one, map_mul' := invLoc.map_mul,
        map_zero' := invLoc.map_zero, map_add' := invLoc.map_add }
      hli hri
      (fun c => (IsLocalization.lift_eq hM_units (c ⊗ₜ 1)).trans
        ((Algebra.TensorProduct.lift_tmul _ _ _ c 1).trans (by rw [map_one, mul_one]; rfl)))
  have : Module.Flat Aq Bp := flat_of_faithfullyFlat_baseChange Aq Cr Bp
  have : IsLocalHom (algebraMap Aq Bp) :=
    Localization.isLocalHom_localRingHom q p (algebraMap A B) hpq.symm
  have : Module.FaithfullyFlat Aq Bp := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective Aq Bp

lemma krull_pow_factor {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {t : R} (ht_mem : t ∈ IsLocalRing.maximalIdeal R)
    (x : R) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : R), x = t ^ n * u ∧ ¬ t ∣ u := by
  have hnot_all : ¬ ∀ n : ℕ, x ∈ (Ideal.span ({t} : Set R)) ^ n := by
    intro hall
    have hle : Ideal.span ({t} : Set R) ≤ IsLocalRing.maximalIdeal R :=
      (fun h => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)) ht_mem
    have hmem : x ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n :=
      Ideal.mem_iInf.mpr fun n => SetLike.le_def.mp (Ideal.pow_right_mono hle n) (hall n)
    have hbot : (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n) = ⊥ := by
      simpa using Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
        (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx hmem
  classical
  have hex : ∃ m : ℕ, x ∉ (Ideal.span ({t} : Set R)) ^ m := not_forall.mp hnot_all
  let m := Nat.find hex
  have hm : x ∉ (Ideal.span ({t} : Set R)) ^ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, pow_zero, Ideal.one_eq_top] at hm
    exact hm trivial
  have hprev : x ∈ (Ideal.span ({t} : Set R)) ^ (m - 1) :=
    not_not.mp (Nat.find_min hex (by omega))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev
  rcases hprev with ⟨u, hu⟩
  refine ⟨m - 1, u, hu, ?_⟩
  rintro ⟨v, rfl⟩
  apply hm
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨v, ?_⟩
  rw [hu, ← mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega]

lemma isDomain_of_prime_principal {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {t : R} (ht_mem : t ∈ IsLocalRing.maximalIdeal R)
    (ht_reg : ∀ x : R, t * x = 0 → x = 0)
    (ht_prime : (Ideal.span ({t} : Set R)).IsPrime) :
    IsDomain R := by
  have : Nontrivial R := inferInstance
  suffices NoZeroDivisors R from NoZeroDivisors.to_isDomain R
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  have hx : x ≠ 0 := fun h => hne (Or.inl h)
  have hy : y ≠ 0 := fun h => hne (Or.inr h)
  obtain ⟨m, u, rfl, hu⟩ := krull_pow_factor ht_mem x hx
  obtain ⟨n, v, rfl, hv⟩ := krull_pow_factor ht_mem y hy
  have hpow_reg : ∀ (k : ℕ) (z : R), t ^ k * z = 0 → z = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      rw [pow_succ', mul_assoc] at hz
      exact ih z (ht_reg _ hz)
  have huv : u * v = 0 := hpow_reg (m + n) (u * v) (by linear_combination hxy)
  have hmem : u * v ∈ Ideal.span ({t} : Set R) := by rw [huv]; exact Ideal.zero_mem _
  rcases ht_prime.mem_or_mem hmem with h | h
  · exact hu (Ideal.mem_span_singleton.mp h)
  · exact hv (Ideal.mem_span_singleton.mp h)

lemma subring_pow_dvd {R : Type u} [CommRing R] [IsDomain R] (S : Subring R) {t : R}
    (ht0 : t ≠ 0) (h1 : ∀ a ∈ S, t ∣ a → ∃ a' ∈ S, a = t * a') :
    ∀ (n : ℕ) (a : R), a ∈ S → t ^ n ∣ a → ∃ a' ∈ S, a = t ^ n * a' := by
  intro n
  induction n with
  | zero => intro a ha _; exact ⟨a, ha, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    intro a ha hdvd
    rcases hdvd with ⟨c, hc⟩
    obtain ⟨a', ha', ha_eq⟩ := ih a ha ⟨t * c, by rw [hc, pow_succ, mul_assoc]⟩
    have hca : t ∣ a' := ⟨c, mul_left_cancel₀ (pow_ne_zero n ht0)
      (by rw [← ha_eq, hc, pow_succ, mul_assoc])⟩
    obtain ⟨a'', ha'', ha'_eq⟩ := h1 a' ha' hca
    exact ⟨a'', ha'', by rw [ha_eq, ha'_eq, pow_succ, mul_assoc]⟩

lemma clear_denom_subfield {R L : Type u} [CommRing R] [Field L]
    (j : R →+* L) (S : Subring R)
    (P : Polynomial (Subfield.closure (j '' (S : Set R)))) (hP : P ≠ 0) :
    ∃ (d : Subfield.closure (j '' (S : Set R))) (Q : Polynomial R),
      d ≠ 0 ∧ (∀ k : ℕ, Q.coeff k ∈ S) ∧
      (∀ k : ℕ, j (Q.coeff k) = ((d * P.coeff k : Subfield.closure (j '' (S : Set R))) : L)) ∧
      Q.map j ≠ 0 := by
  let F := Subfield.closure (j '' (S : Set R))
  have hfrac : ∀ x : F, ∃ a ∈ S, ∃ b ∈ S, j b ≠ 0 ∧ (x : L) * j b = j a := by
    intro ⟨x, hx⟩
    let E : Subfield L :=
      { carrier := { z : L | ∃ a ∈ S, ∃ b ∈ S, j b ≠ 0 ∧ z * j b = j a }
        zero_mem' := ⟨0, S.zero_mem, 1, S.one_mem, by simp, by simp⟩
        one_mem' := ⟨1, S.one_mem, 1, S.one_mem, by simp, by simp⟩
        add_mem' := fun {x y} ⟨a₁, ha₁, b₁, hb₁, hb₁0, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, h₂⟩ =>
          ⟨a₁ * b₂ + a₂ * b₁, S.add_mem (S.mul_mem ha₁ hb₂) (S.mul_mem ha₂ hb₁),
            b₁ * b₂, S.mul_mem hb₁ hb₂, by rw [map_mul]; exact mul_ne_zero hb₁0 hb₂0,
            by simp only [map_add, map_mul]; linear_combination h₁ * j b₂ + h₂ * j b₁⟩
        neg_mem' := fun {x} ⟨a, ha, b, hb, hb0, h⟩ =>
          ⟨-a, S.neg_mem ha, b, hb, hb0, by rw [map_neg, neg_mul, h]⟩
        mul_mem' := fun {x y} ⟨a₁, ha₁, b₁, hb₁, hb₁0, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, h₂⟩ =>
          ⟨a₁ * a₂, S.mul_mem ha₁ ha₂, b₁ * b₂, S.mul_mem hb₁ hb₂,
            by rw [map_mul]; exact mul_ne_zero hb₁0 hb₂0,
            by rw [map_mul, map_mul]; linear_combination (x * j b₁) * h₂ + (j a₂) * h₁⟩
        inv_mem' := fun {x} ⟨a, ha, b, hb, hb0, h⟩ => by
          by_cases hx0 : x = 0
          · subst hx0; exact ⟨0, S.zero_mem, 1, S.one_mem, by simp, by simp⟩
          · refine ⟨b, hb, a, ha, by rw [← h]; exact mul_ne_zero hx0 hb0, ?_⟩
            rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul] }
    have hle : F ≤ E := Subfield.closure_le.mpr (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, 1, S.one_mem, by simp, by simp⟩)
    exact hle hx
  choose num hnum den hden hden0 hmul using hfrac
  let D : R := ∏ k ∈ P.support, den (P.coeff k)
  have hDS : D ∈ S := S.prod_mem fun k _ => hden (P.coeff k)
  have hD0 : j D ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hden0 (P.coeff k)
  let dF : F := ⟨j D, Subfield.subset_closure ⟨D, hDS, rfl⟩⟩
  have hdF0 : dF ≠ 0 := fun h => hD0 (congrArg Subtype.val h)
  classical
  let c : ℕ → R := fun k =>
    if hk : k ∈ P.support then
      num (P.coeff k) * ∏ i ∈ P.support.erase k, den (P.coeff i)
    else 0
  let Q : Polynomial R := ∑ k ∈ P.support, Polynomial.monomial k (c k)
  have hQcoeff : ∀ k : ℕ, Q.coeff k = c k := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hk : k ∈ P.support
    · rw [if_pos hk]
    · rw [if_neg hk]; simp only [c, dif_neg hk]
  have hQj : ∀ k : ℕ, j (Q.coeff k) = ((dF * P.coeff k : F) : L) := by
    intro k
    rw [hQcoeff]
    by_cases hk : k ∈ P.support
    · simp only [c, dif_pos hk, map_mul, map_prod, Subfield.coe_mul, dF]
      have hDsplit : j D = j (den (P.coeff k)) * ∏ i ∈ P.support.erase k, j (den (P.coeff i)) := by
        rw [map_prod, ← Finset.mul_prod_erase P.support (fun i => j (den (P.coeff i))) hk]
      rw [hDsplit]
      calc j (num (P.coeff k)) * ∏ i ∈ P.support.erase k, j (den (P.coeff i))
          = ((P.coeff k : L) * j (den (P.coeff k))) *
              ∏ i ∈ P.support.erase k, j (den (P.coeff i)) := by rw [hmul]
        _ = (j (den (P.coeff k)) * ∏ i ∈ P.support.erase k, j (den (P.coeff i))) *
              (P.coeff k : L) := by ring
    · have hPk : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp only [c, dif_neg hk, hPk, map_zero, mul_zero, Subfield.coe_zero]
  refine ⟨dF, Q, hdF0, ?_, hQj, ?_⟩
  · intro k
    rw [hQcoeff]
    by_cases hk : k ∈ P.support
    · simp only [c, dif_pos hk]
      exact S.mul_mem (hnum _) (S.prod_mem fun i _ => hden _)
    · simp only [c, dif_neg hk]; exact S.zero_mem
  · obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr hP
    intro hQ0
    have := congrArg (fun p => Polynomial.coeff p k₀) hQ0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, hQj] at this
    have hPk₀ : P.coeff k₀ ≠ 0 := Polynomial.mem_support_iff.mp hk₀
    exact mul_ne_zero hdF0 hPk₀ (Subtype.ext this)

lemma exists_specialFiber_derivation
    (K : Type u) [Field K] [CharZero K]
    (A B F : Type u) [CommRing A] [CommRing B] [Field F]
    [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra (BaseRing K) F]
    [Algebra A B] [IsScalarTower (BaseRing K) A B]
    (jκ : B →+* F)
    (hjκ_alg : ∀ r : BaseRing K, jκ (algebraMap (BaseRing K) B r) = algebraMap (BaseRing K) F r)
    (ht_κ : algebraMap (BaseRing K) F X = 0)
    (θ : B ⊗[BaseRing K] AutRing K →ₐ[B] B ⊗[A] B)
    (algBB : Algebra (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B))
    (halgBB : ∀ z, @algebraMap _ _ _ _ algBB z = θ z)
    (hetθ : @Algebra.Etale (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B) _ _ algBB)
    (hdiag : ∀ z : B ⊗[BaseRing K] AutRing K,
      Algebra.TensorProduct.lmul' A (S := B) (θ z) =
        Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
          ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
          (fun _ _ => Commute.all _ _) z) :
    ∃ (gB : B →+* DualNumber F) (b₀ : B),
      (∀ b : B, (gB b).fst = jκ b) ∧
      (∀ a : A, gB (algebraMap A B a) = TrivSqZeroExt.inl (jκ (algebraMap A B a))) ∧
      (gB b₀).snd ≠ 0 := by
  let BG := B ⊗[BaseRing K] AutRing K
  let BB := B ⊗[A] B
  let _ : Algebra BG BB := algBB
  have : Algebra.Etale BG BB := hetθ
  have : Algebra.FormallyEtale BG BB := inferInstance
  let bToDκ : B →ₐ[BaseRing K] DualNumber F :=
    { toRingHom := (TrivSqZeroExt.inlAlgHom F F F).toRingHom.comp jκ
      commutes' := fun r => by
        change TrivSqZeroExt.inl (jκ (algebraMap (BaseRing K) B r)) =
          algebraMap (BaseRing K) (DualNumber F) r
        rw [hjκ_alg r, IsScalarTower.algebraMap_apply (BaseRing K) F (DualNumber F) r]
        rfl }
  let bgToDualAlg : BG →ₐ[BaseRing K] DualNumber F :=
    Algebra.TensorProduct.lift bToDκ (specialFiberTangent K F ht_κ) (fun _ _ => Commute.all _ _)
  let bgToDual : BG →+* DualNumber F := bgToDualAlg.toRingHom
  let _ : Algebra BG (DualNumber F) := RingHom.toAlgebra bgToDual
  let bgToκ : BG →+* F := (TrivSqZeroExt.fstHom F F F).toRingHom.comp bgToDual
  let _ : Algebra BG F := RingHom.toAlgebra bgToκ
  let bbToκ : BB →ₐ[BG] F :=
    { toRingHom := jκ.comp (Algebra.TensorProduct.lmul' A (S := B)).toRingHom
      commutes' := fun z => by
        change jκ (Algebra.TensorProduct.lmul' A (S := B) (algebraMap BG BB z)) =
          (bgToDualAlg z).fst
        rw [halgBB z, hdiag z]
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero]; rfl
        | tmul b g =>
          change jκ (b * algebraMap (BaseRing K) B (autIdHom K g)) =
            (bToDκ b * specialFiberTangent K F ht_κ g).fst
          rw [map_mul, TrivSqZeroExt.fst_mul, specialFiberTangent_fst]
          exact congrArg (jκ b * ·) (hjκ_alg (autIdHom K g))
        | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, TrivSqZeroExt.fst_add, ih1, ih2] }
  let fstAlg : DualNumber F →ₐ[BG] F :=
    { toRingHom := (TrivSqZeroExt.fstHom F F F).toRingHom
      commutes' := fun _ => rfl }
  let kerI : Ideal (DualNumber F) := RingHom.ker fstAlg.toRingHom
  have hker_sq : kerI ^ 2 = ⊥ := by
    rw [pow_two, Submodule.eq_bot_iff]
    intro x hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_)
      (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    have hu0 : u.fst = 0 := hu
    have hv0 : v.fst = 0 := hv
    refine TrivSqZeroExt.ext ?_ ?_
    · change u.fst * v.fst = 0; rw [hu0, zero_mul]
    · exact (TrivSqZeroExt.snd_mul u v).trans (by
        change u.fst * v.snd + u.snd * v.fst = 0
        rw [hu0, hv0, zero_mul, mul_zero, add_zero])
  let qκ : (DualNumber F ⧸ kerI) ≃ₐ[BG] F :=
    Ideal.quotientKerAlgEquivOfSurjective (f := fstAlg)
      (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩)
  let liftEq : (BB →ₐ[BG] DualNumber F) ≃ (BB →ₐ[BG] DualNumber F ⧸ kerI) :=
    Equiv.ofBijective _ (Algebra.FormallyEtale.comp_bijective BG BB kerI hker_sq)
  let Glift : BB →ₐ[BG] DualNumber F := liftEq.symm (qκ.symm.toAlgHom.comp bbToκ)
  have hGlift_fst : ∀ w : BB, (Glift w).fst = jκ (Algebra.TensorProduct.lmul' A (S := B) w) := by
    intro w
    have h := AlgHom.congr_fun (liftEq.apply_symm_apply (qκ.symm.toAlgHom.comp bbToκ)) w
    exact (congrArg qκ h).trans (qκ.apply_symm_apply (bbToκ w))
  let gB : B →+* DualNumber F :=
    Glift.toRingHom.comp ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom)
  have hgB_fst : ∀ b : B, (gB b).fst = jκ b := fun b =>
    (hGlift_fst (1 ⊗ₜ b)).trans (congrArg jκ (one_mul b))
  have hGlift_left : ∀ b : B, Glift (b ⊗ₜ 1) = TrivSqZeroExt.inl (jκ b) := fun b => by
    have hb : (b ⊗ₜ[A] (1 : B)) = algebraMap BG BB (b ⊗ₜ 1) :=
      ((halgBB _).trans (AlgHom.commutes θ b)).symm
    rw [hb, AlgHom.commutes]
    exact (Algebra.TensorProduct.lift_tmul bToDκ (specialFiberTangent K F ht_κ) _ b 1).trans
      (by rw [map_one, mul_one]; rfl)
  have hgB_A : ∀ a : A, gB (algebraMap A B a) = TrivSqZeroExt.inl (jκ (algebraMap A B a)) := by
    intro a
    change Glift (1 ⊗ₜ algebraMap A B a) = _
    have h : (1 : B) ⊗ₜ[A] algebraMap A B a = (algebraMap A B a) ⊗ₜ[A] 1 := by
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
    rw [h, hGlift_left]
  have hex_b0 : ∃ b₀ : B, (gB b₀).snd ≠ 0 := by
    by_contra hall
    have hg0 : ∀ b : B, (gB b).snd = 0 := fun b => not_not.mp fun h => hall ⟨b, h⟩
    have hGall : ∀ w : BB, (Glift w).snd = 0 := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero]; rfl
      | tmul b₁ b₂ =>
        have hfac : (b₁ ⊗ₜ[A] b₂ : BB) = (b₁ ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] b₂) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hfac, map_mul, hGlift_left b₁]
        exact (TrivSqZeroExt.snd_mul (TrivSqZeroExt.inl (jκ b₁)) (gB b₂)).trans (by
          rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hg0 b₂, smul_zero, smul_zero, add_zero])
      | add x y ih1 ih2 =>
        rw [map_add, TrivSqZeroExt.snd_add, ih1, ih2, add_zero]
    have h1 : (bgToDual (1 ⊗ₜ autGen K 1)).snd = 0 := by
      have hc : Glift (algebraMap BG BB (1 ⊗ₜ autGen K 1)) = bgToDual (1 ⊗ₜ autGen K 1) :=
        Glift.commutes (1 ⊗ₜ autGen K 1)
      rw [← hc]
      exact hGall _
    have hbg1 : bgToDual (1 ⊗ₜ autGen K 1) = specialFiberTangent K F ht_κ (autGen K 1) :=
      (Algebra.TensorProduct.lift_tmul bToDκ (specialFiberTangent K F ht_κ) _ 1 (autGen K 1)).trans
        ((congrArg (· * _) bToDκ.map_one).trans (one_mul _))
    rw [hbg1, specialFiberTangent_gen1_snd] at h1
    exact one_ne_zero h1
  obtain ⟨b₀, hb₀⟩ := hex_b0
  exact ⟨gB, b₀, hgB_fst, hgB_A, hb₀⟩

lemma transcendental_of_mod_prime_derivation
    {B₁ F : Type u} [CommRing B₁] [IsDomain B₁] [IsNoetherianRing B₁] [IsLocalRing B₁]
    [Field F] [CharZero F]
    (S_sub : Subring B₁) (tB₁ b₁ : B₁)
    (htB₁_max : tB₁ ∈ IsLocalRing.maximalIdeal B₁) (htB₁_ne : tB₁ ≠ 0)
    (htS : tB₁ ∈ S_sub)
    (hS_pow : ∀ (n : ℕ) (x : B₁), x ∈ S_sub → tB₁ ^ n ∣ x → ∃ u ∈ S_sub, x = tB₁ ^ n * u)
    (jκ₁ : B₁ →+* F) (hjκ₁_ker : ∀ x : B₁, jκ₁ x = 0 ↔ tB₁ ∣ x)
    (g₁ : B₁ →+* DualNumber F) (hg₁_fst : ∀ x : B₁, (g₁ x).fst = jκ₁ x)
    (hg₁_S : ∀ x ∈ S_sub, g₁ x = TrivSqZeroExt.inl (jκ₁ x))
    (hg₁_t : g₁ tB₁ = 0) (hb₁_snd : (g₁ b₁).snd ≠ 0) :
    let LB := FractionRing B₁
    let jL : B₁ →+* LB := algebraMap B₁ LB
    let LA : Subfield LB := Subfield.closure (jL '' (S_sub : Set B₁))
    ∀ P : Polynomial LA, P ≠ 0 → Polynomial.aeval (jL b₁) P ≠ 0 := by
  intro LB jL LA
  have hjL_inj : Function.Injective jL := IsFractionRing.injective B₁ LB
  let zbar : F := jκ₁ b₁
  let κA : Subfield F := Subfield.closure (jκ₁ '' (S_sub : Set B₁))
  have htr_κ : ∀ P : Polynomial κA, P ≠ 0 → Polynomial.aeval zbar P ≠ 0 := by
    intro P hP hev
    obtain ⟨d, Q₀, hd_ne, hQ₀S, hQ₀j, hQ₀ne⟩ := clear_denom_subfield jκ₁ S_sub P hP
    have hQ₀ev : Polynomial.aeval zbar (Q₀.map jκ₁) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hmul : Q₀.eval₂ jκ₁ zbar = (d : F) * Polynomial.aeval zbar P := by
        have hdeg0 : P.natDegree < Q₀.natDegree + 1 :=
          Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
            by_contra hPN
            have hQN : Q₀.coeff N ≠ 0 := fun h0 => by
              have h := hQ₀j N
              rw [h0, map_zero] at h
              exact mul_ne_zero (fun hd => hd_ne (Subtype.ext hd))
                (fun hp => hPN (Subtype.ext hp)) h.symm
            exact not_le_of_gt hN (Polynomial.le_natDegree_of_ne_zero hQN))
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' (algebraMap κA F) hdeg0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hQ₀j k, Subfield.coe_mul, mul_assoc]; rfl
      change Q₀.eval₂ jκ₁ zbar = 0
      rw [hmul, hev, mul_zero]
    have hprop : ∀ (n : ℕ) (Q : Polynomial B₁),
        (Q.map jκ₁).natDegree = n → (∀ k : ℕ, Q.coeff k ∈ S_sub) →
        Q.map jκ₁ ≠ 0 → Polynomial.aeval zbar (Q.map jκ₁) ≠ 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro Q hdeg hQS hQne hQev
        cases n with
        | zero =>
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hQne hQev
          have hc0 : (Q.map jκ₁).coeff 0 = 0 :=
            (Polynomial.aeval_C zbar ((Q.map jκ₁).coeff 0)).symm.trans hQev
          exact hQne (by rw [hc0, map_zero])
        | succ m =>
          have hj_ev : jκ₁ (Q.eval b₁) = 0 := by
            have h1 : jκ₁ (Q.eval b₁) = Polynomial.aeval zbar (Q.map jκ₁) := by
              rw [Polynomial.eval_eq_sum_range, map_sum, Polynomial.aeval_def,
                Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
              refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow]; rfl
            exact h1.trans hQev
          rcases (hjκ₁_ker _).mp hj_ev with ⟨y, hy⟩
          have hg_ev : g₁ (Q.eval b₁) = 0 := by rw [hy, map_mul, hg₁_t, zero_mul]
          have hg_eq : g₁ (Q.eval b₁) = Polynomial.aeval (g₁ b₁) (Q.map jκ₁) := by
            rw [Polynomial.eval_eq_sum_range, map_sum, Polynomial.aeval_def,
              Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ => ?_
            change g₁ (Q.coeff k * b₁ ^ k) = TrivSqZeroExt.inl (jκ₁ (Q.coeff k)) * g₁ b₁ ^ k
            rw [map_mul, map_pow, hg₁_S (Q.coeff k) (hQS k)]
          rw [hg_eq] at hg_ev
          have hsnd := congrArg TrivSqZeroExt.snd hg_ev
          rw [poly_aeval_dualNumber, TrivSqZeroExt.snd_zero, hg₁_fst b₁] at hsnd
          have hder_ev : Polynomial.aeval zbar (Polynomial.derivative (Q.map jκ₁)) = 0 :=
            (mul_eq_zero.mp hsnd).resolve_right hb₁_snd
          let Q' : Polynomial B₁ := Polynomial.derivative Q
          have hQ'map : Q'.map jκ₁ = Polynomial.derivative (Q.map jκ₁) :=
            (Polynomial.derivative_map Q jκ₁).symm
          have hQ'S : ∀ k : ℕ, Q'.coeff k ∈ S_sub := fun k => by
            rw [Polynomial.coeff_derivative]
            exact S_sub.mul_mem (hQS (k + 1)) (S_sub.add_mem (natCast_mem S_sub k) S_sub.one_mem)
          have hQ'ne : Q'.map jκ₁ ≠ 0 := by
            rw [hQ'map]; intro h0
            have hlc : (Q.map jκ₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
            have hcm0 := congrArg (fun p => Polynomial.coeff p m) h0
            rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcm0
            have hcm : (Q.map jκ₁).coeff (m + 1) = (Q.map jκ₁).leadingCoeff := by
              rw [← Polynomial.coeff_natDegree, hdeg]
            rw [hcm] at hcm0
            rw [← Nat.cast_succ] at hcm0; exact mul_ne_zero hlc (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hcm0
          have hQ'lt : (Q'.map jκ₁).natDegree < m + 1 := by
            rw [hQ'map, ← hdeg]; exact Polynomial.natDegree_derivative_lt (by omega)
          exact ih _ hQ'lt Q' rfl hQ'S hQ'ne (by rwa [hQ'map])
    exact hprop _ Q₀ rfl hQ₀S hQ₀ne hQ₀ev
  let z : LB := jL b₁
  intro P hP hev
  obtain ⟨d, Q, hd_ne, hQS, hQj, hQne⟩ := clear_denom_subfield jL S_sub P hP
  have hQ0 : Q ≠ 0 := fun h => hQne (by rw [h, Polynomial.map_zero])
  have hQev : Q.eval b₁ = 0 := by
    apply hjL_inj
    have heval_map : jL (Q.eval b₁) = Q.eval₂ jL z := by
      rw [Polynomial.eval_eq_sum_range, map_sum, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow]
    have heval_d : Q.eval₂ jL z = (d : LB) * Polynomial.aeval z P := by
      have hdeg_le : P.natDegree ≤ Q.natDegree :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
          by_contra hPN
          have hQN : Q.coeff N ≠ 0 := fun h0 => by
            have h := hQj N; rw [h0, map_zero] at h
            exact mul_ne_zero (fun hd => hd_ne (Subtype.ext hd))
              (fun hp => hPN (Subtype.ext hp)) h.symm
          exact not_le_of_gt hN (Polynomial.le_natDegree_of_ne_zero hQN)
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (algebraMap LA LB) (Nat.lt_succ_of_le hdeg_le),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hQj k, Subfield.coe_mul, mul_assoc]; rfl
    rw [map_zero, heval_map, heval_d, hev, mul_zero]
  have hfac : ∀ k : Q.support,
      ∃ (n : ℕ) (u : B₁), u ∈ S_sub ∧ Q.coeff k.1 = tB₁ ^ n * u ∧ ¬ tB₁ ∣ u := by
    intro ⟨k, hk⟩
    obtain ⟨n, u, hu, hnd⟩ := krull_pow_factor htB₁_max (Q.coeff k)
      (Polynomial.mem_support_iff.mp hk)
    obtain ⟨u', hu'S, hu'⟩ := hS_pow n (Q.coeff k) (hQS k) ⟨u, hu⟩
    have hu_eq : u' = u := mul_left_cancel₀ (pow_ne_zero n htB₁_ne) (hu'.symm.trans hu)
    exact ⟨n, u', hu'S, hu', hu_eq ▸ hnd⟩
  choose nval uval huS hqu hndvd using hfac
  classical
  let sImg : Finset ℕ := Finset.univ.image nval
  have hsne : sImg.Nonempty := by
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hQ0
    exact ⟨nval ⟨k, hk⟩, Finset.mem_image_of_mem nval (Finset.mem_univ (⟨k, hk⟩ : Q.support))⟩
  let m := sImg.min' hsne
  have hm_le : ∀ k : Q.support, m ≤ nval k := fun k =>
    Finset.min'_le sImg (nval k) (Finset.mem_image_of_mem nval (Finset.mem_univ k))
  obtain ⟨k₀, _, hk₀m⟩ := Finset.mem_image.mp (Finset.min'_mem sImg hsne)
  let c' : ℕ → B₁ := fun k =>
    if hk : k ∈ Q.support then tB₁ ^ (nval ⟨k, hk⟩ - m) * uval ⟨k, hk⟩ else 0
  have hc'S : ∀ k : ℕ, c' k ∈ S_sub := fun k => by
    by_cases hk : k ∈ Q.support
    · simp only [c', dif_pos hk]; exact S_sub.mul_mem (S_sub.pow_mem htS _) (huS ⟨k, hk⟩)
    · simp only [c', dif_neg hk]; exact S_sub.zero_mem
  have hsum0 : ∑ k ∈ Q.support, c' k * b₁ ^ k = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m htB₁_ne)
    rw [mul_zero, Finset.mul_sum]
    have hsum : (∑ k ∈ Q.support, tB₁ ^ m * (c' k * b₁ ^ k)) = Q.eval b₁ := by
      rw [Polynomial.eval_eq_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [c', dif_pos hk]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (hm_le ⟨k, hk⟩), ← hqu ⟨k, hk⟩]
    rw [hsum, hQev]
  let Pbar : Polynomial κA :=
    ∑ k ∈ Q.support,
      Polynomial.monomial k ⟨jκ₁ (c' k), Subfield.subset_closure ⟨c' k, hc'S k, rfl⟩⟩
  have hPbar_ne : Pbar ≠ 0 := fun h0 => by
    have hc0 := congrArg (fun p : Polynomial κA => (p.coeff k₀.1 : F)) h0
    simp only [Pbar, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', k₀.2, ↓reduceIte, Polynomial.coeff_zero, Subfield.coe_zero] at hc0
    have hc'k0 : c' k₀.1 = uval k₀ := by
      have hsub : nval k₀ - m = 0 := by rw [hk₀m]; exact Nat.sub_self m
      simp only [c', dif_pos k₀.2]
      change tB₁ ^ (nval k₀ - m) * uval k₀ = uval k₀
      rw [hsub, pow_zero, one_mul]
    rw [hc'k0] at hc0
    exact hndvd k₀ ((hjκ₁_ker _).mp hc0)
  have hPbar_ev : Polynomial.aeval zbar Pbar = 0 := by
    simp only [Pbar, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    change (∑ k ∈ Q.support, jκ₁ (c' k) * zbar ^ k) = 0
    have h0 := congrArg jκ₁ hsum0
    rw [map_zero, map_sum] at h0
    exact Eq.trans (Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow]) h0
  exact htr_κ Pbar hPbar_ne hPbar_ev

lemma genericFiber_derivation_false (K : Type u) [Field K] [CharZero K]
    (A B L : Type u) [CommRing A] [CommRing B] [Field L]
    [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra (BaseRing K) L]
    [Algebra A B] [IsScalarTower (BaseRing K) A B]
    (jLB : B →+* L)
    (hjLB_alg : ∀ r : BaseRing K, jLB (algebraMap (BaseRing K) B r) = algebraMap (BaseRing K) L r)
    (ht_LB : algebraMap (BaseRing K) L X ≠ 0)
    (θ : B ⊗[BaseRing K] AutRing K →ₐ[B] B ⊗[A] B)
    (algBB : Algebra (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B))
    (halgBB : ∀ z, @algebraMap _ _ _ _ algBB z = θ z)
    (hetθ : @Algebra.Etale (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B) _ _ algBB)
    (hdiag : ∀ z : B ⊗[BaseRing K] AutRing K,
      Algebra.TensorProduct.lmul' A (S := B) (θ z) =
        Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
          ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
          (fun _ _ => Commute.all _ _) z)
    (Φ : L →+* DualNumber L) (hΦ_fst : ∀ x : L, (Φ x).fst = x)
    (hΦ_A : ∀ a : A, Φ (jLB (algebraMap A B a)) = TrivSqZeroExt.inl (jLB (algebraMap A B a)))
    (b₀ : B) (hΦ_b0 : (Φ (jLB b₀)).snd = 1) : False := by
  let BG := B ⊗[BaseRing K] AutRing K
  let BB := B ⊗[A] B
  let _ : Algebra BG BB := algBB
  have : Algebra.Etale BG BB := hetθ
  have : Algebra.FormallyEtale BG BB := inferInstance
  let inlJ : B →+* DualNumber L := (TrivSqZeroExt.inlAlgHom L L L).toRingHom.comp jLB
  let _ : Algebra A (DualNumber L) := RingHom.toAlgebra (inlJ.comp (algebraMap A B))
  let H₁₀ : BB →+* DualNumber L :=
    inlJ.comp (Algebra.TensorProduct.lmul' A (S := B)).toRingHom
  let H₂₀ : BB →+* DualNumber L :=
    (Algebra.TensorProduct.lift
      ({ toRingHom := inlJ, commutes' := fun _ => rfl } : B →ₐ[A] DualNumber L)
      ({ toRingHom := Φ.comp jLB, commutes' := hΦ_A } : B →ₐ[A] DualNumber L)
      (fun _ _ => Commute.all _ _)).toRingHom
  have hH₁_left : ∀ b : B, H₁₀ (θ (b ⊗ₜ 1)) = TrivSqZeroExt.inl (jLB b) := fun b => by
    have hc : θ (b ⊗ₜ 1) = b ⊗ₜ 1 := AlgHom.commutes θ b
    rw [hc]; change TrivSqZeroExt.inl (jLB (b * 1)) = _; rw [mul_one]
  have hH₂_left : ∀ b : B, H₂₀ (θ (b ⊗ₜ 1)) = TrivSqZeroExt.inl (jLB b) := fun b => by
    have hc : θ (b ⊗ₜ 1) = b ⊗ₜ 1 := AlgHom.commutes θ b
    rw [hc]
    exact (Algebra.TensorProduct.lift_tmul _ _ _ b 1).trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _))
  have hH_theta : H₁₀.comp θ.toRingHom = H₂₀.comp θ.toRingHom := by
    let ψ₂ : AutRing K →ₐ[BaseRing K] DualNumber L :=
      { toRingHom := H₂₀.comp (θ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
        commutes' := fun r => by
          change H₂₀ (θ (1 ⊗ₜ algebraMap (BaseRing K) (AutRing K) r)) =
            algebraMap (BaseRing K) (DualNumber L) r
          have h : (1 : B) ⊗ₜ[BaseRing K] algebraMap (BaseRing K) (AutRing K) r =
              (algebraMap (BaseRing K) B r) ⊗ₜ 1 := by
            rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', Algebra.smul_def, mul_one]
          rw [h, hH₂_left, hjLB_alg r,
            IsScalarTower.algebraMap_apply (BaseRing K) L (DualNumber L) r]; rfl }
    have hH₂_fst : ∀ w : BB, (H₂₀ w).fst = jLB (Algebra.TensorProduct.lmul' A (S := B) w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; rfl
      | tmul b₁ b₂ =>
        change (TrivSqZeroExt.inl (jLB b₁) * Φ (jLB b₂)).fst = jLB (b₁ * b₂)
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hΦ_fst, map_mul]
      | add _ _ ih1 ih2 => rw [map_add, map_add, map_add, TrivSqZeroExt.fst_add, ih1, ih2]
    have hψ₂ : ∀ g : AutRing K, ψ₂ g =
        TrivSqZeroExt.inl (algebraMap (BaseRing K) L (autIdHom K g)) := by
      have heq := genericFiberTangent_unique K L ht_LB ψ₂ fun g => by
        change (H₂₀ (θ (1 ⊗ₜ g))).fst = algebraMap (BaseRing K) L (autIdHom K g)
        rw [hH₂_fst, hdiag (1 ⊗ₜ g)]
        change jLB (1 * algebraMap (BaseRing K) B (autIdHom K g)) = _
        rw [one_mul, hjLB_alg]
      exact fun g => AlgHom.congr_fun heq g
    refine RingHom.ext fun (w : BG) => ?_
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b g =>
      change H₁₀ (θ (b ⊗ₜ[BaseRing K] g)) = H₂₀ (θ (b ⊗ₜ[BaseRing K] g))
      have hsp := tmul_split (R := BaseRing K) b g
      have h1 : H₁₀ (θ (b ⊗ₜ[BaseRing K] g)) =
          TrivSqZeroExt.inl (jLB b) * H₁₀ (θ (1 ⊗ₜ[BaseRing K] g)) :=
        (congrArg (fun u => H₁₀ (θ u)) hsp).trans
          ((congrArg H₁₀ (θ.map_mul _ _)).trans
            ((H₁₀.map_mul _ _).trans (congrArg (· * _) (hH₁_left b))))
      have h2 : H₂₀ (θ (b ⊗ₜ[BaseRing K] g)) =
          TrivSqZeroExt.inl (jLB b) * H₂₀ (θ (1 ⊗ₜ[BaseRing K] g)) :=
        (congrArg (fun u => H₂₀ (θ u)) hsp).trans
          ((congrArg H₂₀ (θ.map_mul _ _)).trans
            ((H₂₀.map_mul _ _).trans (congrArg (· * _) (hH₂_left b))))
      rw [h1, h2]
      refine congrArg (TrivSqZeroExt.inl (jLB b) * ·) ?_
      change TrivSqZeroExt.inl (jLB (Algebra.TensorProduct.lmul' A (S := B) (θ (1 ⊗ₜ g)))) = ψ₂ g
      rw [hdiag (1 ⊗ₜ g), hψ₂ g]
      change TrivSqZeroExt.inl (jLB (1 * algebraMap (BaseRing K) B (autIdHom K g))) = _
      rw [one_mul, hjLB_alg]
    | add x y ih1 ih2 => rw [map_add, map_add, ih1, ih2]
  let _ : Algebra BG (DualNumber L) := RingHom.toAlgebra (H₁₀.comp θ.toRingHom)
  let IL : Ideal (DualNumber L) := RingHom.ker (TrivSqZeroExt.fstHom L L L).toRingHom
  have hIL : IL ^ 2 = ⊥ := by
    rw [pow_two, Submodule.eq_bot_iff]
    intro x hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => ?_)
      (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    have hu0 : u.fst = 0 := hu
    have hv0 : v.fst = 0 := hv
    refine TrivSqZeroExt.ext (by change u.fst * v.fst = 0; rw [hu0, zero_mul])
      ((TrivSqZeroExt.snd_mul u v).trans
        (by change u.fst * v.snd + u.snd * v.fst = 0; rw [hu0, hv0, zero_mul, mul_zero, add_zero]))
  let H₁ : BB →ₐ[BG] DualNumber L :=
    { toRingHom := H₁₀, commutes' := fun w => congrArg H₁₀ (halgBB w) }
  let H₂ : BB →ₐ[BG] DualNumber L :=
    { toRingHom := H₂₀
      commutes' := fun w => (congrArg H₂₀ (halgBB w)).trans (DFunLike.congr_fun hH_theta w).symm }
  have hcomp_eq : (Ideal.Quotient.mkₐ BG IL).comp H₁ = (Ideal.Quotient.mkₐ BG IL).comp H₂ := by
    refine AlgHom.ext fun w => Ideal.Quotient.eq.mpr ?_
    change (H₁₀ w - H₂₀ w).fst = 0
    rw [TrivSqZeroExt.fst_sub, sub_eq_zero]
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul b₁ b₂ =>
      change jLB (b₁ * b₂) = (TrivSqZeroExt.inl (jLB b₁) * Φ (jLB b₂)).fst
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hΦ_fst, map_mul]
    | add _ _ ih1 ih2 => rw [map_add, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, ih1, ih2]
  have hH12 : H₁ = H₂ := (Algebra.FormallyEtale.comp_bijective BG BB IL hIL).1 hcomp_eq
  have heval := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hH12 (1 ⊗ₜ b₀))
  have heval' : (H₁₀ (1 ⊗ₜ b₀)).snd = (H₂₀ (1 ⊗ₜ b₀)).snd := heval
  have h1s : (H₁₀ (1 ⊗ₜ b₀)).snd = 0 := rfl
  have h2s : (H₂₀ (1 ⊗ₜ b₀)).snd = 1 := by
    have hm : H₂₀ (1 ⊗ₜ b₀) = TrivSqZeroExt.inl (jLB 1) * Φ (jLB b₀) :=
      Algebra.TensorProduct.lift_tmul _ _ _ 1 b₀
    have hs : (TrivSqZeroExt.inl (jLB 1) * Φ (jLB b₀)).snd = 1 := by
      rw [jLB.map_one]
      exact (TrivSqZeroExt.snd_mul (TrivSqZeroExt.inl (1 : L)) (Φ (jLB b₀))).trans
        (by change (1 : L) * (Φ (jLB b₀)).snd + 0 * (Φ (jLB b₀)).fst = 1
            rw [one_mul, zero_mul, add_zero, hΦ_b0])
    exact (congrArg TrivSqZeroExt.snd hm).trans hs
  rw [h1s, h2s] at heval'
  exact zero_ne_one heval'

theorem no_etale_groupoid_slice (K : Type u) [Field K] [CharZero K]
    (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra (BaseRing K) C]
    [IsScalarTower K (BaseRing K) B]
    [Algebra A B] [Algebra A C]
    [IsScalarTower (BaseRing K) A B] [IsScalarTower (BaseRing K) A C]
    [Algebra.Smooth (BaseRing K) B] [Module.Flat A C]
    (q₀ : Ideal A) [q₀.IsPrime] (p₀ : Ideal B) [p₀.IsPrime] (r₀ : Ideal C) [r₀.IsPrime]
    (hpq : p₀.comap (algebraMap A B) = q₀)
    (hrq : r₀.comap (algebraMap A C) = q₀)
    (htq : algebraMap (BaseRing K) A X ∈ q₀)
    (ψ : C ⊗[BaseRing K] AutRing K →ₐ[C] C ⊗[A] B)
    (algCB : Algebra (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B))
    (halgCB : ∀ z, @algebraMap _ _ _ _ algCB z = ψ z)
    (hflatψ : @Module.Flat (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) _ _ algCB.toModule)
    (θ : B ⊗[BaseRing K] AutRing K →ₐ[B] B ⊗[A] B)
    (algBB : Algebra (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B))
    (halgBB : ∀ z, @algebraMap _ _ _ _ algBB z = θ z)
    (hetθ : @Algebra.Etale (B ⊗[BaseRing K] AutRing K) (B ⊗[A] B) _ _ algBB)
    (hdiag :
      ∀ z : B ⊗[BaseRing K] AutRing K,
        Algebra.TensorProduct.lmul' A (S := B) (θ z) =
          Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
            ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
            (fun _ _ => Commute.all _ _) z) :
    False := by
  let tA : A := algebraMap (BaseRing K) A X
  let tB : B := algebraMap (BaseRing K) B X
  have htAB : algebraMap A B tA = tB :=
    (IsScalarTower.algebraMap_apply (BaseRing K) A B X).symm
  have htp : tB ∈ p₀ := by rw [← htAB]; rw [← hpq] at htq; exact htq
  let A₁ := Localization.AtPrime q₀
  let B₁ := Localization.AtPrime p₀
  let f₁ : A₁ →+* B₁ := Localization.localRingHom q₀ p₀ (algebraMap A B) hpq.symm
  let tA₁ : A₁ := algebraMap A A₁ tA
  let tB₁ : B₁ := algebraMap B B₁ tB
  have hf₁t : f₁ tA₁ = tB₁ := by
    dsimp [f₁, tA₁, tB₁]
    rw [Localization.localRingHom_to_map, htAB]
  have hdvd_reflect : ∀ a : A₁, tB₁ ∣ f₁ a → tA₁ ∣ a := by
    intro a hdvd
    refine @quotient_span_atPrime_injective A B _ _ _ tA q₀ _ p₀ _ hpq htq
      ?_ a (by rwa [show algebraMap A B₁ tA = tB₁ by
        rw [IsScalarTower.algebraMap_apply A B B₁, htAB]])
    · dsimp only
      intro hqb hpb hcom
      let Abar := A ⧸ Ideal.span ({tA} : Set A)
      let Bbar := B ⧸ Ideal.span ({algebraMap A B tA} : Set B)
      let Cbar := C ⧸ Ideal.span ({algebraMap A C tA} : Set C)
      let rbar : Ideal Cbar := Ideal.map (Ideal.Quotient.mk _) r₀
      have htr : algebraMap A C tA ∈ r₀ := by rw [← hrq] at htq; exact htq
      have hrb : rbar.IsPrime :=
        map_quotient_isPrime _ r₀ (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| htr)
      let fAB : Abar →+* Bbar :=
        Ideal.quotientMap _ (algebraMap A B)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
      let fAC : Abar →+* Cbar :=
        Ideal.quotientMap _ (algebraMap A C)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl)))
      let : Algebra Abar Bbar := fAB.toAlgebra
      let : Algebra Abar Cbar := fAC.toAlgebra
      have : Module.Flat Abar Cbar := flat_quot_mod_t tA
      have : Module.Flat Cbar (Cbar ⊗[Abar] Bbar) :=
        flat_specialFiber_tensor K A B C ψ algCB halgCB hflatψ
      have hcomC : rbar.comap fAC = Ideal.map (Ideal.Quotient.mk _) q₀ := by
        ext xbar
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xbar
        have hq_c : (Ideal.map (Ideal.Quotient.mk (Ideal.span ({tA} : Set A))) q₀).comap
            (Ideal.Quotient.mk _) = q₀ := by
          ext y
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
          refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
          rintro ⟨w, hw, hwy⟩
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hwy.symm) with ⟨c, hc⟩
          have : y = w + tA * c := by linear_combination hc
          rw [this]; exact q₀.add_mem hw (q₀.mul_mem_right c htq)
        have hr_c : rbar.comap (Ideal.Quotient.mk _) = r₀ := by
          ext y
          rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
          refine ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
          rintro ⟨w, hw, hwy⟩
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hwy.symm) with ⟨c, hc⟩
          have : y = w + algebraMap A C tA * c := by linear_combination hc
          rw [this]; exact r₀.add_mem hw (r₀.mul_mem_right c htr)
        change Ideal.Quotient.mk _ (algebraMap A C x) ∈ rbar ↔ Ideal.Quotient.mk _ x ∈ _
        have hrc_x : Ideal.Quotient.mk (Ideal.span ({algebraMap A C tA} : Set C))
            (algebraMap A C x) ∈ rbar ↔ algebraMap A C x ∈ r₀ := SetLike.ext_iff.mp hr_c _
        have hqc_x : Ideal.Quotient.mk (Ideal.span ({tA} : Set A)) x ∈
            Ideal.map (Ideal.Quotient.mk (Ideal.span ({tA} : Set A))) q₀ ↔ x ∈ q₀ :=
          SetLike.ext_iff.mp hq_c _
        have hrq_x : algebraMap A C x ∈ r₀ ↔ x ∈ q₀ := SetLike.ext_iff.mp hrq x
        exact hrc_x.trans (hrq_x.trans hqc_x.symm)
      exact flat_descend_atPrime (A := Abar) (B := Bbar) (C := Cbar)
        (Ideal.map (Ideal.Quotient.mk (Ideal.span ({tA} : Set A))) q₀)
        (Ideal.map (Ideal.Quotient.mk (Ideal.span ({algebraMap A B tA} : Set B))) p₀)
        rbar hcom hcomC
  let Bbar := B ⧸ Ideal.span ({tB} : Set B)
  have : Algebra.Smooth K Bbar := smooth_mod_t K B
  let pbar : Ideal Bbar := Ideal.map (Ideal.Quotient.mk _) p₀
  have : pbar.IsPrime :=
    map_quotient_isPrime _ p₀ (Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| htp)
  have : IsDomain (Localization.AtPrime pbar) := isDomain_atPrime_of_smooth_field K Bbar pbar
  let P_id : Ideal B₁ := Ideal.span ({tB₁} : Set B₁)
  obtain ⟨eQuot⟩ := quotient_span_atPrime_equiv tB p₀ htp inferInstance
  have : IsDomain (B₁ ⧸ P_id) := Function.Injective.isDomain eQuot.toRingHom eQuot.injective
  have hP_prime : P_id.IsPrime := (Ideal.Quotient.isDomain_iff_prime P_id).mp inferInstance
  have : IsNoetherianRing (BaseRing K) := Polynomial.isNoetherianRing
  have : Algebra.FiniteType (BaseRing K) B := inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (BaseRing K) B
  have : IsNoetherianRing B₁ := IsLocalization.isNoetherianRing p₀.primeCompl B₁ inferInstance
  have : Module.Flat (BaseRing K) B := inferInstance
  have : Module.Flat (BaseRing K) B₁ := Module.Flat.trans (BaseRing K) B B₁
  have htB₁_reg : ∀ x : B₁, tB₁ * x = 0 → x = 0 := by
    intro x hx
    let mulX : BaseRing K →ₗ[BaseRing K] BaseRing K := LinearMap.mulLeft (BaseRing K) X
    have hmulX : Function.Injective mulX := fun p q hpq =>
      mul_left_cancel₀ Polynomial.X_ne_zero hpq
    have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := B₁) mulX hmulX
    have h0 : LinearMap.lTensor B₁ mulX (x ⊗ₜ[BaseRing K] 1) =
        LinearMap.lTensor B₁ mulX 0 := by
      rw [map_zero, LinearMap.lTensor_tmul]
      change x ⊗ₜ[BaseRing K] (X * 1 : BaseRing K) = 0
      rw [mul_one]
      have : (X : BaseRing K) = (X : BaseRing K) • (1 : BaseRing K) := (mul_one X).symm
      rw [this, ← smul_tmul, show (X : BaseRing K) • x = tB₁ * x by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (BaseRing K) B B₁ X],
        hx, zero_tmul]
    simpa using congrArg (TensorProduct.rid (BaseRing K) B₁) (hinj h0)
  have htB₁_max : tB₁ ∈ IsLocalRing.maximalIdeal B₁ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff B₁ p₀ tB).mpr htp
  have : IsDomain B₁ := isDomain_of_prime_principal htB₁_max htB₁_reg hP_prime
  have htB₁_ne : tB₁ ≠ 0 := fun h => one_ne_zero (htB₁_reg 1 (by rw [h, zero_mul]))
  let π₁ : B₁ →+* (B₁ ⧸ P_id) := Ideal.Quotient.mk P_id
  let κB := FractionRing (B₁ ⧸ P_id)
  let jκ₁ : B₁ →+* κB := (algebraMap (B₁ ⧸ P_id) κB).comp π₁
  let jκ : B →+* κB := jκ₁.comp (algebraMap B B₁)
  have hjκ_t : jκ tB = 0 := by
    change algebraMap (B₁ ⧸ P_id) κB (π₁ tB₁) = 0
    have : π₁ tB₁ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [this, map_zero]
  have : CharZero κB := ⟨fun {m n} hmn => by
    have hK : Function.Injective (jκ.comp (algebraMap K B)) := (jκ.comp (algebraMap K B)).injective
    have hm : (jκ.comp (algebraMap K B)) (m : K) = (m : κB) := map_natCast _ m
    have hn : (jκ.comp (algebraMap K B)) (n : K) = (n : κB) := map_natCast _ n
    exact Nat.cast_injective (R := K) (hK ((hm.trans hmn).trans hn.symm))⟩
  have hjκ_alg : ∀ r : BaseRing K, jκ (algebraMap (BaseRing K) B r) = algebraMap (BaseRing K) κB r :=
    fun r => by
      change algebraMap (B₁ ⧸ P_id) κB (algebraMap B₁ (B₁ ⧸ P_id)
        (algebraMap B B₁ (algebraMap (BaseRing K) B r))) = algebraMap (BaseRing K) κB r
      rw [← IsScalarTower.algebraMap_apply (BaseRing K) B B₁ r,
        ← IsScalarTower.algebraMap_apply (BaseRing K) B₁ (B₁ ⧸ P_id) r,
        ← IsScalarTower.algebraMap_apply (BaseRing K) (B₁ ⧸ P_id) κB r]
  have ht_κ : algebraMap (BaseRing K) κB X = 0 := (hjκ_alg X).symm.trans hjκ_t
  obtain ⟨gB, b₀, hgB_fst, hgB_A, hb₀⟩ :=
    exists_specialFiber_derivation K A B κB jκ hjκ_alg ht_κ θ algBB halgBB hetθ hdiag
  let BG := B ⊗[BaseRing K] AutRing K
  let BB := B ⊗[A] B
  let algBG_BB : Algebra BG BB := algBB
  have : Algebra.Etale BG BB := hetθ
  have : Algebra.FormallyEtale BG BB := inferInstance
  have hgB_units : ∀ s : p₀.primeCompl, IsUnit (gB s) := fun s => by
    apply isUnit_dualNumber_of_fst_ne_zero
    rw [hgB_fst]
    exact IsUnit.ne_zero
      (IsUnit.map jκ₁ (IsLocalization.map_units B₁ s))
  let g₁ : B₁ →+* DualNumber κB := IsLocalization.lift hgB_units
  have hg₁_fst : ∀ x : B₁, (g₁ x).fst = jκ₁ x := by
    intro x
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq p₀.primeCompl x
    have hsu : IsUnit (jκ₁ (algebraMap B B₁ s.1)) :=
      IsUnit.map jκ₁ (IsLocalization.map_units B₁ s)
    apply hsu.mul_left_cancel
    have h1 : jκ₁ (algebraMap B B₁ s.1) = (g₁ (algebraMap B B₁ s.1)).fst := by
      rw [IsLocalization.lift_eq]; exact (hgB_fst s.1).symm
    have h2 : jκ₁ (algebraMap B B₁ s.1) * jκ₁ (IsLocalization.mk' B₁ b s) =
        jκ₁ (algebraMap B B₁ b) := by
      rw [← map_mul, IsLocalization.mk'_spec']
    rw [h2]
    conv_lhs => rw [h1]
    rw [← TrivSqZeroExt.fst_mul, ← map_mul, IsLocalization.mk'_spec',
      IsLocalization.lift_eq, hgB_fst]; rfl
  let S_sub : Subring B₁ := f₁.range
  have hg₁_S : ∀ x ∈ S_sub, g₁ x = TrivSqZeroExt.inl (jκ₁ x) := by
    rintro _ ⟨a₁, rfl⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq q₀.primeCompl a₁
    have hsp : algebraMap A B s.1 ∈ p₀.primeCompl :=
      fun h => s.2 ((SetLike.ext_iff.mp hpq s.1).mp h)
    have hsu : IsUnit (g₁ (algebraMap B B₁ (algebraMap A B s.1))) := by
      rw [IsLocalization.lift_eq]; exact hgB_units ⟨_, hsp⟩
    apply hsu.mul_left_cancel
    have hseq : g₁ (algebraMap B B₁ (algebraMap A B s.1)) =
        TrivSqZeroExt.inl (jκ₁ (algebraMap B B₁ (algebraMap A B s.1))) := by
      rw [IsLocalization.lift_eq]; exact hgB_A s.1
    have hmul : algebraMap B B₁ (algebraMap A B s.1) * f₁ (IsLocalization.mk' A₁ a s) =
        algebraMap B B₁ (algebraMap A B a) := by
      rw [Localization.localRingHom_mk']
      exact IsLocalization.mk'_spec' B₁ (algebraMap A B a) ⟨algebraMap A B s.1, hsp⟩
    rw [← map_mul, hmul, IsLocalization.lift_eq, hgB_A a, hseq,
      ← TrivSqZeroExt.inl_mul, ← map_mul jκ₁, hmul]
    rfl
  have hg₁_t : g₁ tB₁ = 0 := by
    change g₁ (algebraMap B B₁ tB) = 0
    rw [IsLocalization.lift_eq, ← htAB, hgB_A tA, htAB, hjκ_t]
    rfl
  let b₁ : B₁ := algebraMap B B₁ b₀
  let LB := FractionRing B₁
  let jL : B₁ →+* LB := algebraMap B₁ LB
  have hjL_inj : Function.Injective jL := IsFractionRing.injective B₁ LB
  have : CharZero LB := ⟨fun {m n} hmn => by
    have hK : Function.Injective ((jL.comp (algebraMap B B₁)).comp (algebraMap K B)) :=
      ((jL.comp (algebraMap B B₁)).comp (algebraMap K B)).injective
    have hm : ((jL.comp (algebraMap B B₁)).comp (algebraMap K B)) (m : K) = (m : LB) := map_natCast _ m
    have hn : ((jL.comp (algebraMap B B₁)).comp (algebraMap K B)) (n : K) = (n : LB) := map_natCast _ n
    exact Nat.cast_injective (R := K) (hK ((hm.trans hmn).trans hn.symm))⟩
  let LA : Subfield LB := Subfield.closure (jL '' (S_sub : Set B₁))
  let z : LB := jL b₁
  have hf₁t : f₁ (algebraMap A A₁ tA) = tB₁ := by
    rw [Localization.localRingHom_to_map, htAB]
  have hS_pow : ∀ (n : ℕ) (x : B₁), x ∈ S_sub → tB₁ ^ n ∣ x → ∃ u ∈ S_sub, x = tB₁ ^ n * u :=
    subring_pow_dvd S_sub htB₁_ne (fun x hx htx => by
      rcases hx with ⟨a, rfl⟩
      obtain ⟨a', ha'⟩ := hdvd_reflect a htx
      exact ⟨f₁ a', ⟨a', rfl⟩, by rw [ha', map_mul, hf₁t]⟩)
  have hjκ₁_ker : ∀ x : B₁, jκ₁ x = 0 ↔ tB₁ ∣ x := fun x =>
    ⟨fun hx => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (B₁ ⧸ P_id) κB (hx.trans (map_zero _).symm))),
     fun ⟨y, hy⟩ => by
      change algebraMap (B₁ ⧸ P_id) κB (π₁ x) = 0
      have hp0 : π₁ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨y, hy⟩)
      rw [hp0, map_zero]⟩
  have hb₁_snd : (g₁ b₁).snd ≠ 0 := by
    change (g₁ (algebraMap B B₁ b₀)).snd ≠ 0; rw [IsLocalization.lift_eq]; exact hb₀
  have htr_L : ∀ P : Polynomial LA, P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    transcendental_of_mod_prime_derivation S_sub tB₁ b₁ htB₁_max htB₁_ne ⟨_, hf₁t⟩
      hS_pow jκ₁ hjκ₁_ker g₁ hg₁_fst hg₁_S hg₁_t hb₁_snd
  obtain ⟨Φ, hΦ_fst, hΦ_z⟩ := exists_dualNumber_lift_of_transcendental LA z htr_L
  let jLB : B →+* LB := jL.comp (algebraMap B B₁)
  have hjLB_alg : ∀ r : BaseRing K, jLB (algebraMap (BaseRing K) B r) =
      algebraMap (BaseRing K) LB r := fun r => by
    change algebraMap B₁ LB (algebraMap B B₁ (algebraMap (BaseRing K) B r)) = _
    rw [← IsScalarTower.algebraMap_apply (BaseRing K) B B₁ r,
      ← IsScalarTower.algebraMap_apply (BaseRing K) B₁ LB r]
  have ht_LB : algebraMap (BaseRing K) LB X ≠ 0 := fun h =>
    htB₁_ne (hjL_inj ((hjLB_alg X).trans (h.trans (map_zero jL).symm)))
  exact genericFiber_derivation_false K A B LB jLB hjLB_alg ht_LB θ algBB halgBB hetθ hdiag
    Φ.toRingHom hΦ_fst
    (fun a => Φ.commutes ⟨jLB (algebraMap A B a), Subfield.subset_closure
      ⟨f₁ (algebraMap A A₁ a), ⟨algebraMap A A₁ a, rfl⟩,
        congrArg jL (Localization.localRingHom_to_map q₀ p₀ (algebraMap A B) hpq.symm a)⟩⟩)
    b₀ hΦ_z

end CommAlgNoGo

section SchemeStackBridge

open OMA.S_mo_379742

lemma spec_map_ofHom_inj {R S : Type u} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective h))

lemma morCFGHom_ext {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
    {c₁ c₂ : MorCFG fX fY} {φ₁ φ₂ : c₁ ⟶ c₂}
    (hb : φ₁.baseHom = φ₂.baseHom) (hX : φ₁.mapX = φ₂.mapX) (hY : φ₁.mapY = φ₂.mapY) :
    φ₁ = φ₂ := by
  cases φ₁; cases φ₂; dsimp at hb hX hY; subst hb; subst hX; subst hY; rfl

lemma iso_shift_right {C : Type (u + 1)} [Category.{u} C] {X Y Z : C}
    {f : X ⟶ Y} {a : X ⟶ Z} (e : Y ≅ Z) (h : f ≫ e.hom = a) : f = a ≫ e.inv :=
  (Category.comp_id f).symm.trans ((congrArg (f ≫ ·) e.hom_inv_id.symm).trans
    ((Category.assoc f e.hom e.inv).symm.trans (congrArg (· ≫ e.inv) h)))

lemma iso_shift_assoc {C : Type (u + 1)} [Category.{u} C] {W X Y Z : C}
    {f : W ⟶ Y} {a : W ⟶ X} {b : X ⟶ Z} (e : Y ≅ Z) (h : f ≫ e.hom = a ≫ b) :
    f = a ≫ b ≫ e.inv :=
  (iso_shift_right e h).trans (Category.assoc a b e.inv)

lemma iso_cancel_tail {C : Type (u + 1)} [Category.{u} C] {W X Y Z : C}
    (e : Y ≅ Z) (a : W ⟶ X) (b : X ⟶ Z) :
    a ≫ (b ≫ e.inv) ≫ e.hom = a ≫ b := by
  rw [Category.assoc b, e.inv_hom_id, Category.comp_id]

lemma iso_cancel_mid {C : Type (u + 1)} [Category.{u} C] {V W Y Z : C}
    (e : Y ≅ Z) (a : W ⟶ Z) (b : Z ⟶ V) :
    (a ≫ e.inv) ≫ e.hom ≫ b = a ≫ b := by
  rw [Category.assoc, e.inv_hom_id_assoc]

lemma eqToHom_cancel_mid3 {C : Type (u + 1)} [Category.{u} C] {A B D E V : C}
    (h₁ : A = B) (f : B ⟶ D) (h₂ : E = D) (g : D ⟶ V) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫ g = eqToHom h₁ ≫ f ≫ g := by
  cases h₁; cases h₂; simp

lemma eqToHom_cancel_after {C : Type (u + 1)} [Category.{u} C] {A B D V : C}
    (f : A ⟶ B) (h : D = B) (g : B ⟶ V) :
    (f ≫ eqToHom h.symm) ≫ eqToHom h ≫ g = f ≫ g := by
  cases h; simp

lemma iso_eqToHom_hom_inv {C : Type (u + 1)} [Category.{u} C] {X Y Z : C}
    (e : Y ≅ Z) (h : X = Z) :
    (e.hom ≫ eqToHom h.symm) ≫ eqToHom h ≫ e.inv = 𝟙 Y := by
  cases h; simp

lemma iso_eqToHom_inv_hom {C : Type (u + 1)} [Category.{u} C] {X Y Z : C}
    (e : Y ≅ Z) (h : X = Z) :
    (eqToHom h ≫ e.inv) ≫ e.hom ≫ eqToHom h.symm = 𝟙 X := by
  cases h; simp

lemma eqToHom_cancel_mid {C : Type (u + 1)} [Category.{u} C] {A B D E : C}
    (h₁ : A = B) (h₂ : D = B) (f : B ⟶ E) :
    (eqToHom h₁ ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫ f = eqToHom h₁ ≫ f := by
  cases h₁; cases h₂; simp

lemma eqToHom_cancel_pair {C : Type (u + 1)} [Category.{u} C] {A B : C}
    (h₁ : A = B) (h₂ : B = A) : eqToHom h₁ ≫ eqToHom h₂ = 𝟙 A := by
  cases h₁; simp

section FixedField

variable (K : Type u) [Field K]

noncomputable abbrev baseScheme : Scheme.{u} := Spec (.of (BaseRing K))

noncomputable abbrev nodeScheme : Scheme.{u} := Spec (.of (NodeRing K))

noncomputable abbrev autScheme : Scheme.{u} := Spec (.of (AutRing K))

noncomputable def nodeMor : nodeScheme K ⟶ baseScheme K :=
  Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (NodeRing K)))

noncomputable def autMor : autScheme K ⟶ baseScheme K :=
  Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (AutRing K)))

noncomputable def baseOver : Over (baseScheme K) := Over.mk (𝟙 (baseScheme K))

noncomputable def autOver : Over (baseScheme K) := Over.mk (autMor K)

noncomputable def termOver (T : Over (baseScheme K)) : T ⟶ baseOver K :=
  Over.homMk T.hom (Category.comp_id T.hom)

lemma termOver_unique {T : Over (baseScheme K)} (g : T ⟶ baseOver K) : g = termOver K T :=
  Over.OverMorphism.ext ((Category.comp_id g.left).symm.trans (Over.w g))

noncomputable def autIdOver (T : Over (baseScheme K)) : T ⟶ autOver K :=
  Over.homMk (T.hom ≫ Spec.map (CommRingCat.ofHom (autIdHom K).toRingHom)) (by
    change (T.hom ≫ Spec.map (CommRingCat.ofHom (autIdHom K).toRingHom)) ≫ autMor K = T.hom
    rw [Category.assoc, autMor, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (autIdHom K).toRingHom.comp (algebraMap (BaseRing K) (AutRing K)) =
        RingHom.id (BaseRing K) := RingHom.ext (autIdHom K).commutes
    rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])

lemma nodeMor_isOfFinitePresentation : IsOfFinitePresentation (nodeMor K) := by
  have hfp : (algebraMap (BaseRing K) (NodeRing K)).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (nodeRing_finitePresentation K)
  have : LocallyOfFinitePresentation (nodeMor K) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hfp
  exact ⟨inferInstance, inferInstance, inferInstance⟩

lemma nodeMor_flat : Flat (nodeMor K) := by
  have hfl : (algebraMap (BaseRing K) (NodeRing K)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (nodeRing_flat K)
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hfl

lemma nodeMor_isProper : IsProper (nodeMor K) := by
  have hfin : (algebraMap (BaseRing K) (NodeRing K)).Finite :=
    RingHom.finite_algebraMap.mpr (nodeRing_finite K)
  have : IsFinite (nodeMor K) := (IsFinite.SpecMap_iff _).mpr hfin
  exact inferInstance

lemma id_isOfFinitePresentation : IsOfFinitePresentation (𝟙 (baseScheme K)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

lemma id_isSeparated : IsSeparated (𝟙 (baseScheme K)) := inferInstance

noncomputable def stdObj (T : Over (baseScheme K)) :
    MorCFG (nodeMor K) (𝟙 (baseScheme K)) where
  base := T
  hom := pullback.lift (pullback.snd (nodeMor K) T.hom ≫ T.hom)
    (pullback.snd (nodeMor K) T.hom) (Category.comp_id _)
  over_base := pullback.lift_snd _ _ _

lemma morCFG_eq_stdObj (c : MorCFG (nodeMor K) (𝟙 (baseScheme K))) :
    c = stdObj K c.base := by
  cases c with
  | mk T h hover =>
    dsimp [stdObj]
    congr 1
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hover, Category.assoc, ← pullback.condition, Category.comp_id]
    · rw [pullback.lift_snd, hover]

noncomputable def stdPullX {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    pullback (nodeMor K) T₁.hom ⟶ pullback (nodeMor K) T₂.hom :=
  pullback.lift (pullback.fst (nodeMor K) T₁.hom)
    (pullback.snd (nodeMor K) T₁.hom ≫ g.left)
    (by rw [Category.assoc, Over.w g, pullback.condition])

lemma stdPullX_isPullback {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    IsPullback (stdPullX K g) (pullback.snd (nodeMor K) T₁.hom)
      (pullback.snd (nodeMor K) T₂.hom) g.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have hfst : stdPullX K g ≫ pullback.fst (nodeMor K) T₂.hom =
      pullback.fst (nodeMor K) T₁.hom := pullback.lift_fst _ _ _
  refine ⟨⟨by rw [hfst, Over.w g, pullback.condition]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.fst s.snd (by rw [s.condition, ← Over.w g]))
    (fun s => by rw [hfst, pullback.lift_fst])
    (fun s => pullback.lift_snd _ _ _)
    (fun s m hm1 hm2 => pullback.hom_ext (by rw [pullback.lift_fst, ← hm1, hfst])
      (by rw [pullback.lift_snd, hm2]))⟩⟩

noncomputable def stdPullY {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    pullback (𝟙 (baseScheme K)) T₁.hom ⟶ pullback (𝟙 (baseScheme K)) T₂.hom :=
  pullback.lift (pullback.fst (𝟙 (baseScheme K)) T₁.hom)
    (pullback.snd (𝟙 (baseScheme K)) T₁.hom ≫ g.left)
    (by rw [Category.assoc, Over.w g, pullback.condition])

lemma stdPullY_isPullback {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    IsPullback (stdPullY K g) (pullback.snd (𝟙 (baseScheme K)) T₁.hom)
      (pullback.snd (𝟙 (baseScheme K)) T₂.hom) g.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have hfst : stdPullY K g ≫ pullback.fst (𝟙 (baseScheme K)) T₂.hom =
      pullback.fst (𝟙 (baseScheme K)) T₁.hom := pullback.lift_fst _ _ _
  refine ⟨⟨by rw [hfst, Over.w g, pullback.condition]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.fst s.snd (by rw [s.condition, ← Over.w g]))
    (fun s => by rw [hfst, pullback.lift_fst])
    (fun s => pullback.lift_snd _ _ _)
    (fun s m hm1 hm2 => pullback.hom_ext (by rw [pullback.lift_fst, ← hm1, hfst])
      (by rw [pullback.lift_snd, hm2]))⟩⟩

noncomputable def stdPull {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    stdObj K T₁ ⟶ stdObj K T₂ where
  baseHom := g
  mapX := stdPullX K g
  mapY := stdPullY K g
  isPullbackX := stdPullX_isPullback K g
  isPullbackY := stdPullY_isPullback K g
  comm := by
    apply pullback.hom_ext
    · have hL : (stdObj K T₁).hom ≫ stdPullY K g ≫ pullback.fst (𝟙 (baseScheme K)) T₂.hom =
          pullback.snd (nodeMor K) T₁.hom ≫ T₁.hom := by
        unfold stdObj stdPullY
        rw [pullback.lift_fst, pullback.lift_fst]
      have hR : stdPullX K g ≫ (stdObj K T₂).hom ≫ pullback.fst (𝟙 (baseScheme K)) T₂.hom =
          pullback.snd (nodeMor K) T₁.hom ≫ T₁.hom := by
        have h1 : stdPullX K g ≫ (stdObj K T₂).hom ≫ pullback.fst (𝟙 (baseScheme K)) T₂.hom =
            stdPullX K g ≫ pullback.snd (nodeMor K) T₂.hom ≫ T₂.hom :=
          congrArg (stdPullX K g ≫ ·) (pullback.lift_fst _ _ _)
        have h2 : stdPullX K g ≫ pullback.snd (nodeMor K) T₂.hom ≫ T₂.hom =
            (pullback.snd (nodeMor K) T₁.hom ≫ g.left) ≫ T₂.hom :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T₂.hom) (pullback.lift_snd _ _ _))
        exact h1.trans (h2.trans ((Category.assoc _ _ _).trans
          (congrArg (pullback.snd (nodeMor K) T₁.hom ≫ ·) (Over.w g))))
      exact (Category.assoc _ _ _).trans (hL.trans (hR.symm.trans (Category.assoc _ _ _).symm))
    · have hL : (stdObj K T₁).hom ≫ stdPullY K g ≫ pullback.snd (𝟙 (baseScheme K)) T₂.hom =
          pullback.snd (nodeMor K) T₁.hom ≫ g.left := by
        unfold stdObj stdPullY
        rw [pullback.lift_snd, pullback.lift_snd_assoc]
      have hR : stdPullX K g ≫ (stdObj K T₂).hom ≫ pullback.snd (𝟙 (baseScheme K)) T₂.hom =
          pullback.snd (nodeMor K) T₁.hom ≫ g.left := by
        unfold stdObj stdPullX
        rw [pullback.lift_snd, pullback.lift_snd]
      exact (Category.assoc _ _ _).trans (hL.trans (hR.symm.trans (Category.assoc _ _ _).symm))

abbrev SchemeNodeAut (T : Over (baseScheme K)) : Type u :=
  { α : pullback (nodeMor K) T.hom ≅ pullback (nodeMor K) T.hom //
    α.hom ≫ pullback.snd (nodeMor K) T.hom = pullback.snd (nodeMor K) T.hom }

noncomputable def schemeNodeAutPull {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂)
    (α : SchemeNodeAut K T₂) : SchemeNodeAut K T₁ :=
  let hpb := stdPullX_isPullback K g
  let h : pullback (nodeMor K) T₁.hom ⟶ pullback (nodeMor K) T₁.hom :=
    hpb.lift (stdPullX K g ≫ α.1.hom) (pullback.snd _ _)
      (by rw [Category.assoc, α.2, hpb.w])
  have hinv_snd : α.1.inv ≫ pullback.snd (nodeMor K) T₂.hom = pullback.snd (nodeMor K) T₂.hom :=
    (Iso.inv_comp_eq α.1).mpr α.2.symm
  let h' : pullback (nodeMor K) T₁.hom ⟶ pullback (nodeMor K) T₁.hom :=
    hpb.lift (stdPullX K g ≫ α.1.inv) (pullback.snd _ _)
      (by rw [Category.assoc, hinv_snd, hpb.w])
  ⟨{ hom := h
     inv := h'
     hom_inv_id := hpb.hom_ext
       (by simp [h, h', Category.assoc])
       (by simp [h, h'])
     inv_hom_id := hpb.hom_ext
       (by simp [h, h', Category.assoc])
       (by simp [h, h']) },
   hpb.lift_snd _ _ _⟩

lemma schemeNodeAutPull_fst {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂)
    (α : SchemeNodeAut K T₂) :
    (schemeNodeAutPull K g α).1.hom ≫ stdPullX K g = stdPullX K g ≫ α.1.hom :=
  (stdPullX_isPullback K g).lift_fst _ _ _

lemma schemeNodeAutPull_comp {T₀ T₁ T₂ : Over (baseScheme K)} (k : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (α : SchemeNodeAut K T₂) :
    schemeNodeAutPull K (k ≫ g) α = schemeNodeAutPull K k (schemeNodeAutPull K g α) := by
  apply Subtype.ext; apply Iso.ext
  have hcompX : stdPullX K k ≫ stdPullX K g = stdPullX K (k ≫ g) := by
    dsimp only [stdPullX]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        Over.comp_left, Category.assoc]
  apply (stdPullX_isPullback K (k ≫ g)).hom_ext
  · rw [schemeNodeAutPull_fst, ← hcompX, Category.assoc, ← schemeNodeAutPull_fst,
      ← Category.assoc, ← schemeNodeAutPull_fst, Category.assoc]
  · rw [(schemeNodeAutPull K (k ≫ g) α).2, (schemeNodeAutPull K k _).2]

noncomputable def affineNodeIso (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    pullback (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) ≅
      Spec (.of (E ⊗[BaseRing K] NodeRing K)) :=
  (pullbackSpecIso (BaseRing K) (NodeRing K) E).trans
    (Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso
        (Algebra.TensorProduct.comm (BaseRing K) E (NodeRing K)).toRingEquiv).op)

lemma affineNodeIso_hom_snd (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    (affineNodeIso K E).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[BaseRing K] NodeRing K))) =
      pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) := by
  unfold affineNodeIso nodeMor
  rw [Iso.trans_hom, Category.assoc]
  change (pullbackSpecIso (BaseRing K) (NodeRing K) E).hom ≫
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.comm (BaseRing K) E (NodeRing K)).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[BaseRing K] NodeRing K)))) = _
  rw [← Spec.map_comp]
  have hcomm :
      CommRingCat.ofHom (algebraMap E (E ⊗[BaseRing K] NodeRing K)) ≫
        CommRingCat.ofHom
          (Algebra.TensorProduct.comm (BaseRing K) E (NodeRing K)).toRingEquiv.toRingHom =
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := BaseRing K) (A := NodeRing K) (B := E)).toRingHom := by
    ext x; rfl
  rw [hcomm]; exact pullbackSpecIso_hom_snd (BaseRing K) (NodeRing K) E

noncomputable def affineAutOfAlgEquiv (E : Type u) [CommRing E] [Algebra (BaseRing K) E]
    (e : E ⊗[BaseRing K] NodeRing K ≃ₐ[E] E ⊗[BaseRing K] NodeRing K) :
    SchemeNodeAut K (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E)))) :=
  let spIso : Spec (.of (E ⊗[BaseRing K] NodeRing K)) ≅ Spec (.of (E ⊗[BaseRing K] NodeRing K)) :=
    { hom := Spec.map (CommRingCat.ofHom e.toRingHom)
      inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
          RingHom.ext e.apply_symm_apply
        rw [this, CommRingCat.ofHom_id, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
          RingHom.ext e.symm_apply_apply
        rw [this, CommRingCat.ofHom_id, Spec.map_id] }
  ⟨(affineNodeIso K E).trans (spIso.trans (affineNodeIso K E).symm), by
    dsimp [spIso]
    rw [Category.assoc, Category.assoc,
      show (affineNodeIso K E).inv ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap E _)) by
        rw [← affineNodeIso_hom_snd, Iso.inv_hom_id_assoc],
      ← Spec.map_comp]
    rw [show CommRingCat.ofHom (algebraMap E (E ⊗[BaseRing K] NodeRing K)) ≫
        CommRingCat.ofHom (e : E ⊗[BaseRing K] NodeRing K →+* _) =
        CommRingCat.ofHom (algebraMap E (E ⊗[BaseRing K] NodeRing K)) from
          CommRingCat.hom_ext (RingHom.ext e.commutes),
      affineNodeIso_hom_snd]⟩

lemma affineAutOfAlgEquiv_bijective (E : Type u) [CommRing E] [Algebra (BaseRing K) E] :
    Function.Bijective (affineAutOfAlgEquiv K E) := by
  constructor
  · intro e₁ e₂ h
    have hhom : Spec.map (CommRingCat.ofHom e₁.toRingHom) =
        Spec.map (CommRingCat.ofHom e₂.toRingHom) := by
      have h1 := congrArg (fun a : SchemeNodeAut K _ =>
        (affineNodeIso K E).inv ≫ a.1.hom ≫ (affineNodeIso K E).hom) h
      simpa [affineAutOfAlgEquiv, Category.assoc] using h1
    have hrh := Quiver.Hom.op_inj (Scheme.Spec.map_injective hhom)
    exact AlgEquiv.ext fun x => congrArg (fun k => k.hom x) hrh
  · intro α
    let β : Spec (.of (E ⊗[BaseRing K] NodeRing K)) ≅ Spec (.of (E ⊗[BaseRing K] NodeRing K)) :=
      (affineNodeIso K E).symm.trans (α.1.trans (affineNodeIso K E))
    let f := (Scheme.Spec.preimage β.hom).unop
    have hf : Spec.map f = β.hom := Scheme.Spec.map_preimage β.hom
    let g := (Scheme.Spec.preimage β.inv).unop
    have hg : Spec.map g = β.inv := Scheme.Spec.map_preimage β.inv
    have hfg : g.hom.comp f.hom = RingHom.id _ := spec_map_ofHom_inj (by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
        hf, hg, β.inv_hom_id, CommRingCat.ofHom_id, Spec.map_id])
    have hgf : f.hom.comp g.hom = RingHom.id _ := spec_map_ofHom_inj (by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, CommRingCat.ofHom_hom,
        hf, hg, β.hom_inv_id, CommRingCat.ofHom_id, Spec.map_id])
    have hcomm : ∀ c : E, f.hom (algebraMap E _ c) = algebraMap E _ c := by
      suffices f.hom.comp (algebraMap E _) = algebraMap E _ from DFunLike.congr_fun this
      refine spec_map_ofHom_inj ?_
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, hf]
      dsimp [β]
      have hα2 : α.1.hom ≫
          pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) =
          pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) := α.2
      rw [Category.assoc, Category.assoc, affineNodeIso_hom_snd, hα2,
        ← affineNodeIso_hom_snd, Iso.inv_hom_id_assoc]
    let e : E ⊗[BaseRing K] NodeRing K ≃ₐ[E] E ⊗[BaseRing K] NodeRing K :=
      { toFun := f.hom
        invFun := g.hom
        left_inv := DFunLike.congr_fun hfg
        right_inv := DFunLike.congr_fun hgf
        map_mul' := map_mul f.hom
        map_add' := map_add f.hom
        commutes' := hcomm }
    refine ⟨e, ?_⟩
    apply Subtype.ext; apply Iso.ext
    have he : Spec.map (CommRingCat.ofHom e.toRingHom) = β.hom := by
      have hef : CommRingCat.ofHom e.toRingHom = f := rfl
      rw [hef]; exact hf
    dsimp [affineAutOfAlgEquiv, β] at he ⊢
    rw [he]
    simp [Category.assoc]

noncomputable def univNodeAut : SchemeNodeAut K (autOver K) :=
  affineAutOfAlgEquiv K (AutRing K)
    (autEquivAlgEquiv K (AutRing K) (AlgHom.id (BaseRing K) (AutRing K)))

noncomputable def autOverToSchemeAut (T : Over (baseScheme K)) (γ : T ⟶ autOver K) :
    SchemeNodeAut K T :=
  schemeNodeAutPull K γ (univNodeAut K)

lemma autOverToSchemeAut_natural {T₁ T₂ : Over (baseScheme K)} (k : T₁ ⟶ T₂)
    (γ : T₂ ⟶ autOver K) :
    autOverToSchemeAut K T₁ (k ≫ γ) = schemeNodeAutPull K k (autOverToSchemeAut K T₂ γ) :=
  schemeNodeAutPull_comp K k γ (univNodeAut K)

noncomputable def mkAutOverHom (E : Type u) [CommRing E] [Algebra (BaseRing K) E]
    (f : AutRing K →ₐ[BaseRing K] E) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) ⟶ autOver K :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    dsimp [autOver, autMor]
    rw [← Spec.map_comp]; apply congrArg Spec.map
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r; exact f.commutes r)

lemma autOverToSchemeAut_affine_eq (E : Type u) [CommRing E] [Algebra (BaseRing K) E]
    (f : AutRing K →ₐ[BaseRing K] E) :
    autOverToSchemeAut K (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))))
      (mkAutOverHom K E f) =
    affineAutOfAlgEquiv K E (autEquivAlgEquiv K E f) := by
  let g := mkAutOverHom K E f
  let tmap : AutRing K ⊗[BaseRing K] NodeRing K →+* E ⊗[BaseRing K] NodeRing K :=
    (Algebra.TensorProduct.map f (AlgHom.id (BaseRing K) (NodeRing K))).toRingHom
  have hpull : (affineNodeIso K E).inv ≫ stdPullX K g =
      Spec.map (CommRingCat.ofHom tmap) ≫ (affineNodeIso K (AutRing K)).inv := by
    apply pullback.hom_ext
    · simp only [stdPullX, Category.assoc, pullback.lift_fst]
      have hfst : ∀ (R : Type u) [CommRing R] [Algebra (BaseRing K) R],
          (affineNodeIso K R).inv ≫
            pullback.fst (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R))) =
            Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := BaseRing K) (A := R)
                (B := NodeRing K)).toRingHom) := by
        intro R _ _
        unfold affineNodeIso nodeMor
        rw [Iso.trans_inv, Category.assoc, pullbackSpecIso_inv_fst]
        change Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.comm (BaseRing K) R (NodeRing K)).symm.toRingEquiv.toRingHom) ≫
          Spec.map _ = _
        rw [← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro x; rfl
      change (affineNodeIso K E).inv ≫
          pullback.fst (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E))) =
        Spec.map (CommRingCat.ofHom tmap) ≫ (affineNodeIso K (AutRing K)).inv ≫
          pullback.fst (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (AutRing K))))
      rw [hfst E, hfst (AutRing K), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
      change (1 : E) ⊗ₜ[BaseRing K] x = (f 1) ⊗ₜ[BaseRing K] x
      rw [map_one]
    · simp only [stdPullX, Category.assoc, pullback.lift_snd]
      have hsnd : ∀ (R : Type u) [CommRing R] [Algebra (BaseRing K) R],
          (affineNodeIso K R).inv ≫
            pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R))) =
            Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[BaseRing K] NodeRing K))) := by
        intro R _ _
        rw [← affineNodeIso_hom_snd, Iso.inv_hom_id_assoc]
      change ((affineNodeIso K E).inv ≫
          pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) E)))) ≫
          g.left =
        Spec.map (CommRingCat.ofHom tmap) ≫ (affineNodeIso K (AutRing K)).inv ≫
          pullback.snd (nodeMor K) (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (AutRing K))))
      rw [hsnd E, hsnd (AutRing K)]
      change Spec.map (CommRingCat.ofHom (algebraMap E _)) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro a; rfl
  apply Subtype.ext; apply Iso.ext
  apply (stdPullX_isPullback K g).hom_ext
  · rw [autOverToSchemeAut, schemeNodeAutPull_fst]
    rw [← cancel_epi (affineNodeIso K E).inv]
    have hL : (affineNodeIso K E).inv ≫ stdPullX K g ≫ (univNodeAut K).1.hom =
        Spec.map (CommRingCat.ofHom tmap) ≫
          Spec.map (CommRingCat.ofHom
            (autEquivAlgEquiv K (AutRing K) (AlgHom.id _ _)).toRingHom) ≫
          (affineNodeIso K (AutRing K)).inv := by
      have h1 : (affineNodeIso K (AutRing K)).inv ≫ (univNodeAut K).1.hom =
          Spec.map (CommRingCat.ofHom
            (autEquivAlgEquiv K (AutRing K) (AlgHom.id _ _)).toRingHom) ≫
            (affineNodeIso K (AutRing K)).inv :=
        Iso.inv_hom_id_assoc (affineNodeIso K (AutRing K)) _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hpull).trans
        ((Category.assoc _ _ _).trans (congrArg _ h1)))
    have hR : (affineNodeIso K E).inv ≫
        (affineAutOfAlgEquiv K E (autEquivAlgEquiv K E f)).1.hom ≫ stdPullX K g =
        Spec.map (CommRingCat.ofHom (autEquivAlgEquiv K E f).toRingHom) ≫
          Spec.map (CommRingCat.ofHom tmap) ≫
          (affineNodeIso K (AutRing K)).inv := by
      have h1 : (affineNodeIso K E).inv ≫
          (affineAutOfAlgEquiv K E (autEquivAlgEquiv K E f)).1.hom =
          Spec.map (CommRingCat.ofHom (autEquivAlgEquiv K E f).toRingHom) ≫
            (affineNodeIso K E).inv :=
        Iso.inv_hom_id_assoc (affineNodeIso K E) _
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans (congrArg _ hpull)))
    rw [hL, hR, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact autEquivAlgEquiv_natural K f (AlgHom.id _ _) x
  · rw [(autOverToSchemeAut K _ g).2, (affineAutOfAlgEquiv K E _).2]

lemma autOverToSchemeAut_id (T : Over (baseScheme K)) :
    (autOverToSchemeAut K T (autIdOver K T)).1 = Iso.refl _ := by
  let sOver : Over (baseScheme K) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (BaseRing K))))
  have halg : algebraMap (BaseRing K) (BaseRing K) = RingHom.id _ := rfl
  let gId : sOver ⟶ autOver K := mkAutOverHom K (BaseRing K) (autIdHom K)
  have hsId : (autOverToSchemeAut K sOver gId).1 = Iso.refl _ := by
    have h := congrArg Subtype.val (autOverToSchemeAut_affine_eq K (BaseRing K) (autIdHom K))
    have hid : autEquivAlgEquiv K (BaseRing K) (autIdHom K) = AlgEquiv.refl :=
      autEquivAlgEquiv_id K (BaseRing K)
    change (autOverToSchemeAut K sOver gId).1 = _ at h
    rw [h, hid]
    apply Iso.ext
    have h1 : (affineAutOfAlgEquiv K (BaseRing K) AlgEquiv.refl).1.hom = 𝟙 _ := by
      have hid_s : Spec.map (CommRingCat.ofHom
          (RingHom.id (BaseRing K ⊗[BaseRing K] NodeRing K))) = 𝟙 _ := by
        rw [CommRingCat.ofHom_id, Spec.map_id]
      change (affineNodeIso K (BaseRing K)).hom ≫
          Spec.map (CommRingCat.ofHom (RingHom.id (BaseRing K ⊗[BaseRing K] NodeRing K))) ≫
          (affineNodeIso K (BaseRing K)).inv = 𝟙 _
      rw [hid_s, Category.id_comp, Iso.hom_inv_id]
    exact h1
  let k : T ⟶ sOver := Over.homMk T.hom (by
    change T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (BaseRing K))) = T.hom
    rw [halg, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
  have hfac : autIdOver K T = k ≫ gId := Over.OverMorphism.ext rfl
  rw [hfac, autOverToSchemeAut_natural]
  apply Iso.ext
  apply (stdPullX_isPullback K k).hom_ext
  · change (schemeNodeAutPull K k (autOverToSchemeAut K sOver gId)).1.hom ≫ stdPullX K k =
      𝟙 _ ≫ stdPullX K k
    rw [schemeNodeAutPull_fst, hsId, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · change (schemeNodeAutPull K k (autOverToSchemeAut K sOver gId)).1.hom ≫ pullback.snd _ _ =
      𝟙 _ ≫ pullback.snd _ _
    rw [(schemeNodeAutPull K k _).2, Category.id_comp]

lemma autOverToSchemeAut_spec_bijective {R : CommRingCat.{u}}
    (hR : Spec R ⟶ baseScheme K) :
    Function.Bijective (autOverToSchemeAut K (Over.mk hR)) := by
  rcases R with ⟨R, instR⟩
  let φ := (Scheme.Spec.preimage hR).unop
  have hR_eq : hR = Spec.map φ := (Scheme.Spec.map_preimage hR).symm
  rw [hR_eq]
  let _ : Algebra (BaseRing K) R := φ.hom.toAlgebra
  have hφ_eq : φ = CommRingCat.ofHom (algebraMap (BaseRing K) R) := rfl
  rw [hφ_eq]
  let toOver : (AutRing K →ₐ[BaseRing K] R) ≃
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R))) ⟶ autOver K) :=
    { toFun := mkAutOverHom K R
      invFun := fun γ =>
        let ψ := (Scheme.Spec.preimage γ.left).unop
        { toRingHom := ψ.hom
          commutes' := fun r => by
            have hw : γ.left ≫ Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) (AutRing K))) =
                Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R)) := Over.w γ
            have hψ : Spec.map (CommRingCat.ofHom ψ.hom) = γ.left :=
              Scheme.Spec.map_preimage γ.left
            have hw' : Spec.map (CommRingCat.ofHom (ψ.hom.comp (algebraMap (BaseRing K) (AutRing K)))) =
                Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R)) := by
              rw [CommRingCat.ofHom_comp, Spec.map_comp, hψ]; exact hw
            exact DFunLike.congr_fun (spec_map_ofHom_inj hw') r }
      left_inv := fun f => by
        ext x
        have hp : Spec.map (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom f.toRingHom))).unop =
            Spec.map (CommRingCat.ofHom f.toRingHom) := Scheme.Spec.map_preimage _
        exact DFunLike.congr_fun
          (congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hp))) x
      right_inv := fun γ => Over.OverMorphism.ext (Scheme.Spec.map_preimage γ.left) }
  let T₀ : Over (baseScheme K) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) R)))
  have happ : ∀ f : AutRing K →ₐ[BaseRing K] R,
      autOverToSchemeAut K T₀ (toOver f) =
        affineAutOfAlgEquiv K R (autEquivAlgEquiv K R f) :=
    autOverToSchemeAut_affine_eq K R
  have hbij1 := affineAutOfAlgEquiv_bijective K R
  have hbij2 := (autEquivAlgEquiv K R).bijective
  refine ⟨fun γ₁ γ₂ h => ?_, fun α => ?_⟩
  · have h' : autOverToSchemeAut K T₀ (toOver (toOver.symm γ₁)) =
        autOverToSchemeAut K T₀ (toOver (toOver.symm γ₂)) := by
      rw [toOver.apply_symm_apply, toOver.apply_symm_apply]; exact h
    rw [happ, happ] at h'
    exact toOver.symm.injective (hbij2.1 (hbij1.1 h'))
  · obtain ⟨e, rfl⟩ := hbij1.2 α
    obtain ⟨f, rfl⟩ := hbij2.2 e
    exact ⟨toOver f, happ f⟩

lemma autOverToSchemeAut_bijective (T : Over (baseScheme K)) :
    Function.Bijective (autOverToSchemeAut K T) := by
  let 𝒱 := T.left.affineCover
  let vOver : ∀ j : 𝒱.I₀, Over (baseScheme K) := fun j => Over.mk (𝒱.f j ≫ T.hom)
  let vMap : ∀ j : 𝒱.I₀, vOver j ⟶ T := fun j => Over.homMk (𝒱.f j) rfl
  have hinj : Function.Injective (autOverToSchemeAut K T) := by
    intro γ₁ γ₂ h
    apply Over.OverMorphism.ext
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun j => ?_
    have hj : autOverToSchemeAut K (vOver j) (vMap j ≫ γ₁) =
        autOverToSchemeAut K (vOver j) (vMap j ≫ γ₂) := by
      rw [autOverToSchemeAut_natural, autOverToSchemeAut_natural, h]
    exact congrArg CommaMorphism.left
      ((autOverToSchemeAut_spec_bijective K (𝒱.f j ≫ T.hom)).1 hj)
  refine ⟨hinj, fun α => ?_⟩
  have hex : ∀ j : 𝒱.I₀, ∃ γj : vOver j ⟶ autOver K,
      autOverToSchemeAut K (vOver j) γj = schemeNodeAutPull K (vMap j) α :=
    fun j => (autOverToSchemeAut_spec_bijective K (𝒱.f j ≫ T.hom)).2 _
  choose γj hγj using hex
  have hglue : ∀ i j : 𝒱.I₀,
      pullback.fst (𝒱.f i) (𝒱.f j) ≫ (γj i).left =
        pullback.snd (𝒱.f i) (𝒱.f j) ≫ (γj j).left := by
    intro i j
    let Wij := pullback (𝒱.f i) (𝒱.f j)
    let 𝒲 := Wij.affineCover
    refine Scheme.Cover.hom_ext 𝒲 _ _ fun l => ?_
    let wOver : Over (baseScheme K) :=
      Over.mk (𝒲.f l ≫ pullback.fst (𝒱.f i) (𝒱.f j) ≫ 𝒱.f i ≫ T.hom)
    let a : wOver ⟶ vOver i := Over.homMk (𝒲.f l ≫ pullback.fst (𝒱.f i) (𝒱.f j)) rfl
    let b : wOver ⟶ vOver j := Over.homMk (𝒲.f l ≫ pullback.snd (𝒱.f i) (𝒱.f j)) (by
      dsimp [wOver, vOver]
      rw [Category.assoc, ← pullback.condition_assoc])
    have hab : a ≫ vMap i = b ≫ vMap j := Over.OverMorphism.ext (by
      change (𝒲.f l ≫ pullback.fst (𝒱.f i) (𝒱.f j)) ≫ 𝒱.f i =
        (𝒲.f l ≫ pullback.snd (𝒱.f i) (𝒱.f j)) ≫ 𝒱.f j
      rw [Category.assoc, Category.assoc, pullback.condition])
    have heq : autOverToSchemeAut K wOver (a ≫ γj i) =
        autOverToSchemeAut K wOver (b ≫ γj j) := by
      rw [autOverToSchemeAut_natural, hγj i, ← schemeNodeAutPull_comp, hab,
        schemeNodeAutPull_comp, ← hγj j, ← autOverToSchemeAut_natural]
    have h0 := congrArg CommaMorphism.left
      ((autOverToSchemeAut_spec_bijective K wOver.hom).1 heq)
    change (𝒲.f l ≫ pullback.fst (𝒱.f i) (𝒱.f j)) ≫ (γj i).left =
      (𝒲.f l ≫ pullback.snd (𝒱.f i) (𝒱.f j)) ≫ (γj j).left at h0
    simpa only [Category.assoc] using h0
  let γleft : T.left ⟶ autScheme K := 𝒱.glueMorphisms (fun j => (γj j).left) hglue
  have hγ_over : γleft ≫ autMor K = T.hom := by
    refine Scheme.Cover.hom_ext 𝒱 _ _ fun j => ?_
    have hgl : 𝒱.f j ≫ γleft = (γj j).left := 𝒱.ι_glueMorphisms _ hglue j
    rw [← Category.assoc, hgl]; exact Over.w (γj j)
  let γ : T ⟶ autOver K := Over.homMk γleft hγ_over
  refine ⟨γ, ?_⟩
  apply Subtype.ext; apply Iso.ext
  let 𝒰X := Scheme.Pullback.openCoverOfRight 𝒱 (nodeMor K) T.hom
  refine Scheme.Cover.hom_ext 𝒰X _ _ fun j => ?_
  have hmap : vMap j ≫ γ = γj j := Over.OverMorphism.ext (𝒱.ι_glueMorphisms _ hglue j)
  have hj : (schemeNodeAutPull K (vMap j) (autOverToSchemeAut K T γ)).1.hom =
      (schemeNodeAutPull K (vMap j) α).1.hom := by
    rw [← autOverToSchemeAut_natural, hmap, hγj j]
  have hcover_eq : 𝒰X.f j = stdPullX K (vMap j) := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (by rw [Category.comp_id]; exact (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have hf1 := schemeNodeAutPull_fst K (vMap j) (autOverToSchemeAut K T γ)
  have hf2 := schemeNodeAutPull_fst K (vMap j) α
  exact (congrArg (· ≫ _) hcover_eq).trans (hf1.symm.trans ((congrArg (· ≫ _) hj).trans hf2))

noncomputable def autOverToMorHom {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂)
    (γ : T₁ ⟶ autOver K) : stdObj K T₁ ⟶ stdObj K T₂ where
  baseHom := g
  mapX := (autOverToSchemeAut K T₁ γ).1.hom ≫ stdPullX K g
  mapY := stdPullY K g
  isPullbackX := by
    have h1 : IsPullback (autOverToSchemeAut K T₁ γ).1.hom
        (pullback.snd (nodeMor K) T₁.hom) (pullback.snd (nodeMor K) T₁.hom) (𝟙 T₁.left) :=
      IsPullback.of_horiz_isIso ⟨by rw [(autOverToSchemeAut K T₁ γ).2, Category.comp_id]⟩
    have h2 := h1.paste_horiz (stdPullX_isPullback K g); rw [Category.id_comp] at h2; exact h2
  isPullbackY := stdPullY_isPullback K g
  comm := by
    apply pullback.hom_ext
    · dsimp [stdObj, stdPullX, stdPullY]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc]
      rw [reassoc_of% (autOverToSchemeAut K T₁ γ).2, Over.w g]
    · dsimp [stdObj, stdPullX, stdPullY]
      simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [reassoc_of% (autOverToSchemeAut K T₁ γ).2]

lemma autOverToMorHom_bijective {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    Function.Bijective (fun γ : T₁ ⟶ autOver K =>
      (⟨autOverToMorHom K g γ, rfl⟩ : { φ : stdObj K T₁ ⟶ stdObj K T₂ // φ.baseHom = g })) := by
  have hYuniq : ∀ φ : stdObj K T₁ ⟶ stdObj K T₂, φ.baseHom = g → φ.mapY = stdPullY K g := by
    intro φ hφ
    apply pullback.hom_ext
    · have hc2 := pullback.condition (f := 𝟙 (baseScheme K)) (g := T₂.hom)
      have hc1 := pullback.condition (f := 𝟙 (baseScheme K)) (g := T₁.hom)
      rw [Category.comp_id] at hc1 hc2
      have hwY : φ.mapY ≫ pullback.snd (𝟙 (baseScheme K)) T₂.hom =
          pullback.snd (𝟙 (baseScheme K)) T₁.hom ≫ g.left := by
        rw [← hφ]; exact φ.isPullbackY.w
      dsimp only [stdObj, stdPullY]
      rw [pullback.lift_fst, hc2, ← Category.assoc]
      exact (congrArg (· ≫ T₂.hom) hwY).trans
        ((Category.assoc _ g.left T₂.hom).trans ((congrArg _ (Over.w g)).trans hc1.symm))
    · dsimp only [stdObj, stdPullY]
      rw [pullback.lift_snd, ← hφ]; exact φ.isPullbackY.w
  constructor
  · intro γ₁ γ₂ h
    have hX : (autOverToSchemeAut K T₁ γ₁).1.hom ≫ stdPullX K g =
        (autOverToSchemeAut K T₁ γ₂).1.hom ≫ stdPullX K g :=
      congrArg (fun q => q.1.mapX) h
    have hα : autOverToSchemeAut K T₁ γ₁ = autOverToSchemeAut K T₁ γ₂ := by
      apply Subtype.ext; apply Iso.ext
      apply (stdPullX_isPullback K g).hom_ext hX
      rw [(autOverToSchemeAut K T₁ γ₁).2, (autOverToSchemeAut K T₁ γ₂).2]
    exact (autOverToSchemeAut_bijective K T₁).1 hα
  · rintro ⟨φ, hφ⟩
    have hpb1 := stdPullX_isPullback K g
    have hpb2 : IsPullback φ.mapX (pullback.snd _ _) (pullback.snd _ _) g.left :=
      hφ ▸ φ.isPullbackX
    let u : pullback (nodeMor K) T₁.hom ⟶ pullback (nodeMor K) T₁.hom :=
      hpb1.lift φ.mapX (pullback.snd _ _) hpb2.w
    let v : pullback (nodeMor K) T₁.hom ⟶ pullback (nodeMor K) T₁.hom :=
      hpb2.lift (stdPullX K g) (pullback.snd _ _) hpb1.w
    let α : SchemeNodeAut K T₁ :=
      ⟨{ hom := u
         inv := v
         hom_inv_id := hpb2.hom_ext
           (by
             have hv1 : v ≫ φ.mapX = stdPullX K g := hpb2.lift_fst _ _ _
             have hu1 : u ≫ stdPullX K g = φ.mapX := hpb1.lift_fst _ _ _
             exact (Category.assoc u v _).trans ((congrArg (u ≫ ·) hv1).trans
               (hu1.trans (Category.id_comp _).symm)))
           (by
             have hv2 : v ≫ pullback.snd (nodeMor K) T₁.hom = pullback.snd (nodeMor K) T₁.hom :=
               hpb2.lift_snd _ _ _
             have hu2 : u ≫ pullback.snd (nodeMor K) T₁.hom = pullback.snd (nodeMor K) T₁.hom :=
               hpb1.lift_snd _ _ _
             exact (Category.assoc u v _).trans ((congrArg (u ≫ ·) hv2).trans
               (hu2.trans (Category.id_comp _).symm)))
         inv_hom_id := hpb1.hom_ext
           (by
             have hu1 : u ≫ stdPullX K g = φ.mapX := hpb1.lift_fst _ _ _
             have hv1 : v ≫ φ.mapX = stdPullX K g := hpb2.lift_fst _ _ _
             exact (Category.assoc v u _).trans ((congrArg (v ≫ ·) hu1).trans
               (hv1.trans (Category.id_comp _).symm)))
           (by
             have hu2 : u ≫ pullback.snd (nodeMor K) T₁.hom = pullback.snd (nodeMor K) T₁.hom :=
               hpb1.lift_snd _ _ _
             have hv2 : v ≫ pullback.snd (nodeMor K) T₁.hom = pullback.snd (nodeMor K) T₁.hom :=
               hpb2.lift_snd _ _ _
             exact (Category.assoc v u _).trans ((congrArg (v ≫ ·) hu2).trans
               (hv2.trans (Category.id_comp _).symm))) },
       hpb1.lift_snd _ _ _⟩
    obtain ⟨γ, hγ⟩ := (autOverToSchemeAut_bijective K T₁).2 α
    refine ⟨γ, Subtype.ext ?_⟩
    have hX : (autOverToMorHom K g γ).mapX = φ.mapX := by
      change (autOverToSchemeAut K T₁ γ).1.hom ≫ stdPullX K g = φ.mapX
      rw [hγ]; exact hpb1.lift_fst _ _ _
    have hY : (autOverToMorHom K g γ).mapY = φ.mapY := (hYuniq φ hφ).symm
    cases φ
    dsimp [autOverToMorHom] at hX hY hφ ⊢
    subst hφ; subst hX; subst hY; rfl

lemma autOverToMorHom_precomp {T₀ T₁ T₂ : Over (baseScheme K)}
    (k : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) (γ : T₁ ⟶ autOver K) :
    stdPull K k ≫ autOverToMorHom K g γ = autOverToMorHom K (k ≫ g) (k ≫ γ) := by
  have hX : stdPullX K k ≫ (autOverToSchemeAut K T₁ γ).1.hom ≫ stdPullX K g =
      (autOverToSchemeAut K T₀ (k ≫ γ)).1.hom ≫ stdPullX K (k ≫ g) := by
    rw [autOverToSchemeAut_natural, ← Category.assoc, ← schemeNodeAutPull_fst, Category.assoc]
    congr 1
    dsimp only [stdPullX]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        Over.comp_left, Category.assoc]
  have hY : stdPullY K k ≫ stdPullY K g = stdPullY K (k ≫ g) := by
    dsimp only [stdPullY]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
        Over.comp_left, Category.assoc]
  exact morCFGHom_ext rfl hX hY

lemma autOverToMorHom_id {T₁ T₂ : Over (baseScheme K)} (g : T₁ ⟶ T₂) :
    autOverToMorHom K g (autIdOver K T₁) = stdPull K g := by
  have hX : (autOverToSchemeAut K T₁ (autIdOver K T₁)).1.hom ≫ stdPullX K g = stdPullX K g := by
    rw [autOverToSchemeAut_id, Iso.refl_hom, Category.id_comp]
  exact morCFGHom_ext rfl hX rfl

lemma fppfCovering_mem_scheme {S : Scheme.{u}} {T : Over S} (𝒰 : FppfCovering T) :
    Sieve.generate (Presieve.ofArrows (fun i => (𝒰.obj i).left) (fun i => (𝒰.map i).left)) ∈
      Scheme.fppfTopology T.left := by
  apply Precoverage.generate_mem_toGrothendieck
  rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x => ?_, fun i => ⟨𝒰.flat i, 𝒰.locallyOfFinitePresentation i⟩⟩
  obtain ⟨i, y, hy⟩ := 𝒰.jointlySurjective x
  exact ⟨i, y, hy⟩

lemma fppfCovering_yoneda_sep {T : Over (baseScheme K)} (𝒰 : FppfCovering T)
    {γ₁ γ₂ : T ⟶ autOver K} (h : ∀ i : 𝒰.Idx, 𝒰.map i ≫ γ₁ = 𝒰.map i ≫ γ₂) :
    γ₁ = γ₂ := by
  apply Over.OverMorphism.ext
  have hsh : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (autScheme K)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (autScheme K))
  let R := Presieve.ofArrows (fun i => (𝒰.obj i).left) (fun i => (𝒰.map i).left)
  have hS := hsh _ (fppfCovering_mem_scheme 𝒰)
  refine hS.isSeparatedFor.ext fun Z f hf => ?_
  rcases hf with ⟨W, a, b, ⟨i⟩, rfl⟩
  change a ≫ (𝒰.map i ≫ γ₁).left = a ≫ (𝒰.map i ≫ γ₂).left
  rw [h i]

lemma fppfCovering_yoneda_glue {T : Over (baseScheme K)} (𝒰 : FppfCovering T)
    (γ : ∀ i : 𝒰.Idx, 𝒰.obj i ⟶ autOver K)
    (hcompat : ∀ (i j : 𝒰.Idx) (W : Over (baseScheme K))
        (a : W ⟶ 𝒰.obj i) (b : W ⟶ 𝒰.obj j),
        a ≫ 𝒰.map i = b ≫ 𝒰.map j → a ≫ γ i = b ≫ γ j) :
    ∃ g : T ⟶ autOver K, ∀ i : 𝒰.Idx, 𝒰.map i ≫ g = γ i := by
  have hsh : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (autScheme K)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (autScheme K))
  let S := Sieve.generate (Presieve.ofArrows (fun i => (𝒰.obj i).left) (fun i => (𝒰.map i).left))
  have hS := hsh _ (fppfCovering_mem_scheme 𝒰)
  have hcomp_left : ∀ (i j : 𝒰.Idx) (Z : Scheme.{u})
      (a : Z ⟶ (𝒰.obj i).left) (b : Z ⟶ (𝒰.obj j).left),
      a ≫ (𝒰.map i).left = b ≫ (𝒰.map j).left → a ≫ (γ i).left = b ≫ (γ j).left := by
    intro i j Z a b hab
    let W : Over (baseScheme K) := Over.mk (a ≫ (𝒰.obj i).hom)
    let aO : W ⟶ 𝒰.obj i := Over.homMk a rfl
    let bO : W ⟶ 𝒰.obj j := Over.homMk b (by
      dsimp [W]; rw [← Over.w (𝒰.map i), ← Category.assoc, hab, Category.assoc, Over.w (𝒰.map j)])
    exact congrArg CommaMorphism.left
      (hcompat i j W aO bO (Over.OverMorphism.ext hab))
  have hS_ex : ∀ {Z : Scheme.{u}} (f : Z ⟶ T.left), S.arrows f →
      ∃ (i : 𝒰.Idx) (a : Z ⟶ (𝒰.obj i).left), a ≫ (𝒰.map i).left = f := by
    rintro Z f ⟨_, a, _, ⟨i⟩, rfl⟩; exact ⟨i, a, rfl⟩
  let fam : Presieve.FamilyOfElements (yoneda.obj (autScheme K)) S.arrows :=
    fun Z f hf => (hS_ex f hf).choose_spec.choose ≫ (γ (hS_ex f hf).choose).left
  have hfam_eq : ∀ (Z : Scheme.{u}) (f : Z ⟶ T.left) (hf : S.arrows f)
      (i : 𝒰.Idx) (a : Z ⟶ (𝒰.obj i).left),
      a ≫ (𝒰.map i).left = f → fam f hf = a ≫ (γ i).left := fun Z f hf i a haf =>
    hcomp_left (hS_ex f hf).choose i Z _ a ((hS_ex f hf).choose_spec.choose_spec.trans haf.symm)
  have hfam_compat : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hgf
    obtain ⟨i₁, a₁, ha₁⟩ := hS_ex f₁ hf₁
    obtain ⟨i₂, a₂, ha₂⟩ := hS_ex f₂ hf₂
    rw [hfam_eq _ _ hf₁ i₁ a₁ ha₁, hfam_eq _ _ hf₂ i₂ a₂ ha₂]
    subst ha₁; subst ha₂
    change g₁ ≫ a₁ ≫ (γ i₁).left = g₂ ≫ a₂ ≫ (γ i₂).left
    rw [← Category.assoc, ← Category.assoc]
    exact hcomp_left i₁ i₂ Z (g₁ ≫ a₁) (g₂ ≫ a₂) (by simpa [Category.assoc] using hgf)
  obtain ⟨gleft, hgleft, _⟩ := hS fam hfam_compat
  have hg_i : ∀ i : 𝒰.Idx, (𝒰.map i).left ≫ gleft = (γ i).left := by
    intro i
    have hmem : S.arrows (𝒰.map i).left := ⟨_, 𝟙 _, _, ⟨i⟩, Category.id_comp _⟩
    have h1 : (𝒰.map i).left ≫ gleft = fam (𝒰.map i).left hmem := hgleft _ hmem
    rw [h1, hfam_eq _ _ hmem i (𝟙 _) (Category.id_comp _), Category.id_comp]
  have hg_over : gleft ≫ autMor K = T.hom := by
    have hshS : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj (baseScheme K)) :=
      GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (baseScheme K))
    have hSS := hshS _ (fppfCovering_mem_scheme 𝒰)
    refine hSS.isSeparatedFor.ext fun Z f hf => ?_
    rcases hf with ⟨_, a, _, ⟨i⟩, rfl⟩
    change a ≫ (𝒰.map i).left ≫ gleft ≫ autMor K = a ≫ (𝒰.map i).left ≫ T.hom
    have h1 : (𝒰.map i).left ≫ gleft ≫ autMor K = (𝒰.map i).left ≫ T.hom := by
      rw [← Category.assoc, hg_i i]; exact (Over.w (γ i)).trans (Over.w (𝒰.map i)).symm
    exact congrArg (a ≫ ·) h1
  exact ⟨Over.homMk gleft hg_over, fun i => Over.OverMorphism.ext (hg_i i)⟩

lemma fppfCovering_isom_sep {M : Type (u + 1)} [Category.{u} M] {pM : M ⥤ Over (baseScheme K)}
    (hst : IsStackInGroupoids (baseScheme K) pM) {T : Over (baseScheme K)} (𝒰 : FppfCovering T)
    {x y : M} (hx : pM.obj x = T) (hy : pM.obj y = T)
    {s₁ s₂ : (isomPresheaf hst.fibered T x y hx hy).obj (op (Over.mk (𝟙 T)))}
    (h : ∀ i : 𝒰.Idx,
      let ki : (Over.mk (𝒰.map i) : Over T) ⟶ Over.mk (𝟙 T) :=
        Over.homMk (𝒰.map i) (Category.comp_id _)
      (isomPresheaf hst.fibered T x y hx hy).map ki.op s₁ =
        (isomPresheaf hst.fibered T x y hx hy).map ki.op s₂) :
    s₁ = s₂ := by
  let Psh := isomPresheaf hst.fibered T x y hx hy
  let objT : Over T := Over.mk (𝟙 T)
  let arrObj : 𝒰.Idx → Over T := fun i => Over.mk (𝒰.map i)
  let arrMap : ∀ i : 𝒰.Idx, arrObj i ⟶ objT := fun i =>
    Over.homMk (𝒰.map i) (Category.comp_id _)
  let S : Sieve objT := Sieve.generate (Presieve.ofArrows arrObj arrMap)
  have hSmem : S ∈ ((fppfOverTopology (baseScheme K)).over T) objT := by
    rw [GrothendieckTopology.mem_over_iff, fppfOverTopology, GrothendieckTopology.mem_over_iff]
    refine Scheme.fppfTopology.superset_covering ?_ (fppfCovering_mem_scheme 𝒰)
    intro Z f hf
    rcases hf with ⟨_, a, _, ⟨i⟩, rfl⟩
    rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff]
    refine ⟨arrObj i, Over.homMk (Over.homMk a (by
        dsimp [arrObj, objT]; rw [Category.assoc, Over.w (𝒰.map i)]))
      (Over.OverMorphism.ext rfl), arrMap i, ⟨i⟩,
      Over.OverMorphism.ext (Over.OverMorphism.ext rfl)⟩
  have hS := hst.isom_isSheaf T x y hx hy _ hSmem
  refine hS.isSeparatedFor.ext fun W f hf => ?_
  rcases hf with ⟨_, a, _, ⟨i⟩, rfl⟩
  rw [op_comp, Psh.map_comp_apply, Psh.map_comp_apply, h i]

lemma stackAut_bijective {M : Type (u + 1)} [Category.{u} M] {pM : M ⥤ Over (baseScheme K)}
    (hst : IsStackInGroupoids (baseScheme K) pM)
    (F : MorCFG (nodeMor K) (𝟙 (baseScheme K)) ⥤ M)
    (α : F ⋙ pM ≅ morProj (nodeMor K) (𝟙 (baseScheme K)))
    (hfull : ∀ (c₁ c₂ : MorCFG (nodeMor K) (𝟙 (baseScheme K)))
        (g : (morProj _ _).obj c₁ ⟶ (morProj _ _).obj c₂) (ψ : F.obj c₁ ⟶ F.obj c₂),
      pM.map ψ ≫ α.hom.app c₂ = α.hom.app c₁ ≫ g →
      ∃ 𝒰 : FppfCovering ((morProj _ _).obj c₁), ∀ i : 𝒰.Idx,
        ∃ (c : MorCFG (nodeMor K) (𝟙 (baseScheme K)))
          (hc : (morProj _ _).obj c = 𝒰.obj i) (u : c ⟶ c₁) (w : c ⟶ c₂),
          (morProj _ _).map u = eqToHom hc ≫ 𝒰.map i ∧
          (morProj _ _).map w = eqToHom hc ≫ 𝒰.map i ≫ g ∧
          F.map u ≫ ψ = F.map w)
    (hfaith : ∀ (c₁ c₂ : MorCFG (nodeMor K) (𝟙 (baseScheme K))) (φ₁ φ₂ : c₁ ⟶ c₂),
      (morProj _ _).map φ₁ = (morProj _ _).map φ₂ → F.map φ₁ = F.map φ₂ →
      ∃ 𝒰 : FppfCovering ((morProj _ _).obj c₁), ∀ i : 𝒰.Idx,
        ∃ (c : MorCFG (nodeMor K) (𝟙 (baseScheme K)))
          (hc : (morProj _ _).obj c = 𝒰.obj i) (u : c ⟶ c₁),
          (morProj _ _).map u = eqToHom hc ≫ 𝒰.map i ∧ u ≫ φ₁ = u ≫ φ₂)
    (T : Over (baseScheme K)) :
    Function.Bijective (fun γ : T ⟶ autOver K =>
      (⟨F.map (autOverToMorHom K (termOver K T) γ), by
        have hnat : pM.map (F.map (autOverToMorHom K (termOver K T) γ)) ≫
            α.hom.app (stdObj K (baseOver K)) =
            α.hom.app (stdObj K T) ≫ termOver K T :=
          α.hom.naturality (autOverToMorHom K (termOver K T) γ)
        exact iso_shift_assoc (α.app _) hnat⟩ :
        { ψ : F.obj (stdObj K T) ⟶ F.obj (stdObj K (baseOver K)) //
          pM.map ψ = α.hom.app (stdObj K T) ≫ termOver K T ≫
            α.inv.app (stdObj K (baseOver K)) })) := by
  let S₀ := baseOver K
  let mapFn : ∀ (W : Over (baseScheme K)), (W ⟶ autOver K) →
      { ψ : F.obj (stdObj K W) ⟶ F.obj (stdObj K S₀) //
        pM.map ψ = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app (stdObj K S₀) } :=
    fun W γ => ⟨F.map (autOverToMorHom K (termOver K W) γ), by
      have hnat : pM.map (F.map (autOverToMorHom K (termOver K W) γ)) ≫
          α.hom.app (stdObj K S₀) = α.hom.app (stdObj K W) ≫ termOver K W :=
        α.hom.naturality (autOverToMorHom K (termOver K W) γ)
      exact iso_shift_assoc (α.app _) hnat⟩
  have hinj : ∀ (W : Over (baseScheme K)), Function.Injective (mapFn W) := by
    intro W γ₁ γ₂ h
    obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : FppfCovering W, ∀ i : 𝒰.Idx,
        ∃ (c : MorCFG (nodeMor K) (𝟙 (baseScheme K)))
          (hc : c.base = 𝒰.obj i) (u : c ⟶ stdObj K W),
          u.baseHom = eqToHom hc ≫ 𝒰.map i ∧
          u ≫ autOverToMorHom K (termOver K W) γ₁ = u ≫ autOverToMorHom K (termOver K W) γ₂ :=
      hfaith (stdObj K W) (stdObj K S₀)
        (autOverToMorHom K (termOver K W) γ₁) (autOverToMorHom K (termOver K W) γ₂) rfl
        (congrArg Subtype.val h)
    refine fppfCovering_yoneda_sep K 𝒰 fun i => ?_
    obtain ⟨c, hc, u, hu, heq⟩ := h𝒰 i
    have hceq : c = stdObj K (𝒰.obj i) := by
      have h1 := morCFG_eq_stdObj K c
      change c.base = 𝒰.obj i at hc
      rw [h1, hc]
    subst hceq
    have huc : u.baseHom = 𝒰.map i := by cases hc; exact (hu.trans (Category.id_comp _))
    obtain ⟨δ, hδ⟩ := (autOverToMorHom_bijective K (𝒰.map i)).2 ⟨u, huc⟩
    have hu_eq : u = autOverToMorHom K (𝒰.map i) δ := (congrArg Subtype.val hδ).symm
    let uIso : stdObj K (𝒰.obj i) ⟶ stdObj K (𝒰.obj i) :=
      autOverToMorHom K (𝟙 (𝒰.obj i)) δ
    have hu_fac : u = uIso ≫ stdPull K (𝒰.map i) := by
      rw [hu_eq]
      have h1 : uIso ≫ stdPull K (𝒰.map i) =
          uIso ≫ autOverToMorHom K (𝒰.map i) (autIdOver K (𝒰.obj i)) := by
        rw [autOverToMorHom_id]
      have hX : (autOverToSchemeAut K _ δ).1.hom ≫ stdPullX K (𝟙 _) ≫ stdPullX K (𝒰.map i) =
          (autOverToSchemeAut K _ δ).1.hom ≫ stdPullX K (𝒰.map i) := by
        congr 1
        apply pullback.hom_ext
        · dsimp only [stdPullX]; simp
        · dsimp only [stdPullX]; simp
      have hY : stdPullY K (𝟙 (𝒰.obj i)) ≫ stdPullY K (𝒰.map i) = stdPullY K (𝒰.map i) := by
        apply pullback.hom_ext
        · dsimp only [stdPullY]; simp
        · dsimp only [stdPullY]; simp
      exact morCFGHom_ext (Category.id_comp _).symm hX.symm hY.symm
    have huIso_isIso : IsIso uIso := by
      let invα : SchemeNodeAut K (𝒰.obj i) :=
        ⟨(autOverToSchemeAut K _ δ).1.symm, by
          exact (Iso.inv_comp_eq (autOverToSchemeAut K _ δ).1).mpr (autOverToSchemeAut K _ δ).2.symm⟩
      obtain ⟨δ', hδ'⟩ := (autOverToSchemeAut_bijective K (𝒰.obj i)).2 invα
      refine ⟨autOverToMorHom K (𝟙 _) δ', ?_, ?_⟩
      · have hidX : stdPullX K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
          dsimp only [stdPullX]; apply pullback.hom_ext <;> simp
        have hidY : stdPullY K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
          dsimp only [stdPullY]; apply pullback.hom_ext <;> simp
        have hX : ((autOverToSchemeAut K _ δ).1.hom ≫ stdPullX K (𝟙 _)) ≫
            (autOverToSchemeAut K _ δ').1.hom ≫ stdPullX K (𝟙 _) = 𝟙 _ := by
          rw [hidX, Category.comp_id, Category.comp_id, hδ']; exact Iso.hom_inv_id _
        have hY : stdPullY K (𝟙 (𝒰.obj i)) ≫ stdPullY K (𝟙 (𝒰.obj i)) = 𝟙 _ := by rw [hidY, Category.comp_id]
        exact morCFGHom_ext (Category.id_comp _) hX hY
      · have hidX : stdPullX K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
          dsimp only [stdPullX]; apply pullback.hom_ext <;> simp
        have hidY : stdPullY K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
          dsimp only [stdPullY]; apply pullback.hom_ext <;> simp
        have hX : ((autOverToSchemeAut K _ δ').1.hom ≫ stdPullX K (𝟙 _)) ≫
            (autOverToSchemeAut K _ δ).1.hom ≫ stdPullX K (𝟙 _) = 𝟙 _ := by
          rw [hidX, Category.comp_id, Category.comp_id, hδ']; exact Iso.inv_hom_id _
        have hY : stdPullY K (𝟙 (𝒰.obj i)) ≫ stdPullY K (𝟙 (𝒰.obj i)) = 𝟙 _ := by rw [hidY, Category.comp_id]
        exact morCFGHom_ext (Category.id_comp _) hX hY
    rw [hu_fac, Category.assoc, Category.assoc, cancel_epi uIso,
      autOverToMorHom_precomp, autOverToMorHom_precomp,
      show 𝒰.map i ≫ termOver K W = termOver K (𝒰.obj i) from termOver_unique K _] at heq
    exact (autOverToMorHom_bijective K (termOver K (𝒰.obj i))).1 (Subtype.ext heq)
  refine ⟨hinj T, fun ⟨ψ, hψ⟩ => ?_⟩
  have hloc : ∀ (W : Over (baseScheme K)) (q : F.obj (stdObj K W) ⟶ F.obj (stdObj K S₀)),
      pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app (stdObj K S₀) →
      ∃ 𝒰 : FppfCovering W, ∀ i : 𝒰.Idx, ∃ γi : 𝒰.obj i ⟶ autOver K,
        F.map (stdPull K (𝒰.map i)) ≫ q = (mapFn (𝒰.obj i) γi).1 := by
    intro W q hq
    obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : FppfCovering W, ∀ i : 𝒰.Idx,
        ∃ (c : MorCFG (nodeMor K) (𝟙 (baseScheme K)))
          (hc : c.base = 𝒰.obj i) (u : c ⟶ stdObj K W) (w : c ⟶ stdObj K S₀),
          u.baseHom = eqToHom hc ≫ 𝒰.map i ∧
          w.baseHom = eqToHom hc ≫ 𝒰.map i ≫ termOver K W ∧
          F.map u ≫ q = F.map w :=
      have hqfull : pM.map q ≫ α.hom.app (stdObj K S₀) =
          α.hom.app (stdObj K W) ≫ termOver K W :=
        (congrArg (· ≫ α.hom.app (stdObj K S₀)) hq).trans
          ((Category.assoc _ _ _).trans
            (iso_cancel_tail (α.app (stdObj K S₀)) (α.hom.app (stdObj K W)) (termOver K W)))
      hfull (stdObj K W) (stdObj K S₀) (termOver K W) q hqfull
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨c, hc, u, w, hu, hw, huw⟩ := h𝒰 i
    have hceq : c = stdObj K (𝒰.obj i) := by
      have h1 := morCFG_eq_stdObj K c
      change c.base = 𝒰.obj i at hc
      rw [h1, hc]
    subst hceq
    have huc : u.baseHom = 𝒰.map i := by cases hc; exact (hu.trans (Category.id_comp _))
    have hwc : w.baseHom = termOver K (𝒰.obj i) := termOver_unique K _
    obtain ⟨δ, hδ⟩ := (autOverToMorHom_bijective K (𝒰.map i)).2 ⟨u, huc⟩
    obtain ⟨δ', hδ'⟩ := (autOverToSchemeAut_bijective K (𝒰.obj i)).2
      ⟨(autOverToSchemeAut K _ δ).1.symm, by
        exact (Iso.inv_comp_eq (autOverToSchemeAut K _ δ).1).mpr (autOverToSchemeAut K _ δ).2.symm⟩
    let uInv : stdObj K (𝒰.obj i) ⟶ stdObj K (𝒰.obj i) := autOverToMorHom K (𝟙 _) δ'
    have huInv_u : uInv ≫ u = stdPull K (𝒰.map i) := by
      have hδv : autOverToMorHom K (𝒰.map i) δ = u := congrArg Subtype.val hδ
      rw [← hδv]
      have hidX : stdPullX K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
        dsimp only [stdPullX]; apply pullback.hom_ext <;> simp
      have hidY : stdPullY K (𝟙 (𝒰.obj i)) = 𝟙 _ := by
        dsimp only [stdPullY]; apply pullback.hom_ext <;> simp
      have hX : ((autOverToSchemeAut K _ δ').1.hom ≫ stdPullX K (𝟙 _)) ≫
          (autOverToSchemeAut K _ δ).1.hom ≫ stdPullX K (𝒰.map i) = stdPullX K (𝒰.map i) := by
        have hinv_d : (autOverToSchemeAut K (𝒰.obj i) δ').1.hom ≫
            (autOverToSchemeAut K (𝒰.obj i) δ).1.hom = 𝟙 _ := by
          rw [hδ']; exact (autOverToSchemeAut K (𝒰.obj i) δ).1.inv_hom_id
        rw [hidX, Category.comp_id, ← Category.assoc, hinv_d, Category.id_comp]
      have hY : stdPullY K (𝟙 _) ≫ stdPullY K (𝒰.map i) = stdPullY K (𝒰.map i) := by
        rw [hidY, Category.id_comp]
      exact morCFGHom_ext (Category.id_comp _) hX hY
    obtain ⟨γi, hγi⟩ := (autOverToMorHom_bijective K (termOver K (𝒰.obj i))).2
      ⟨uInv ≫ w, termOver_unique K _⟩
    refine ⟨γi, ?_⟩
    rw [← huInv_u, F.map_comp, Category.assoc, huw, ← F.map_comp,
      ← show autOverToMorHom K (termOver K (𝒰.obj i)) γi = uInv ≫ w from congrArg Subtype.val hγi]
  obtain ⟨𝒰, h𝒰⟩ := hloc T ψ hψ
  choose γi hγi using h𝒰
  have hcompat : ∀ (i j : 𝒰.Idx) (W : Over (baseScheme K))
      (a : W ⟶ 𝒰.obj i) (b : W ⟶ 𝒰.obj j),
      a ≫ 𝒰.map i = b ≫ 𝒰.map j → a ≫ γi i = b ≫ γi j := by
    intro i j W a b hab
    apply hinj W
    apply Subtype.ext
    have hpull_comp : ∀ {A B C : Over (baseScheme K)} (f : A ⟶ B) (g : B ⟶ C),
        stdPull K f ≫ stdPull K g = stdPull K (f ≫ g) := by
      intro A B C f g
      rw [← autOverToMorHom_id K g, autOverToMorHom_precomp,
        show f ≫ autIdOver K B = autIdOver K A from Over.OverMorphism.ext (by
          exact (Category.assoc f.left B.hom _).symm.trans (congrArg (· ≫ _) (Over.w f))),
        autOverToMorHom_id]
    have ha : (mapFn W (a ≫ γi i)).1 = F.map (stdPull K (a ≫ 𝒰.map i)) ≫ ψ := by
      dsimp [mapFn]
      rw [show termOver K W = a ≫ termOver K (𝒰.obj i) from (termOver_unique K _).symm,
        ← autOverToMorHom_precomp, F.map_comp,
        show F.map (autOverToMorHom K (termOver K (𝒰.obj i)) (γi i)) = (mapFn (𝒰.obj i) (γi i)).1
          from rfl, ← hγi i,
        ← Category.assoc, ← F.map_comp, hpull_comp]
    have hb : (mapFn W (b ≫ γi j)).1 = F.map (stdPull K (b ≫ 𝒰.map j)) ≫ ψ := by
      dsimp [mapFn]
      rw [show termOver K W = b ≫ termOver K (𝒰.obj j) from (termOver_unique K _).symm,
        ← autOverToMorHom_precomp, F.map_comp,
        show F.map (autOverToMorHom K (termOver K (𝒰.obj j)) (γi j)) = (mapFn (𝒰.obj j) (γi j)).1
          from rfl, ← hγi j,
        ← Category.assoc, ← F.map_comp, hpull_comp]
    change (mapFn W (a ≫ γi i)).1 = (mapFn W (b ≫ γi j)).1
    rw [ha, hb, hab]
  obtain ⟨γ, hγ⟩ := fppfCovering_yoneda_glue K 𝒰 γi hcompat
  refine ⟨γ, Subtype.ext ?_⟩
  let hp := hst.fibered
  let x : M := pbObj hp (F.obj (stdObj K T)) (α.inv.app (stdObj K T))
  let hx : pM.obj x = T := (hp.exists_pullback _ T _).choose_spec.choose
  let φx : x ⟶ F.obj (stdObj K T) := pbHom hp (F.obj (stdObj K T)) (α.inv.app (stdObj K T))
  have hφx : pM.map φx = eqToHom hx ≫ α.inv.app (stdObj K T) :=
    (hp.exists_pullback _ T _).choose_spec.choose_spec.choose_spec
  let y : M := pbObj hp (F.obj (stdObj K S₀)) (termOver K T ≫ α.inv.app (stdObj K S₀))
  let hy : pM.obj y = T := (hp.exists_pullback _ T _).choose_spec.choose
  let φy : y ⟶ F.obj (stdObj K S₀) :=
    pbHom hp (F.obj (stdObj K S₀)) (termOver K T ≫ α.inv.app (stdObj K S₀))
  have hφy : pM.map φy = eqToHom hy ≫ termOver K T ≫ α.inv.app (stdObj K S₀) :=
    (hp.exists_pullback _ T _).choose_spec.choose_spec.choose_spec
  let g0_id : T ⟶ pM.obj x := (Over.mk (𝟙 T)).hom ≫ eqToHom hx.symm
  let hx0_id : pM.obj (pbObj hp x g0_id) = T := (hp.exists_pullback x T g0_id).choose_spec.choose
  let φ0_id : pbObj hp x g0_id ⟶ x := pbHom hp x g0_id
  let hbase_id : pM.obj (pbObj hp x g0_id) ⟶ pM.obj y :=
    eqToHom hx0_id ≫ (Over.mk (𝟙 T)).hom ≫ eqToHom hy.symm
  have mkSec_comm : ∀ (q : { q : F.obj (stdObj K T) ⟶ F.obj (stdObj K S₀) //
      pM.map q = α.hom.app (stdObj K T) ≫ termOver K T ≫ α.inv.app (stdObj K S₀) }),
      pM.map (φ0_id ≫ φx ≫ q.1) = hbase_id ≫ pM.map φy := fun q => by
    have hφ0 : pM.map φ0_id = eqToHom hx0_id ≫ g0_id :=
      (hp.exists_pullback x T g0_id).choose_spec.choose_spec.choose_spec
    refine (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hφ0
      ((pM.map_comp _ _).trans (congrArg₂ (· ≫ ·) hφx q.2))).trans ?_)
    have hmid := iso_cancel_mid (α.app (stdObj K T)) (eqToHom hx)
      (termOver K T ≫ α.inv.app (stdObj K S₀))
    have hstep := eqToHom_cancel_mid3 hx0_id (𝟙 T) hx (termOver K T ≫ α.inv.app (stdObj K S₀))
    have hr : hbase_id ≫ pM.map φy =
        eqToHom hx0_id ≫ 𝟙 T ≫ termOver K T ≫ α.inv.app (stdObj K S₀) :=
      (congrArg _ hφy).trans
        (eqToHom_cancel_mid3 hx0_id (𝟙 T) hy (termOver K T ≫ α.inv.app (stdObj K S₀)))
    exact (congrArg _ hmid).trans (hstep.trans hr.symm)
  let mkSec : { q : F.obj (stdObj K T) ⟶ F.obj (stdObj K S₀) //
      pM.map q = α.hom.app (stdObj K T) ≫ termOver K T ≫ α.inv.app (stdObj K S₀) } →
      (isomPresheaf hp T x y hx hy).obj (op (Over.mk (𝟙 T))) := fun q =>
    ⟨(hp.isStronglyCartesian φy (φ0_id ≫ φx ≫ q.1) hbase_id (mkSec_comm q)).choose,
      (hp.isStronglyCartesian φy (φ0_id ≫ φx ≫ q.1) hbase_id (mkSec_comm q)).choose_spec.1.1⟩
  have hsec_eq : mkSec (mapFn T γ) = mkSec ⟨ψ, hψ⟩ := by
    refine fppfCovering_isom_sep K hst 𝒰 hx hy fun i => ?_
    apply Subtype.ext
    let ki : (Over.mk (𝒰.map i) : Over T) ⟶ Over.mk (𝟙 T) :=
      Over.homMk (𝒰.map i) (Category.comp_id _)
    let gi : 𝒰.obj i ⟶ pM.obj x := 𝒰.map i ≫ eqToHom hx.symm
    let hxi : pM.obj (pbObj hp x gi) = 𝒰.obj i :=
      (hp.exists_pullback x (𝒰.obj i) gi).choose_spec.choose
    have hpost : ∀ (q : { q : F.obj (stdObj K T) ⟶ F.obj (stdObj K S₀) //
        pM.map q = α.hom.app (stdObj K T) ≫ termOver K T ≫ α.inv.app (stdObj K S₀) }),
        ((isomPresheaf hp T x y hx hy).map ki.op (mkSec q)).1 ≫ φy =
          pbHom hp x gi ≫ φx ≫ q.1 := by
      intro q
      refine (Category.assoc _ _ _).trans
        ((congrArg _ (hp.isStronglyCartesian φy (φ0_id ≫ φx ≫ q.1) hbase_id
          (mkSec_comm q)).choose_spec.1.2).trans ?_)
      have hki_eq : ki.left ≫ g0_id = gi :=
        (Category.assoc (𝒰.map i) (𝟙 T) (eqToHom hx.symm)).symm.trans
          (congrArg (· ≫ eqToHom hx.symm) (Category.comp_id (𝒰.map i)))
      refine (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (φx ≫ q.1))
          (pbPullUnique hp x gi g0_id ki.left hki_eq.symm).down.choose_spec.1.2)
    have hmap_i : ∀ (q : { q : F.obj (stdObj K T) ⟶ F.obj (stdObj K S₀) //
        pM.map q = α.hom.app (stdObj K T) ≫ termOver K T ≫ α.inv.app (stdObj K S₀) }),
        pM.map ((isomPresheaf hp T x y hx hy).map ki.op (mkSec q)).1 =
          eqToHom hxi ≫ 𝒰.map i ≫ eqToHom hy.symm := fun q =>
      ((isomPresheaf hp T x y hx hy).map ki.op (mkSec q)).2
    have hci : pM.map (pbHom hp x gi ≫ φx) =
        (eqToHom hxi ≫ α.inv.app (stdObj K (𝒰.obj i))) ≫
          pM.map (F.map (stdPull K (𝒰.map i))) := by
      have hnat : pM.map (F.map (stdPull K (𝒰.map i))) ≫ α.hom.app (stdObj K T) =
          α.hom.app (stdObj K (𝒰.obj i)) ≫ 𝒰.map i := α.hom.naturality (stdPull K (𝒰.map i))
      have hpm : pM.map (F.map (stdPull K (𝒰.map i))) =
          α.hom.app (stdObj K (𝒰.obj i)) ≫ 𝒰.map i ≫ α.inv.app (stdObj K T) := by
        exact iso_shift_assoc (α.app _) hnat
      let hxi := (hp.exists_pullback x (𝒰.obj i) gi).choose_spec.choose
      have hL := eqToHom_cancel_mid3 hxi (𝒰.map i) hx (α.inv.app (stdObj K T))
      have hR := (congrArg _ hpm).trans
        (iso_cancel_mid (α.app (stdObj K (𝒰.obj i))) (eqToHom hxi)
          (𝒰.map i ≫ α.inv.app (stdObj K T)))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (hp.exists_pullback x (𝒰.obj i) gi).choose_spec.choose_spec.choose_spec hφx).trans
        (hL.trans hR.symm))
    obtain ⟨χ, ⟨_, hχ⟩, _⟩ := hp.isStronglyCartesian (F.map (stdPull K (𝒰.map i)))
      (pbHom hp x gi ≫ φx) (eqToHom hxi ≫ α.inv.app (stdObj K (𝒰.obj i))) hci
    have hpull_eq : F.map (stdPull K (𝒰.map i)) ≫ (mapFn T γ).1 =
        F.map (stdPull K (𝒰.map i)) ≫ ψ := by
      rw [hγi i, ← hγ i]
      dsimp [mapFn]
      rw [← F.map_comp, autOverToMorHom_precomp,
        show 𝒰.map i ≫ termOver K T = termOver K (𝒰.obj i) from termOver_unique K _]
    have hpost_eq : ((isomPresheaf hp T x y hx hy).map ki.op (mkSec (mapFn T γ))).1 ≫ φy =
        ((isomPresheaf hp T x y hx hy).map ki.op (mkSec ⟨ψ, hψ⟩)).1 ≫ φy := by
      rw [hpost, hpost, ← Category.assoc, ← Category.assoc, ← hχ,
        Category.assoc, Category.assoc, hpull_eq]
    have huniq := (hp.isStronglyCartesian φy
      (((isomPresheaf hp T x y hx hy).map ki.op (mkSec ⟨ψ, hψ⟩)).1 ≫ φy)
      (eqToHom hxi ≫ 𝒰.map i ≫ eqToHom hy.symm) (by
        rw [pM.map_comp, hmap_i, hφy])).choose_spec.2
    exact (huniq _ ⟨hmap_i _, hpost_eq⟩).trans (huniq _ ⟨hmap_i _, rfl⟩).symm
  have hpost0 : (mkSec (mapFn T γ)).1 ≫ φy = (mkSec ⟨ψ, hψ⟩).1 ≫ φy :=
    congrArg (fun s => s.1 ≫ φy) hsec_eq
  dsimp [mkSec] at hpost0
  rw [(hp.isStronglyCartesian φy (φ0_id ≫ φx ≫ (mapFn T γ).1) hbase_id
      (mkSec_comm (mapFn T γ))).choose_spec.1.2,
    (hp.isStronglyCartesian φy (φ0_id ≫ φx ≫ ψ) hbase_id
      (mkSec_comm ⟨ψ, hψ⟩)).choose_spec.1.2] at hpost0
  let g0 : T ⟶ pM.obj x := (Over.mk (𝟙 T)).hom ≫ eqToHom hx.symm
  let φ0x : pbObj hp x g0 ⟶ F.obj (stdObj K T) := pbHom hp x g0 ≫ φx
  have hinv_comm : pM.map (𝟙 (F.obj (stdObj K T))) =
      (α.hom.app (stdObj K T) ≫
        eqToHom (hp.exists_pullback x T g0).choose_spec.choose.symm) ≫ pM.map φ0x := by
    let hx00 := (hp.exists_pullback x T g0).choose_spec.choose
    have hpx : pM.map φ0x = eqToHom hx00 ≫ α.inv.app (stdObj K T) :=
      (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (hp.exists_pullback x T g0).choose_spec.choose_spec.choose_spec hφx).trans
        ((eqToHom_cancel_mid3 hx00 (𝟙 T) hx (α.inv.app (stdObj K T))).trans
          (congrArg _ (Category.id_comp _))))
    exact (pM.map_id _).trans
      (((congrArg _ hpx).trans (iso_eqToHom_hom_inv (α.app (stdObj K T)) hx00)).symm)
  obtain ⟨σ, ⟨_, hσ⟩, _⟩ := hp.isStronglyCartesian φ0x (𝟙 _) _ hinv_comm
  calc (mapFn T γ).1 = 𝟙 _ ≫ (mapFn T γ).1 := (Category.id_comp _).symm
    _ = σ ≫ φ0x ≫ (mapFn T γ).1 := by rw [← hσ, Category.assoc]
    _ = σ ≫ φ0x ≫ ψ := by
        congr 1
        change (pbHom hp x g0 ≫ φx) ≫ (mapFn T γ).1 = (pbHom hp x g0 ≫ φx) ≫ ψ
        rw [Category.assoc, Category.assoc]; exact hpost0
    _ = 𝟙 _ ≫ ψ := by rw [← Category.assoc, hσ]
    _ = ψ := Category.id_comp _

lemma etale_of_etaleSurjective_iso {S : Scheme.{u}} (ℱ : (Over S)ᵒᵖ ⥤ Type u)
    (P : Over S) (sP : ℱ.obj (op P)) (het : isEtaleSurjectiveSection ℱ P sP)
    (T Q : Over S) (t : ℱ.obj (op T))
    (eQ : yoneda.obj Q ≅ fiberProdPresheaf ℱ P T sP t) :
    Etale ((eQ.hom.app (op Q) (𝟙 Q)).1.2).left := by
  obtain ⟨W, eW, hEt, _⟩ := het T t
  let iQW : Q ≅ W := Yoneda.fullyFaithful.preimageIso (eQ.trans eW.symm)
  have hi : yoneda.map iQW.hom = eQ.hom ≫ eW.inv :=
    Yoneda.fullyFaithful.map_preimage (eQ.trans eW.symm).hom
  have hcomp : iQW.hom ≫ (eW.hom.app (op W) (𝟙 W)).1.2 = (eQ.hom.app (op Q) (𝟙 Q)).1.2 := by
    have happ : eW.hom.app (op Q) iQW.hom = eQ.hom.app (op Q) (𝟙 Q) := by
      have h1 : iQW.hom = eW.inv.app (op Q) (eQ.hom.app (op Q) (𝟙 Q)) := by
        have := congrFun (congrArg (fun η => (η.app (op Q) : _ → _)) hi) (𝟙 Q)
        simpa using this
      rw [h1]
      exact congrFun (congrArg (fun η => (η.app (op Q) : _ → _)) (eW.inv_hom_id)) _
    have hnat' : (eW.hom.app (op Q) (iQW.hom ≫ 𝟙 W)).1.2 =
        iQW.hom ≫ (eW.hom.app (op W) (𝟙 W)).1.2 := by
      have := ConcreteCategory.congr_hom (eW.hom.naturality iQW.hom.op) (𝟙 W)
      exact congrArg (fun x => x.1.2) this
    rw [Category.comp_id, happ] at hnat'
    exact hnat'.symm
  have hcomp_left : iQW.hom.left ≫ (eW.hom.app (op W) (𝟙 W)).1.2.left =
      (eQ.hom.app (op Q) (𝟙 Q)).1.2.left := by
    rw [← Over.comp_left, hcomp]
  have : IsIso iQW.hom.left :=
    ⟨⟨iQW.inv.left, by rw [← Over.comp_left, iQW.hom_inv_id, Over.id_left],
      by rw [← Over.comp_left, iQW.inv_hom_id, Over.id_left]⟩⟩
  have : Etale iQW.hom.left := inferInstance
  rw [← hcomp_left]
  exact inferInstance

lemma action_pullback_etale {M : Type (u + 1)} [Category.{u} M] {pM : M ⥤ Over (baseScheme K)}
    (hst : IsStackInGroupoids (baseScheme K) pM)
    {s₀ : M} (hs₀ : pM.obj s₀ = baseOver K)
    (autEq : ∀ W : Over (baseScheme K),
      (W ⟶ autOver K) ≃ IsomAt hst.fibered s₀ s₀ (termOver K W ≫ eqToHom hs₀.symm)
        (termOver K W ≫ eqToHom hs₀.symm))
    (haut_nat : ∀ {W₁ W₂ : Over (baseScheme K)} (k : W₁ ⟶ W₂) (γ : W₂ ⟶ autOver K),
      (autEq W₁ (k ≫ γ)).1 =
        pbPull hst.fibered s₀ _ _ k
          (by rw [← Category.assoc, termOver_unique K (k ≫ termOver K W₂)]) ≫
        (autEq W₂ γ).1)
    (haut_id : ∀ W : Over (baseScheme K),
      (autEq W (autIdOver K W)).1 = pbHom hst.fibered s₀ (termOver K W ≫ eqToHom hs₀.symm))
    (u : M) (P : Over (baseScheme K))
    (sP : (twoFiberPresheaf hst.fibered u s₀).obj (op P))
    (hetP : isEtaleSurjectiveSection (twoFiberPresheaf hst.fibered u s₀) P sP)
    (T : Over (baseScheme K))
    (sT : (twoFiberPresheaf hst.fibered u s₀).obj (op T)) :
    ∃ φ : pullback sP.1.left sT.1.left ⟶ pullback T.hom (autMor K),
      Etale φ ∧
      φ ≫ pullback.fst T.hom (autMor K) = pullback.snd sP.1.left sT.1.left ∧
      (∀ (hPT : P = T) (hsTP : hPT ▸ sT = sP),
        pullback.lift (𝟙 P.left) (eqToHom (congrArg Comma.left hPT))
          (by subst hPT; cases hsTP; simp) ≫ φ =
        pullback.lift (eqToHom (congrArg Comma.left hPT)) (autIdOver K P).left
          (by subst hPT; exact (Category.id_comp _).trans (Over.w (autIdOver K P)).symm)) := by
  let hp := hst.fibered
  let ℱ := twoFiberPresheaf hp u s₀
  let g₀ : ∀ W : Over (baseScheme K), W ⟶ pM.obj s₀ := fun W => termOver K W ≫ eqToHom hs₀.symm
  have hg₀_eq : ∀ {W : Over (baseScheme K)} (g : W ⟶ pM.obj s₀), g = g₀ W := fun g => by
    dsimp only [g₀]
    rw [← cancel_mono (eqToHom hs₀), Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
    exact termOver_unique K (g ≫ eqToHom hs₀)
  let twist : ∀ (W : Over (baseScheme K)),
      ℱ.obj (op W) → (W ⟶ autOver K) → ℱ.obj (op W) := fun W x γ =>
    let hx1 := (hp.exists_pullback u W x.1).choose_spec.choose
    let h0 := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    let φ0 := pbHom hp s₀ (g₀ W)
    have hφ0 : pM.map φ0 = eqToHom h0 ≫ g₀ W :=
      (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec
    have hc : pM.map x.2.2.1 = (eqToHom hx1 ≫ eqToHom h0.symm) ≫ pM.map φ0 :=
      x.2.2.2.trans ((congrArg _ (hg₀_eq x.2.1)).trans
        ((eqToHom_cancel_mid hx1 h0 (g₀ W)).symm.trans (congrArg _ hφ0.symm)))
    let liftX : pbObj hp u x.1 ⟶ pbObj hp s₀ (g₀ W) :=
      (hp.isStronglyCartesian φ0 x.2.2.1 (eqToHom hx1 ≫ eqToHom h0.symm) hc).choose
    have hliftX : pM.map liftX = eqToHom hx1 ≫ eqToHom h0.symm :=
      (hp.isStronglyCartesian φ0 x.2.2.1 (eqToHom hx1 ≫ eqToHom h0.symm) hc).choose_spec.1.1
    ⟨x.1, g₀ W, ⟨liftX ≫ (autEq W γ).1,
      (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hliftX (autEq W γ).2).trans
        (eqToHom_cancel_mid hx1 h0 (g₀ W)))⟩⟩
  have htwist_bij : ∀ (W : Over (baseScheme K)) (x y : ℱ.obj (op W)),
      x.1 = y.1 → ∃! γ : W ⟶ autOver K, twist W x γ = y := by
    intro W ⟨gx, rx, qx⟩ ⟨gy, ry, qy⟩ hxy
    dsimp at hxy
    subst hxy
    have hry : ry = g₀ W := hg₀_eq ry
    subst hry
    let hx1 := (hp.exists_pullback u W gx).choose_spec.choose
    let h0 := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    let φ0 := pbHom hp s₀ (g₀ W)
    have hφ0 : pM.map φ0 = eqToHom h0 ≫ g₀ W :=
      (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec
    have hc : pM.map qx.1 = (eqToHom hx1 ≫ eqToHom h0.symm) ≫ pM.map φ0 := by
      exact qx.2.trans ((congrArg _ (hg₀_eq rx)).trans
        ((eqToHom_cancel_mid hx1 h0 (g₀ W)).symm.trans (congrArg _ hφ0.symm)))
    let liftX := (hp.isStronglyCartesian φ0 qx.1 (eqToHom hx1 ≫ eqToHom h0.symm) hc).choose
    have hliftX_map : pM.map liftX = eqToHom hx1 ≫ eqToHom h0.symm :=
      (hp.isStronglyCartesian φ0 qx.1 _ hc).choose_spec.1.1
    have hc_inv : pM.map (𝟙 (pbObj hp s₀ (g₀ W))) =
        (eqToHom h0 ≫ eqToHom hx1.symm) ≫ pM.map liftX := by
      exact (pM.map_id _).trans
        (((eqToHom_cancel_mid h0 hx1 (eqToHom h0.symm)).trans
          (eqToHom_cancel_pair h0 h0.symm)).symm.trans (congrArg _ hliftX_map.symm))
    let invX := (hp.isStronglyCartesian liftX (𝟙 _) (eqToHom h0 ≫ eqToHom hx1.symm) hc_inv).choose
    have hinvX_comp : invX ≫ liftX = 𝟙 _ :=
      (hp.isStronglyCartesian liftX (𝟙 _) _ hc_inv).choose_spec.1.2
    have hinvX_map : pM.map invX = eqToHom h0 ≫ eqToHom hx1.symm :=
      (hp.isStronglyCartesian liftX (𝟙 _) _ hc_inv).choose_spec.1.1
    have hlift_inv : liftX ≫ invX = 𝟙 _ := by
      have hu := (hp.isStronglyCartesian liftX liftX (𝟙 _)
        (by rw [Category.id_comp])).choose_spec.2
      refine (hu (liftX ≫ invX) ⟨?_, by rw [Category.assoc, hinvX_comp, Category.comp_id]⟩).trans
        (hu (𝟙 _) ⟨pM.map_id _, Category.id_comp _⟩).symm
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hliftX_map hinvX_map).trans
        ((eqToHom_cancel_mid hx1 h0 (eqToHom hx1.symm)).trans
          (eqToHom_cancel_pair hx1 hx1.symm)))
    let target : IsomAt hp s₀ s₀ (g₀ W) (g₀ W) :=
      ⟨invX ≫ qy.1,
        (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hinvX_map
          (qy.2.trans (congrArg _ (hg₀_eq _)))).trans (eqToHom_cancel_mid h0 hx1 (g₀ W)))⟩
    refine ⟨(autEq W).symm target, ?_, ?_⟩
    · dsimp [twist]
      congr 1; congr 1; apply Subtype.ext
      change liftX ≫ (autEq W ((autEq W).symm target)).1 = qy.1
      rw [(autEq W).apply_symm_apply]
      dsimp [target]
      rw [← Category.assoc, hlift_inv, Category.id_comp]
    · intro γ hγ
      have hq : liftX ≫ (autEq W γ).1 = qy.1 := by
        have h2 : (⟨g₀ W, (twist W ⟨gx, rx, qx⟩ γ).2.2⟩ :
            Σ g₂ : W ⟶ pM.obj s₀, IsomAt hp u s₀ gx g₂) = ⟨g₀ W, qy⟩ :=
          eq_of_heq (Sigma.mk.inj hγ).2
        exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h2).2)
      apply (autEq W).injective; apply Subtype.ext
      rw [(autEq W).apply_symm_apply]
      have hinv_l : invX ≫ liftX = 𝟙 _ := hinvX_comp
      calc (autEq W γ).1 = 𝟙 _ ≫ (autEq W γ).1 := (Category.id_comp _).symm
        _ = (invX ≫ liftX) ≫ (autEq W γ).1 := by rw [hinv_l]
        _ = invX ≫ qy.1 := by rw [Category.assoc, hq]
  have htwist_nat : ∀ {W₁ W₂ : Over (baseScheme K)} (k : W₁ ⟶ W₂)
      (x : ℱ.obj (op W₂)) (γ : W₂ ⟶ autOver K),
      ℱ.map k.op (twist W₂ x γ) = twist W₁ (ℱ.map k.op x) (k ≫ γ) := by
    intro W₁ W₂ k x γ
    have hg0k : k ≫ g₀ W₂ = g₀ W₁ := hg₀_eq _
    dsimp [ℱ, twoFiberPresheaf, twist]
    have hq_eq :
        (isomAtPull hp u s₀ k rfl rfl (twist W₂ x γ).2.2).1 =
          (twist W₁ (ℱ.map k.op x) (k ≫ γ)).2.2.1 := by
      dsimp only [isomAtPull, twist]
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
        ((congrArg _ (haut_nat k γ)).trans (Category.assoc _ _ _).symm).symm)
      refine congrArg (· ≫ (autEq W₂ γ).1) ?_
      let φ0₂ := pbHom hp s₀ (g₀ W₂)
      let h1u := (hp.exists_pullback u W₁ (k ≫ x.1)).choose_spec.choose
      let h1s := (hp.exists_pullback s₀ W₁ (g₀ W₁)).choose_spec.choose
      let h2u := (hp.exists_pullback u W₂ x.1).choose_spec.choose
      let h2s := (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose
      let xk : ℱ.obj (op W₁) := ℱ.map k.op x
      have hcL₁ : pM.map xk.2.2.1 = (eqToHom h1u ≫ eqToHom h1s.symm) ≫ pM.map (pbHom hp s₀ (g₀ W₁)) :=
        xk.2.2.2.trans ((congrArg _ (hg₀_eq xk.2.1)).trans
          ((eqToHom_cancel_mid h1u h1s (g₀ W₁)).symm.trans
            (congrArg _ (hp.exists_pullback s₀ W₁ (g₀ W₁)).choose_spec.choose_spec.choose_spec.symm)))
      have hcL₂ : pM.map x.2.2.1 = (eqToHom h2u ≫ eqToHom h2s.symm) ≫ pM.map φ0₂ :=
        x.2.2.2.trans ((congrArg _ (hg₀_eq x.2.1)).trans
          ((eqToHom_cancel_mid h2u h2s (g₀ W₂)).symm.trans
            (congrArg _ (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose_spec.choose_spec.symm)))
      let spL₁ := (hp.isStronglyCartesian (pbHom hp s₀ (g₀ W₁))
        xk.2.2.1 (eqToHom h1u ≫ eqToHom h1s.symm) hcL₁).choose_spec.1
      let spL₂ := (hp.isStronglyCartesian φ0₂ x.2.2.1
        (eqToHom h2u ≫ eqToHom h2s.symm) hcL₂).choose_spec.1
      let spK := (pbPullUnique hp s₀ (g₀ W₁) (g₀ W₂) k hg0k.symm).down.choose_spec.1
      let spU := (pbPullUnique hp u (k ≫ x.1) x.1 k rfl).down.choose_spec.1
      have hu := (hp.isStronglyCartesian φ0₂ (pbPull hp u (k ≫ x.1) x.1 k rfl ≫ x.2.2.1)
        (eqToHom (hp.exists_pullback u W₁ (k ≫ x.1)).choose_spec.choose ≫ k ≫
          eqToHom (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose.symm)
        ((pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) spU.1
          (x.2.2.2.trans (congrArg _ (hg₀_eq x.2.1)))).trans
          ((eqToHom_cancel_mid3 h1u k h2u (g₀ W₂)).trans
            ((congrArg (eqToHom h1u ≫ ·)
              (eqToHom_cancel_after k h2s (g₀ W₂)).symm).trans
              ((Category.assoc _ _ _).symm.trans (congrArg _
                (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose_spec.choose_spec.symm))))))).choose_spec.2
      refine (hu _ ⟨?_, ?_⟩).trans (hu _ ⟨?_, ?_⟩).symm
      · exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) spU.1 spL₂.1).trans
          (eqToHom_cancel_mid3 h1u k h2u (eqToHom h2s.symm)))
      · exact (Category.assoc _ _ _).trans (congrArg _ spL₂.2)
      · exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) spL₁.1 spK.1).trans
          (eqToHom_cancel_mid h1u h1s (k ≫ eqToHom h2s.symm)))
      · exact (Category.assoc _ _ _).trans ((congrArg _ spK.2).trans spL₁.2)
    have hsig : ∀ (b₁ b₂ : W₁ ⟶ pM.obj s₀) (eb : b₁ = b₂)
        (q₁ : IsomAt hp u s₀ (k ≫ x.1) b₁) (q₂ : IsomAt hp u s₀ (k ≫ x.1) b₂),
        q₁.1 = q₂.1 →
        (⟨k ≫ x.1, b₁, q₁⟩ : ℱ.obj (op W₁)) = ⟨k ≫ x.1, b₂, q₂⟩ := by
      intro b₁ b₂ eb; subst eb; intro q₁ q₂ hq; cases Subtype.ext hq; rfl
    exact hsig (k ≫ g₀ W₂) (g₀ W₁) hg0k _ _ hq_eq
  have htwist_id : ∀ (W : Over (baseScheme K)) (x : ℱ.obj (op W)),
      twist W x (autIdOver K W) = x := by
    intro W ⟨gx, rx, qx⟩
    have hrx : rx = g₀ W := hg₀_eq rx
    subst hrx
    dsimp [twist]
    congr 1; congr 1; apply Subtype.ext
    let hx1 := (hp.exists_pullback u W gx).choose_spec.choose
    let h0 := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    have hc0 : pM.map qx.1 = (eqToHom hx1 ≫ eqToHom h0.symm) ≫ pM.map (pbHom hp s₀ (g₀ W)) :=
      qx.2.trans ((eqToHom_cancel_mid hx1 h0 (g₀ W)).symm.trans
        (congrArg _ (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec.symm))
    refine (congrArg _ (haut_id W)).trans ?_
    exact (hp.isStronglyCartesian (pbHom hp s₀ (g₀ W)) qx.1
      (eqToHom hx1 ≫ eqToHom h0.symm) hc0).choose_spec.1.2
  let TG : Over (baseScheme K) :=
    Over.mk (pullback.fst T.hom (autMor K) ≫ T.hom)
  let prT : TG ⟶ T := Over.homMk (pullback.fst T.hom (autMor K)) rfl
  let prG : TG ⟶ autOver K := Over.homMk (pullback.snd T.hom (autMor K))
    (by dsimp [TG, autOver]; rw [pullback.condition])
  let tAct : ℱ.obj (op TG) := twist TG (ℱ.map prT.op sT) prG
  let Q : Over (baseScheme K) :=
    Over.mk (pullback.fst sP.1.left sT.1.left ≫ P.hom)
  let qP : Q ⟶ P := Over.homMk (pullback.fst sP.1.left sT.1.left) rfl
  let qT : Q ⟶ T := Over.homMk (pullback.snd sP.1.left sT.1.left) (by
    dsimp [Q]
    rw [← Over.w sP.1, ← Category.assoc, pullback.condition, Category.assoc, Over.w sT.1])
  have hqPT : qP ≫ sP.1 = qT ≫ sT.1 := Over.OverMorphism.ext pullback.condition
  let eQ : yoneda.obj Q ≅ fiberProdPresheaf ℱ P TG sP tAct :=
    NatIso.ofComponents
      (fun W =>
        { hom := TypeCat.ofHom fun f =>
            let a : unop W ⟶ P := f ≫ qP
            let b : unop W ⟶ T := f ≫ qT
            have hab : (ℱ.map b.op sT).1 = (ℱ.map a.op sP).1 := by
              change b ≫ sT.1 = a ≫ sP.1
              dsimp [a, b]; rw [Category.assoc, Category.assoc, hqPT]
            let γ : unop W ⟶ autOver K :=
              (htwist_bij (unop W) (ℱ.map b.op sT) (ℱ.map a.op sP) hab).choose
            let bg : unop W ⟶ TG :=
              Over.homMk (pullback.lift b.left γ.left ((Over.w b).trans (Over.w γ).symm))
                (by exact (pullback.lift_fst_assoc _ _ _ T.hom).trans (Over.w b))
            have hbgT : bg ≫ prT = b := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
            have hbgG : bg ≫ prG = γ := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
            ⟨(a, bg), by
              dsimp [tAct]
              rw [htwist_nat bg (ℱ.map prT.op sT) prG, ← Functor.map_comp_apply, ← op_comp,
                hbgT, hbgG]
              exact ((htwist_bij (unop W) (ℱ.map b.op sT) (ℱ.map a.op sP) hab).choose_spec.1).symm⟩
          inv := TypeCat.ofHom fun ⟨(a, bg), heq⟩ =>
            have hab : a.left ≫ sP.1.left = (bg ≫ prT).left ≫ sT.1.left := by
              have h1 := congrArg (fun z : ℱ.obj W => z.1.left) heq
              dsimp [tAct] at h1
              rw [htwist_nat] at h1
              exact h1
            Over.homMk (pullback.lift a.left (bg ≫ prT).left hab)
              (by dsimp [Q]; rw [pullback.lift_fst_assoc, Over.w a])
          hom_inv_id := TypeCat.homEquiv.injective (funext fun f => Over.OverMorphism.ext (by
            dsimp
            refine pullback.hom_ext (pullback.lift_fst _ _ _) ?_
            exact (pullback.lift_snd _ _ _).trans (pullback.lift_fst _ _ _)))
          inv_hom_id := TypeCat.homEquiv.injective (funext fun ⟨(a, bg), heq⟩ => Subtype.ext (by
            have hab' : a.left ≫ sP.1.left = (bg ≫ prT).left ≫ sT.1.left := by
              have h1 := congrArg (fun z : ℱ.obj W => z.1.left) heq
              dsimp [tAct] at h1; rw [htwist_nat] at h1; exact h1
            let m : unop W ⟶ Q := Over.homMk (pullback.lift a.left (bg ≫ prT).left hab')
              (by dsimp [Q]; rw [pullback.lift_fst_assoc, Over.w a])
            have ha : m ≫ qP = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
            have hb : m ≫ qT = bg ≫ prT := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
            refine Prod.ext ha (Over.OverMorphism.ext ?_)
            apply pullback.hom_ext
            · exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd a.left (bg ≫ prT).left hab')
            · refine (pullback.lift_snd _ _ _).trans ?_
              have huniq : ∀ (a' : unop W ⟶ P) (b' : unop W ⟶ T) (ea : a' = a) (eb : b' = bg ≫ prT)
                  (hab' : (ℱ.map b'.op sT).1 = (ℱ.map a'.op sP).1),
                  (htwist_bij (unop W) (ℱ.map b'.op sT) (ℱ.map a'.op sP) hab').choose =
                    bg ≫ prG := by
                intro a' b' ea eb hab'
                subst ea; subst eb
                apply ((htwist_bij (unop W) _ _ hab').choose_spec.2 (bg ≫ prG) ?_).symm
                have h1 := heq.symm
                dsimp [tAct] at h1
                rw [htwist_nat, ← Functor.map_comp_apply, ← op_comp] at h1
                exact h1
              have hab_m : (ℱ.map (m ≫ qT).op sT).1 = (ℱ.map (m ≫ qP).op sP).1 := by
                change (m ≫ qT) ≫ sT.1 = (m ≫ qP) ≫ sP.1
                rw [Category.assoc, Category.assoc, hqPT]
              exact congrArg CommaMorphism.left (huniq (m ≫ qP) (m ≫ qT) ha hb hab_m))) })
      (fun {W₂ W₁} k => TypeCat.homEquiv.injective (funext fun f => Subtype.ext (by
        refine Prod.ext (Category.assoc k.unop f qP) (Over.OverMorphism.ext ?_)
        apply pullback.hom_ext
        · let a0 : unop W₂ ⟶ P := f ≫ qP
          let b0 : unop W₂ ⟶ T := f ≫ qT
          have hab0 : (ℱ.map b0.op sT).1 = (ℱ.map a0.op sP).1 := by
            change b0 ≫ sT.1 = a0 ≫ sP.1; dsimp [a0, b0]; rw [Category.assoc, Category.assoc, hqPT]
          let γ0 := (htwist_bij (unop W₂) (ℱ.map b0.op sT) (ℱ.map a0.op sP) hab0).choose
          have hr : (k.unop.left ≫ pullback.lift b0.left γ0.left
              ((Over.w b0).trans (Over.w γ0).symm)) ≫ pullback.fst T.hom (autMor K) =
              k.unop.left ≫ b0.left :=
            (Category.assoc _ _ _).trans (congrArg (k.unop.left ≫ ·) (pullback.lift_fst _ _ _))
          exact (pullback.lift_fst _ _ _).trans
            ((Category.assoc k.unop.left f.left qT.left).trans hr.symm)
        · let a : unop W₂ ⟶ P := f ≫ qP
          let b : unop W₂ ⟶ T := f ≫ qT
          have hab : (ℱ.map b.op sT).1 = (ℱ.map a.op sP).1 := by
            change b ≫ sT.1 = a ≫ sP.1; dsimp [a, b]; rw [Category.assoc, Category.assoc, hqPT]
          let γ := (htwist_bij (unop W₂) (ℱ.map b.op sT) (ℱ.map a.op sP) hab).choose
          have hγ : twist (unop W₂) (ℱ.map b.op sT) γ = ℱ.map a.op sP :=
            (htwist_bij (unop W₂) (ℱ.map b.op sT) (ℱ.map a.op sP) hab).choose_spec.1
          have hkγ : twist (unop W₁) (ℱ.map (k.unop ≫ f ≫ qT).op sT) (k.unop ≫ γ) =
              ℱ.map (k.unop ≫ f ≫ qP).op sP := by
            have := congrArg (ℱ.map k.unop.op) hγ
            rw [htwist_nat, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
              ← op_comp, ← op_comp] at this
            exact this
          have hab1 : (ℱ.map ((k.unop ≫ f) ≫ qT).op sT).1 =
              (ℱ.map ((k.unop ≫ f) ≫ qP).op sP).1 := by
            change ((k.unop ≫ f) ≫ qT) ≫ sT.1 = ((k.unop ≫ f) ≫ qP) ≫ sP.1
            exact (Category.assoc (k.unop ≫ f) qT sT.1).trans
              ((congrArg ((k.unop ≫ f) ≫ ·) hqPT.symm).trans
                (Category.assoc (k.unop ≫ f) qP sP.1).symm)
          have heqγ := (htwist_bij (unop W₁) (ℱ.map ((k.unop ≫ f) ≫ qT).op sT)
            (ℱ.map ((k.unop ≫ f) ≫ qP).op sP) hab1).choose_spec.2 (k.unop ≫ γ)
            (by simpa [Category.assoc] using hkγ)
          have hR : (k.unop.left ≫ pullback.lift b.left γ.left
              ((Over.w b).trans (Over.w γ).symm)) ≫ pullback.snd T.hom (autMor K) =
              k.unop.left ≫ γ.left :=
            (Category.assoc _ _ _).trans (congrArg (k.unop.left ≫ ·) (pullback.lift_snd _ _ _))
          exact (pullback.lift_snd _ _ _).trans
            ((congrArg CommaMorphism.left heqγ.symm).trans hR.symm))))
  have hetφ : Etale (((eQ.hom.app (op Q)) (𝟙 Q)).1.2).left :=
    etale_of_etaleSurjective_iso ℱ P sP hetP TG Q tAct eQ
  refine ⟨(((eQ.hom.app (op Q)) (𝟙 Q)).1.2).left, hetφ, ?_, ?_⟩
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _)
  · intro hPT hsTP
    subst hPT
    cases hsTP
    simp only [eqToHom_refl]
    let d : P ⟶ Q := Over.homMk (pullback.lift (𝟙 P.left) (𝟙 P.left) rfl)
      (by dsimp [Q]; rw [pullback.lift_fst_assoc, Category.id_comp])
    have hnat := ConcreteCategory.congr_hom (eQ.hom.naturality d.op) (𝟙 Q)
    have hcomp : d.left ≫ (((eQ.hom.app (op Q)) (𝟙 Q)).1.2).left =
        (((eQ.hom.app (op P)) d).1.2).left := by
      have h1 : (((eQ.hom.app (op P)) (d ≫ 𝟙 Q)).1.2).left =
          (d ≫ ((eQ.hom.app (op Q)) (𝟙 Q)).1.2).left :=
        congrArg (fun z : (fiberProdPresheaf ℱ P TG sT tAct).obj (op P) => z.1.2.left) hnat
      rw [Category.comp_id] at h1
      exact h1.symm
    refine hcomp.trans ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans
        ((pullback.lift_snd (𝟙 P.left) (𝟙 P.left) rfl).trans (pullback.lift_fst _ _ _).symm)
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
      have hdP : d ≫ qP = 𝟙 P := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
      have hdT : d ≫ qT = 𝟙 P := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
      have huniq : ∀ (a' b' : P ⟶ P) (ea : a' = 𝟙 P) (eb : b' = 𝟙 P)
          (hab' : (ℱ.map b'.op sT).1 = (ℱ.map a'.op sT).1),
          (htwist_bij P (ℱ.map b'.op sT) (ℱ.map a'.op sT) hab').choose = autIdOver K P := by
        intro a' b' ea eb hab'
        subst ea; subst eb
        refine ((htwist_bij P _ _ hab').choose_spec.2 (autIdOver K P) ?_).symm
        exact htwist_id P _
      have hab_d : (ℱ.map (d ≫ qT).op sT).1 = (ℱ.map (d ≫ qP).op sT).1 := by
        rw [hdP, hdT]
      exact congrArg CommaMorphism.left (huniq (d ≫ qP) (d ≫ qT) hdP hdT hab_d)

end FixedField

lemma etale_of_comp_openImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale (f ≫ g)] [IsOpenImmersion g] : Etale f := by
  have hpb : IsPullback (𝟙 X) f (f ≫ g) g :=
    ⟨⟨by rw [Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => s.fst)
      (fun _ => rfl)
      (fun s => (cancel_mono g).mp s.condition)
      (fun _ _ hm _ => hm)⟩⟩
  exact MorphismProperty.of_isPullback (P := @Etale) hpb ‹Etale (f ≫ g)›

lemma flat_of_comp_openImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Flat (f ≫ g)] [IsOpenImmersion g] : Flat f := by
  have hpb : IsPullback (𝟙 X) f (f ≫ g) g :=
    ⟨⟨by rw [Category.id_comp]⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => s.fst)
      (fun _ => rfl)
      (fun s => (cancel_mono g).mp s.condition)
      (fun _ _ hm _ => hm)⟩⟩
  exact MorphismProperty.of_isPullback (P := @Flat) hpb ‹Flat (f ≫ g)›

lemma restrict_etale_to_affine (K : Type u) [Field K]
    {P U T : Scheme.{u}}
    (pS : P ⟶ baseScheme K) (tS : T ⟶ baseScheme K)
    (πP : P ⟶ U) (πT : T ⟶ U)
    (φ : pullback πP πT ⟶ pullback tS (autMor K)) [Etale φ]
    (hφ_fst : φ ≫ pullback.fst tS (autMor K) = pullback.snd πP πT)
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra (BaseRing K) C]
    [Algebra A B] [Algebra A C]
    [IsScalarTower (BaseRing K) A B] [IsScalarTower (BaseRing K) A C]
    (iA : Spec (.of A) ⟶ U) [IsOpenImmersion iA]
    (iB : Spec (.of B) ⟶ P) [IsOpenImmersion iB]
    (iC : Spec (.of C) ⟶ T) [IsOpenImmersion iC]
    (_hiB_S : iB ≫ pS = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B)))
    (hiC_S : iC ≫ tS = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) C)))
    (hiB_U : iB ≫ πP = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ iA)
    (hiC_U : iC ≫ πT = Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ iA) :
    ∃ (θ : C ⊗[BaseRing K] AutRing K →ₐ[C] C ⊗[A] B)
      (alg : Algebra (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B)),
      (∀ z, @algebraMap _ _ _ _ alg z = θ z) ∧
      (@Algebra.Etale (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) _ _ alg) ∧
      Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        (pullbackSpecIso (BaseRing K) C (AutRing K)).inv ≫
        pullback.map (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) C))) (autMor K)
          tS (autMor K) iC (𝟙 (autScheme K)) (𝟙 (baseScheme K))
          (by rw [Category.comp_id]; exact hiC_S.symm) (by rw [Category.id_comp, Category.comp_id]) =
      (pullbackSpecIso A C B).inv ≫
        pullback.lift (pullback.snd _ _ ≫ iB) (pullback.fst _ _ ≫ iC)
          (by
            rw [Category.assoc, hiB_U, Category.assoc, hiC_U,
              ← Category.assoc, ← Category.assoc, ← pullback.condition]) ≫ φ := by
  let fAB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let fAC : Spec (.of C) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let fSC : Spec (.of C) ⟶ baseScheme K := Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) C))
  let jSource : pullback fAC fAB ⟶ pullback πP πT :=
    pullback.lift (pullback.snd fAC fAB ≫ iB) (pullback.fst fAC fAB ≫ iC) (by
      rw [Category.assoc, hiB_U, Category.assoc, hiC_U,
        ← Category.assoc, ← Category.assoc, pullback.condition])
  have hjSource_open : IsOpenImmersion jSource := by
    let swapIso : pullback fAC fAB ≅ pullback fAB fAC := pullbackSymmetry fAC fAB
    let m1 : pullback fAB fAC ⟶ pullback (fAB ≫ iA) (fAC ≫ iA) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← Category.assoc, ← Category.assoc, pullback.condition])
    let m1Inv : pullback (fAB ≫ iA) (fAC ≫ iA) ⟶ pullback fAB fAC :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        (by rw [← cancel_mono iA, Category.assoc, Category.assoc, pullback.condition])
    have hm1_iso : IsIso m1 :=
      ⟨⟨m1Inv,
        pullback.hom_ext (by simp only [m1, m1Inv, Category.assoc, pullback.lift_fst, Category.id_comp])
          (by simp only [m1, m1Inv, Category.assoc, pullback.lift_snd, Category.id_comp]),
        pullback.hom_ext (by simp only [m1, m1Inv, Category.assoc, pullback.lift_fst, Category.id_comp])
          (by simp only [m1, m1Inv, Category.assoc, pullback.lift_snd, Category.id_comp])⟩⟩
    let m2 : pullback (fAB ≫ iA) (fAC ≫ iA) ⟶ pullback πP πT :=
      pullback.map (fAB ≫ iA) (fAC ≫ iA) πP πT iB iC (𝟙 U)
        (by rw [Category.comp_id]; exact hiB_U.symm) (by rw [Category.comp_id]; exact hiC_U.symm)
    have hm2_open : IsOpenImmersion m2 := by
      let m2a : pullback (fAB ≫ iA) (fAC ≫ iA) ⟶ pullback πP (fAC ≫ iA) :=
        pullback.lift (pullback.fst _ _ ≫ iB) (pullback.snd _ _)
          (by rw [Category.assoc, hiB_U, pullback.condition])
      let m2b : pullback πP (fAC ≫ iA) ⟶ pullback πP πT :=
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ iC)
          (by rw [Category.assoc, hiC_U, ← pullback.condition])
      have hpba : IsPullback m2a (pullback.fst (fAB ≫ iA) (fAC ≫ iA))
          (pullback.fst πP (fAC ≫ iA)) iB :=
        IsPullback.of_right (h₁₂ := pullback.snd πP (fAC ≫ iA)) (h₂₂ := πP)
          (by
            have hs : m2a ≫ pullback.snd πP (fAC ≫ iA) = pullback.snd (fAB ≫ iA) (fAC ≫ iA) :=
              pullback.lift_snd _ _ _
            rw [hs, hiB_U]; exact (IsPullback.of_hasPullback (fAB ≫ iA) (fAC ≫ iA)).flip)
          (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback πP (fAC ≫ iA)).flip
      have hpbb : IsPullback m2b (pullback.snd πP (fAC ≫ iA))
          (pullback.snd πP πT) iC :=
        IsPullback.of_right (h₁₂ := pullback.fst πP πT) (h₂₂ := πT)
          (by
            have hs : m2b ≫ pullback.fst πP πT = pullback.fst πP (fAC ≫ iA) :=
              pullback.lift_fst _ _ _
            rw [hs, hiC_U]; exact IsPullback.of_hasPullback πP (fAC ≫ iA))
          (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback πP πT)
      have : IsOpenImmersion m2a := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpba.flip inferInstance
      have : IsOpenImmersion m2b := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbb.flip inferInstance
      have hm2eq : m2 = m2a ≫ m2b := pullback.hom_ext
        (by dsimp only [m2, m2a, m2b, pullback.map]
            rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst])
        (by dsimp only [m2, m2a, m2b, pullback.map]
            rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc])
      rw [hm2eq]; exact inferInstance
    have hjeq : jSource = swapIso.hom ≫ m1 ≫ m2 := pullback.hom_ext
      (by
        dsimp only [jSource, swapIso, m1, m2, pullback.map]
        rw [pullback.lift_fst, Category.assoc, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst_assoc])
      (by
        dsimp only [jSource, swapIso, m1, m2, pullback.map]
        rw [pullback.lift_snd, Category.assoc, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc, pullbackSymmetry_hom_comp_snd_assoc])
    rw [hjeq]; exact inferInstance
  let jTarget : pullback fSC (autMor K) ⟶ pullback tS (autMor K) :=
    pullback.map fSC (autMor K) tS (autMor K) iC (𝟙 (autScheme K)) (𝟙 (baseScheme K))
      (by rw [Category.comp_id]; exact hiC_S.symm) (by rw [Category.id_comp, Category.comp_id])
  have hpbT : IsPullback jTarget (pullback.fst fSC (autMor K))
      (pullback.fst tS (autMor K)) iC :=
    IsPullback.of_right (h₁₂ := pullback.snd tS (autMor K)) (h₂₂ := tS)
      (by
        have hs : jTarget ≫ pullback.snd tS (autMor K) = pullback.snd fSC (autMor K) :=
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [hs, hiC_S]; exact (IsPullback.of_hasPullback fSC (autMor K)).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback tS (autMor K)).flip
  have : IsOpenImmersion jTarget := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbT.flip inferInstance
  let φ₀ : pullback fAC fAB ⟶ pullback fSC (autMor K) :=
    hpbT.lift (jSource ≫ φ) (pullback.fst fAC fAB)
      (by rw [Category.assoc, hφ_fst]; simp only [jSource, pullback.lift_snd])
  have hφ₀_comp : φ₀ ≫ jTarget = jSource ≫ φ := hpbT.lift_fst _ _ _
  have hφ₀_fst : φ₀ ≫ pullback.fst fSC (autMor K) = pullback.fst fAC fAB := hpbT.lift_snd _ _ _
  have : Etale (φ₀ ≫ jTarget) := by rw [hφ₀_comp]; exact inferInstance
  have hEtφ₀ : Etale φ₀ := etale_of_comp_openImmersion φ₀ jTarget
  let φSpec : Spec (.of (C ⊗[A] B)) ⟶ Spec (.of (C ⊗[BaseRing K] AutRing K)) :=
    (pullbackSpecIso A C B).inv ≫ φ₀ ≫ (pullbackSpecIso (BaseRing K) C (AutRing K)).hom
  have het_iso : ∀ {X Y : Scheme.{u}} (e : X ≅ Y), Etale e.hom := fun e => by
    have : IsOpenImmersion e.hom := inferInstance
    exact inferInstance
  have hφSpec_et : Etale φSpec :=
    @AlgebraicGeometry.Etale.etale_comp _ _ (pullbackSpecIso A C B).inv _
      (φ₀ ≫ (pullbackSpecIso (BaseRing K) C (AutRing K)).hom)
      (het_iso (pullbackSpecIso A C B).symm)
      (@AlgebraicGeometry.Etale.etale_comp _ _ φ₀ _
        (pullbackSpecIso (BaseRing K) C (AutRing K)).hom hEtφ₀
        (het_iso (pullbackSpecIso (BaseRing K) C (AutRing K))))
  let θr := (Scheme.Spec.preimage φSpec).unop
  have hθr : Spec.map θr = φSpec := Scheme.Spec.map_preimage φSpec
  have hθ_et : RingHom.Etale θr.hom := by
    rw [← hθr] at hφSpec_et
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp hφSpec_et
  have hθ_comm : ∀ c : C, θr.hom (algebraMap C _ c) = algebraMap C _ c := by
    suffices θr.hom.comp (algebraMap C _) = algebraMap C _ from DFunLike.congr_fun this
    refine spec_map_ofHom_inj ?_
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, hθr]
    have h1 : (pullbackSpecIso (BaseRing K) C (AutRing K)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[BaseRing K] AutRing K))) =
        pullback.fst fSC (autMor K) := pullbackSpecIso_hom_fst (BaseRing K) C (AutRing K)
    exact (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans
      ((congrArg _ h1).trans hφ₀_fst))).trans (pullbackSpecIso_inv_fst A C B))
  let θ : C ⊗[BaseRing K] AutRing K →ₐ[C] C ⊗[A] B :=
    { toRingHom := θr.hom, commutes' := hθ_comm }
  refine ⟨θ, θr.hom.toAlgebra, fun _ => rfl, hθ_et, ?_⟩
  have hsp : Spec.map (CommRingCat.ofHom θ.toRingHom) = φSpec := by simpa [θ] using hθr
  rw [hsp]
  have h1 : (pullbackSpecIso (BaseRing K) C (AutRing K)).hom ≫
      (pullbackSpecIso (BaseRing K) C (AutRing K)).inv ≫ jTarget = jTarget :=
    Iso.hom_inv_id_assoc (pullbackSpecIso (BaseRing K) C (AutRing K)) jTarget
  exact (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ h1).trans hφ₀_comp))).trans (Category.assoc _ _ _).symm)

lemma exists_affine_chart_over {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A : Type u} [CommRing A] (iA : Spec (.of A) ⟶ Y) [IsOpenImmersion iA]
    (x : X) (q : Spec (.of A)) (hxq : f x = iA q) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B)
      (iB : Spec (.of B) ⟶ X) (_ : IsOpenImmersion iB) (p : Spec (.of B)),
      iB p = x ∧
      iB ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ iA ∧
      Ideal.comap (algebraMap A B) p.asIdeal = q.asIdeal := by
  let U : Y.Opens := iA.opensRange
  have hxU : x ∈ f ⁻¹ᵁ U := ⟨q, hxq.symm⟩
  obtain ⟨V, hVaff, hxV, hVU⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)) hxU
  let B : Type u := Γ(X, V)
  let iB : Spec (.of B) ⟶ X := hVaff.fromSpec
  have hiB_open : IsOpenImmersion iB := hVaff.isOpenImmersion_fromSpec
  obtain ⟨p, hp⟩ : ∃ p : Spec (.of B), iB p = x := by
    have hxV' : x ∈ (V : Set X) := hxV
    rw [← hVaff.range_fromSpec] at hxV'
    exact hxV'
  have hrange_sub : Set.range (iB ≫ f) ⊆ Set.range iA := by
    rintro _ ⟨z, rfl⟩
    have hzV : iB z ∈ (V : Set X) := by
      rw [← hVaff.range_fromSpec]; exact ⟨z, rfl⟩
    exact hVU hzV
  let gSpec : Spec (.of B) ⟶ Spec (.of A) := IsOpenImmersion.lift iA (iB ≫ f) hrange_sub
  have hgSpec : gSpec ≫ iA = iB ≫ f := IsOpenImmersion.lift_fac iA (iB ≫ f) hrange_sub
  let φ := (Scheme.Spec.preimage gSpec).unop
  have hφ : Spec.map φ = gSpec := Scheme.Spec.map_preimage gSpec
  let algAB : Algebra A B := φ.hom.toAlgebra
  have hgp : gSpec p = q :=
    iA.isOpenEmbedding.injective (by
      change (gSpec ≫ iA) p = iA q
      rw [hgSpec]
      change f (iB p) = iA q
      rw [hp, hxq])
  have hcom : Ideal.comap (algebraMap A B) p.asIdeal = q.asIdeal := by
    rw [← hgp, ← hφ]
    rfl
  exact ⟨B, inferInstance, algAB, iB, hiB_open, p, hp,
    by rw [← hgSpec, ← hφ]; rfl, hcom⟩

lemma affine_diag_eq (K : Type u) [Field K]
    (A B : Type u) [CommRing A] [CommRing B]
    [Algebra (BaseRing K) A] [Algebra (BaseRing K) B] [Algebra A B]
    [IsScalarTower (BaseRing K) A B]
    {P U : Scheme.{u}} (pU : P ⟶ U) (pS : P ⟶ baseScheme K)
    (iA : Spec (.of A) ⟶ U) (iB : Spec (.of B) ⟶ P) [IsOpenImmersion iB]
    (hiB_U : iB ≫ pU = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ iA)
    (hiB_S : iB ≫ pS = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B)))
    (φP : pullback pU pU ⟶ pullback pS (autMor K))
    (hdiagP : pullback.lift (𝟙 P) (𝟙 P) rfl ≫ φP =
      pullback.lift (𝟙 P) (autIdOver K (Over.mk pS)).left
        (Over.w (autIdOver K (Over.mk pS))).symm)
    (θ : B ⊗[BaseRing K] AutRing K →ₐ[B] B ⊗[A] B)
    (hθ_comm : Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        (pullbackSpecIso (BaseRing K) B (AutRing K)).inv ≫
          pullback.map (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K)
            pS (autMor K) iB (𝟙 (autScheme K)) (𝟙 (baseScheme K))
            (by rw [hiB_S, Category.comp_id])
            (by rw [Category.id_comp, Category.comp_id]) =
        (pullbackSpecIso A B B).inv ≫
          pullback.lift
            (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ iB)
            (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ iB)
            (by rw [Category.assoc, Category.assoc, hiB_U, ← Category.assoc,
              ← pullback.condition, Category.assoc]) ≫ φP) :
    ∀ z : B ⊗[BaseRing K] AutRing K,
      Algebra.TensorProduct.lmul' A (S := B) (θ z) =
        Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
          ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
          (fun _ _ => Commute.all _ _) z := by
  intro z
  let lmulR : B ⊗[A] B →+* B := (Algebra.TensorProduct.lmul' A (S := B)).toRingHom
  let idR : B ⊗[BaseRing K] AutRing K →+* B :=
    (Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
      ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
      (fun _ _ => Commute.all _ _)).toRingHom
  suffices lmulR.comp θ.toRingHom = idR from DFunLike.congr_fun this z
  let jTarget : pullback (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) ⟶
      pullback pS (autMor K) :=
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K)
      pS (autMor K) iB (𝟙 (autScheme K)) (𝟙 (baseScheme K))
      (by rw [hiB_S, Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])
  have hpbT : IsPullback jTarget
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K))
      (pullback.fst pS (autMor K)) iB :=
    IsPullback.of_right
      (by
        have hs : jTarget ≫ pullback.snd pS (autMor K) =
            pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) :=
          (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [hs, hiB_S]
        exact (IsPullback.of_hasPullback
          (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K)).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback pS (autMor K)).flip
  have : IsOpenImmersion jTarget :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpbT.flip inferInstance
  refine spec_map_ofHom_inj ?_
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  refine (cancel_mono (pullbackSpecIso (BaseRing K) B (AutRing K)).inv).mp
    ((cancel_mono jTarget).mp ?_)
  have hlmul_pb : Spec.map (CommRingCat.ofHom lmulR) ≫ (pullbackSpecIso A B B).inv =
      pullback.lift (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B))) rfl := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        pullback.lift_fst]
      have h1 : lmulR.comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id B :=
        RingHom.ext fun b => mul_one b
      exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h1).trans
        ((congrArg Spec.map (CommRingCat.ofHom_id)).trans (Spec.map_id (CommRingCat.of B)))
    · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        pullback.lift_snd]
      have h1 : lmulR.comp (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).toRingHom =
          RingHom.id B := RingHom.ext fun b => one_mul b
      exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h1).trans
        ((congrArg Spec.map (CommRingCat.ofHom_id)).trans (Spec.map_id (CommRingCat.of B)))
  have hdiag_comm :
      pullback.lift (𝟙 (Spec (.of B))) (𝟙 (Spec (.of B)))
        (rfl : 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = _) ≫
      pullback.lift
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ iB)
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) ≫ iB)
        (by rw [Category.assoc, Category.assoc, hiB_U, ← Category.assoc,
          ← pullback.condition, Category.assoc]) =
      iB ≫ pullback.lift (𝟙 P) (𝟙 P) rfl := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.id_comp,
        Category.assoc, pullback.lift_fst, Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp,
        Category.assoc, pullback.lift_snd, Category.comp_id]
  refine (Category.assoc _ (pullbackSpecIso (BaseRing K) B (AutRing K)).inv jTarget).trans
    ((Category.assoc (Spec.map (CommRingCat.ofHom lmulR)) _ _).trans
      ((congrArg (Spec.map (CommRingCat.ofHom lmulR) ≫ ·) hθ_comm).trans
        ((Category.assoc (Spec.map (CommRingCat.ofHom lmulR)) _ _).symm.trans
          ((congrArg (· ≫ _) hlmul_pb).trans
            ((Category.assoc _ _ φP).symm.trans
              ((congrArg (· ≫ φP) hdiag_comm).trans
                ((Category.assoc iB _ φP).trans
                  ((congrArg (iB ≫ ·) hdiagP).trans ?_))))))))
  apply pullback.hom_ext
  · have hL : (iB ≫ pullback.lift (𝟙 P) (autIdOver K (Over.mk pS)).left
        (Over.w (autIdOver K (Over.mk pS))).symm) ≫
        pullback.fst pS (autMor K) = iB :=
      (Category.assoc iB _ _).trans
        ((congrArg (iB ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.comp_id iB))
    have hjf : jTarget ≫ pullback.fst pS (autMor K) =
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) ≫ iB :=
      pullback.lift_fst _ _ _
    have hid_fst : Spec.map (CommRingCat.ofHom idR) ≫
        (pullbackSpecIso (BaseRing K) B (AutRing K)).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) =
        𝟙 (Spec (.of B)) := by
      have hpbf : (pullbackSpecIso (BaseRing K) B (AutRing K)).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) =
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) :=
        pullbackSpecIso_inv_fst (BaseRing K) B (AutRing K)
      have h1 : idR.comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id B :=
        RingHom.ext fun b => (Algebra.TensorProduct.lift_tmul (AlgHom.id (BaseRing K) B)
          ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
          (fun _ _ => Commute.all _ _) b 1).trans
          ((congrArg (_ * ·) (map_one _)).trans (mul_one b))
      rw [hpbf, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h1).trans
        ((congrArg Spec.map (CommRingCat.ofHom_id)).trans (Spec.map_id (CommRingCat.of B)))
    have hR : ((Spec.map (CommRingCat.ofHom idR) ≫
        (pullbackSpecIso (BaseRing K) B (AutRing K)).inv) ≫ jTarget) ≫
        pullback.fst pS (autMor K) = iB :=
      (Category.assoc _ jTarget _).trans ((congrArg (_ ≫ ·) hjf).trans
        ((Category.assoc _ _ iB).symm.trans
          ((congrArg (· ≫ iB) ((Category.assoc _ _ _).trans hid_fst)).trans
            (Category.id_comp iB))))
    exact hL.trans hR.symm
  · have hL : (iB ≫ pullback.lift (𝟙 P) (autIdOver K (Over.mk pS)).left
        (Over.w (autIdOver K (Over.mk pS))).symm) ≫
        pullback.snd pS (autMor K) =
        (iB ≫ pS) ≫ Spec.map (CommRingCat.ofHom (autIdHom K)) :=
      (Category.assoc iB _ _).trans
        ((congrArg (iB ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc iB pS _).symm)
    have hjs : jTarget ≫ pullback.snd pS (autMor K) =
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hid_snd : Spec.map (CommRingCat.ofHom idR) ≫
        (pullbackSpecIso (BaseRing K) B (AutRing K)).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) =
        (iB ≫ pS) ≫ Spec.map (CommRingCat.ofHom (autIdHom K)) := by
      have hpbs : (pullbackSpecIso (BaseRing K) B (AutRing K)).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) (autMor K) =
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := BaseRing K)
              (A := B) (B := AutRing K)).toRingHom) :=
        pullbackSpecIso_inv_snd (BaseRing K) B (AutRing K)
      have h1 : idR.comp (Algebra.TensorProduct.includeRight (R := BaseRing K)
          (A := B) (B := AutRing K)).toRingHom =
          (algebraMap (BaseRing K) B).comp (autIdHom K).toRingHom := RingHom.ext fun _ => one_mul _
      have h2 : (iB ≫ pS) ≫ Spec.map (CommRingCat.ofHom (autIdHom K)) =
          Spec.map (CommRingCat.ofHom ((algebraMap (BaseRing K) B).comp (autIdHom K).toRingHom)) := by
        rw [hiB_S, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
      rw [hpbs, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h2]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h1
    have hR : ((Spec.map (CommRingCat.ofHom idR) ≫
        (pullbackSpecIso (BaseRing K) B (AutRing K)).inv) ≫ jTarget) ≫
        pullback.snd pS (autMor K) =
        (iB ≫ pS) ≫ Spec.map (CommRingCat.ofHom (autIdHom K)) :=
      (Category.assoc _ jTarget _).trans
        ((congrArg (_ ≫ ·) hjs).trans ((Category.assoc _ _ _).trans hid_snd))
    exact hL.trans hR.symm

theorem disproof_over_field (K : Type u) [Field K] [CharZero K]
    (hmain :
      ∀ (S X Y : Scheme.{u}) (fX : X ⟶ S) (fY : Y ⟶ S),
        IsOfFinitePresentation fX → Flat fX → IsProper fX →
        IsOfFinitePresentation fY → IsSeparated fY →
        ∃ (M : Type (u + 1)) (_ : Category.{u} M) (pM : M ⥤ Over S),
          IsFppfStackification S (morProj fX fY) pM ∧ IsAlgebraicStack S pM) :
    False := by
  obtain ⟨M, instM, pM, hstif, halg⟩ :=
    hmain (baseScheme K) (nodeScheme K) (baseScheme K) (nodeMor K) (𝟙 (baseScheme K))
      (nodeMor_isOfFinitePresentation K) (nodeMor_flat K) (nodeMor_isProper K)
      (id_isOfFinitePresentation K) (id_isSeparated K)
  let hst := halg.stack
  let hp := hst.fibered
  obtain ⟨F, α, hess, hfull, hfaith⟩ := hstif.exists_functor
  let S₀ := baseOver K
  let c₀ := stdObj K S₀
  let s₀ : M := pbObj hp (F.obj c₀) (α.inv.app c₀)
  have hs₀ : pM.obj s₀ = S₀ := (hp.exists_pullback (F.obj c₀) S₀ (α.inv.app c₀)).choose_spec.choose
  let ξ₀ : s₀ ⟶ F.obj c₀ := pbHom hp (F.obj c₀) (α.inv.app c₀)
  have hξ₀ : pM.map ξ₀ = eqToHom hs₀ ≫ α.inv.app c₀ :=
    (hp.exists_pullback (F.obj c₀) S₀ (α.inv.app c₀)).choose_spec.choose_spec.choose_spec
  let g₀ : ∀ W : Over (baseScheme K), W ⟶ pM.obj s₀ := fun W => termOver K W ≫ eqToHom hs₀.symm
  let bridge : ∀ W : Over (baseScheme K),
      { q : F.obj (stdObj K W) ⟶ F.obj c₀ //
        pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ } ≃
      IsomAt hp s₀ s₀ (g₀ W) (g₀ W) := fun W =>
    let hW := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    let φW : pbObj hp s₀ (g₀ W) ⟶ s₀ := pbHom hp s₀ (g₀ W)
    have hφW : pM.map φW = eqToHom hW ≫ g₀ W :=
      (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec
    let stdMap : F.obj (stdObj K W) ⟶ F.obj c₀ := F.map (stdPull K (termOver K W))
    have hstdMap : pM.map stdMap = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ := by
      have hnat : pM.map (F.map (stdPull K (termOver K W))) ≫ α.hom.app c₀ =
          α.hom.app (stdObj K W) ≫ termOver K W :=
        α.hom.naturality (stdPull K (termOver K W))
      exact iso_shift_assoc (α.app _) hnat
    have hcη : pM.map (φW ≫ ξ₀) =
        (eqToHom hW ≫ α.inv.app (stdObj K W)) ≫ pM.map stdMap := by
      have hL := eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀)
      have hR := (congrArg _ hstdMap).trans
        (iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW) (termOver K W ≫ α.inv.app c₀))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hφW hξ₀).trans (hL.trans hR.symm))
    let η : pbObj hp s₀ (g₀ W) ⟶ F.obj (stdObj K W) :=
      (hp.isStronglyCartesian stdMap (φW ≫ ξ₀) (eqToHom hW ≫ α.inv.app (stdObj K W)) hcη).choose
    have hη_map : pM.map η = eqToHom hW ≫ α.inv.app (stdObj K W) :=
      (hp.isStronglyCartesian stdMap (φW ≫ ξ₀) _ hcη).choose_spec.1.1
    have hη_comp : η ≫ stdMap = φW ≫ ξ₀ :=
      (hp.isStronglyCartesian stdMap (φW ≫ ξ₀) _ hcη).choose_spec.1.2
    have hcη_inv : pM.map (𝟙 (F.obj (stdObj K W))) =
        (α.hom.app (stdObj K W) ≫ eqToHom hW.symm) ≫ pM.map η := by
      exact (pM.map_id _).trans
        (((congrArg _ hη_map).trans (iso_eqToHom_hom_inv (α.app (stdObj K W)) hW)).symm)
    let ηInv : F.obj (stdObj K W) ⟶ pbObj hp s₀ (g₀ W) :=
      (hp.isStronglyCartesian η (𝟙 _) _ hcη_inv).choose
    have hηInv_map : pM.map ηInv = α.hom.app (stdObj K W) ≫ eqToHom hW.symm :=
      (hp.isStronglyCartesian η (𝟙 _) _ hcη_inv).choose_spec.1.1
    have hηInv_comp : ηInv ≫ η = 𝟙 _ :=
      (hp.isStronglyCartesian η (𝟙 _) _ hcη_inv).choose_spec.1.2
    have hcq_fn : ∀ (q : { q : F.obj (stdObj K W) ⟶ F.obj c₀ //
        pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ }),
        pM.map (η ≫ q.1) = (eqToHom hW ≫ g₀ W) ≫ pM.map ξ₀ := fun q =>
      have hL := iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW)
        (termOver K W ≫ α.inv.app c₀)
      have hR := (congrArg _ hξ₀).trans
        (eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀))
      (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hη_map q.2).trans (hL.trans hR.symm))
    let bTo : { q : F.obj (stdObj K W) ⟶ F.obj c₀ //
        pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ } →
        IsomAt hp s₀ s₀ (g₀ W) (g₀ W) := fun q =>
      ⟨(hp.isStronglyCartesian ξ₀ (η ≫ q.1) (eqToHom hW ≫ g₀ W) (hcq_fn q)).choose,
        (hp.isStronglyCartesian ξ₀ (η ≫ q.1) (eqToHom hW ≫ g₀ W) (hcq_fn q)).choose_spec.1.1⟩
    let bInv : IsomAt hp s₀ s₀ (g₀ W) (g₀ W) →
        { q : F.obj (stdObj K W) ⟶ F.obj c₀ //
          pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ } := fun s =>
      ⟨ηInv ≫ s.1 ≫ ξ₀,
        (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hηInv_map
          ((pM.map_comp _ _).trans (congrArg₂ (· ≫ ·) s.2 hξ₀))).trans
          ((congrArg _ (eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀))).trans
            (eqToHom_cancel_after (α.hom.app (stdObj K W)) hW
              (termOver K W ≫ α.inv.app c₀))))⟩
    { toFun := bTo
      invFun := bInv
      left_inv := fun q => Subtype.ext
        ((congrArg (ηInv ≫ ·)
          (hp.isStronglyCartesian ξ₀ (η ≫ q.1) (eqToHom hW ≫ g₀ W) (hcq_fn q)).choose_spec.1.2).trans
          ((Category.assoc ηInv η q.1).symm.trans
            ((congrArg (· ≫ q.1) hηInv_comp).trans (Category.id_comp q.1))))
      right_inv := fun s => Subtype.ext (by
        have hη_ηInv : η ≫ ηInv = 𝟙 _ := by
          have hu := (hp.isStronglyCartesian η η (𝟙 _) (Category.id_comp _).symm).choose_spec.2
          refine (hu (η ≫ ηInv) ⟨?_, by rw [Category.assoc, hηInv_comp, Category.comp_id]⟩).trans
            (hu (𝟙 _) ⟨pM.map_id _, Category.id_comp _⟩).symm
          exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hη_map hηInv_map).trans
            (iso_eqToHom_inv_hom (α.app (stdObj K W)) hW))
        have hu := (hp.isStronglyCartesian ξ₀ (s.1 ≫ ξ₀) (eqToHom hW ≫ g₀ W)
          ((pM.map_comp _ _).trans (congrArg (· ≫ _) s.2))).choose_spec.2
        have hsp := (hp.isStronglyCartesian ξ₀ (η ≫ (bInv s).1) (eqToHom hW ≫ g₀ W)
          (hcq_fn (bInv s))).choose_spec.1
        refine (hu (bTo (bInv s)).1 ⟨hsp.1, ?_⟩).trans (hu s.1 ⟨s.2, rfl⟩).symm
        exact hsp.2.trans ((Category.assoc η ηInv _).symm.trans
          ((congrArg (· ≫ _) hη_ηInv).trans (Category.id_comp _)))) }
  let autEq : ∀ W : Over (baseScheme K), (W ⟶ autOver K) ≃ IsomAt hp s₀ s₀ (g₀ W) (g₀ W) :=
    fun W => (Equiv.ofBijective _ (stackAut_bijective K hst F α hfull hfaith W)).trans (bridge W)
  have haut_post : ∀ (W : Over (baseScheme K)) (γ : W ⟶ autOver K),
      (autEq W γ).1 ≫ ξ₀ =
        (hp.isStronglyCartesian (F.map (stdPull K (termOver K W)))
          (pbHom hp s₀ (g₀ W) ≫ ξ₀)
          (eqToHom (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose ≫
            α.inv.app (stdObj K W))
          (by
            have hnat : pM.map (F.map (stdPull K (termOver K W))) ≫ α.hom.app c₀ =
                α.hom.app (stdObj K W) ≫ termOver K W :=
              α.hom.naturality (stdPull K (termOver K W))
            have hsm : pM.map (F.map (stdPull K (termOver K W))) =
                α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ := by
              exact iso_shift_assoc (α.app _) hnat
            let hW0 := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
            have hL := eqToHom_cancel_mid3 hW0 (termOver K W) hs₀ (α.inv.app c₀)
            have hR := (congrArg _ hsm).trans
              (iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW0) (termOver K W ≫ α.inv.app c₀))
            exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
              (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec hξ₀).trans
              (hL.trans hR.symm)))).choose ≫
          F.map (autOverToMorHom K (termOver K W) γ) := fun W γ => by
    let hW := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    let qγ : { q : F.obj (stdObj K W) ⟶ F.obj c₀ //
        pM.map q = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ } :=
      Equiv.ofBijective _ (stackAut_bijective K hst F α hfull hfaith W) γ
    have hqγ : qγ.1 = F.map (autOverToMorHom K (termOver K W) γ) := rfl
    change (bridge W qγ).1 ≫ ξ₀ = _
    let stdMap : F.obj (stdObj K W) ⟶ F.obj c₀ := F.map (stdPull K (termOver K W))
    have hcη : pM.map (pbHom hp s₀ (g₀ W) ≫ ξ₀) =
        (eqToHom hW ≫ α.inv.app (stdObj K W)) ≫ pM.map stdMap := by
      have hsm : pM.map stdMap = α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ :=
        iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K (termOver K W)))
      have hL := eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀)
      have hR := (congrArg _ hsm).trans
        (iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW) (termOver K W ≫ α.inv.app c₀))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec hξ₀).trans
        (hL.trans hR.symm))
    let η := (hp.isStronglyCartesian stdMap (pbHom hp s₀ (g₀ W) ≫ ξ₀)
      (eqToHom hW ≫ α.inv.app (stdObj K W)) hcη).choose
    have hη_map : pM.map η = eqToHom hW ≫ α.inv.app (stdObj K W) :=
      (hp.isStronglyCartesian stdMap (pbHom hp s₀ (g₀ W) ≫ ξ₀) _ hcη).choose_spec.1.1
    have hcq : pM.map (η ≫ qγ.1) = (eqToHom hW ≫ g₀ W) ≫ pM.map ξ₀ :=
      (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hη_map qγ.2).trans
        ((iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW)
          (termOver K W ≫ α.inv.app c₀)).trans
          ((congrArg _ hξ₀).trans
            (eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀))).symm))
    exact (hp.isStronglyCartesian ξ₀ (η ≫ qγ.1) (eqToHom hW ≫ g₀ W) hcq).choose_spec.1.2
  have haut_id : ∀ W : Over (baseScheme K),
      (autEq W (autIdOver K W)).1 = pbHom hp s₀ (g₀ W) := by
    intro W
    let hW := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
    have hφW : pM.map (pbHom hp s₀ (g₀ W)) = eqToHom hW ≫ g₀ W :=
      (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec
    have hu := (hp.isStronglyCartesian ξ₀ (pbHom hp s₀ (g₀ W) ≫ ξ₀) (eqToHom hW ≫ g₀ W)
      ((pM.map_comp _ _).trans (congrArg (· ≫ pM.map ξ₀) hφW))).choose_spec.2
    refine (hu _ ⟨(autEq W _).2, ?_⟩).trans (hu _ ⟨hφW, rfl⟩).symm
    have hcη : pM.map (pbHom hp s₀ (g₀ W) ≫ ξ₀) =
        (eqToHom hW ≫ α.inv.app (stdObj K W)) ≫ pM.map (F.map (stdPull K (termOver K W))) := by
      have hsm : pM.map (F.map (stdPull K (termOver K W))) =
          α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ :=
        iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K (termOver K W)))
      have hL := eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀)
      have hR := (congrArg _ hsm).trans
        (iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW) (termOver K W ≫ α.inv.app c₀))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hφW hξ₀).trans (hL.trans hR.symm))
    exact (haut_post W (autIdOver K W)).trans
      ((congrArg _ (congrArg F.map (autOverToMorHom_id K (termOver K W)))).trans
        (hp.isStronglyCartesian (F.map (stdPull K (termOver K W)))
          (pbHom hp s₀ (g₀ W) ≫ ξ₀) (eqToHom hW ≫ α.inv.app (stdObj K W)) hcη).choose_spec.1.2)
  have haut_nat : ∀ {W₁ W₂ : Over (baseScheme K)} (k : W₁ ⟶ W₂) (γ : W₂ ⟶ autOver K),
      (autEq W₁ (k ≫ γ)).1 =
        pbPull hp s₀ (g₀ W₁) (g₀ W₂) k
          (by dsimp [g₀]; rw [← Category.assoc, termOver_unique K (k ≫ termOver K W₂)]) ≫
        (autEq W₂ γ).1 := by
    intro W₁ W₂ k γ
    have h1 := (hp.exists_pullback s₀ W₁ (g₀ W₁)).choose_spec.choose
    have hgk : g₀ W₁ = k ≫ g₀ W₂ := by
      dsimp [g₀]; rw [← Category.assoc, termOver_unique K (k ≫ termOver K W₂)]
    let uK := pbPull hp s₀ (g₀ W₁) (g₀ W₂) k hgk
    let spK := (pbPullUnique hp s₀ (g₀ W₁) (g₀ W₂) k hgk).down.choose_spec.1
    have hcηW : ∀ W : Over (baseScheme K),
        pM.map (pbHom hp s₀ (g₀ W) ≫ ξ₀) =
          (eqToHom (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose ≫
            α.inv.app (stdObj K W)) ≫ pM.map (F.map (stdPull K (termOver K W))) := fun W => by
      let hW := (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose
      have hsm : pM.map (F.map (stdPull K (termOver K W))) =
          α.hom.app (stdObj K W) ≫ termOver K W ≫ α.inv.app c₀ :=
        iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K (termOver K W)))
      have hL := eqToHom_cancel_mid3 hW (termOver K W) hs₀ (α.inv.app c₀)
      have hR := (congrArg _ hsm).trans
        (iso_cancel_mid (α.app (stdObj K W)) (eqToHom hW) (termOver K W ≫ α.inv.app c₀))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (hp.exists_pullback s₀ W (g₀ W)).choose_spec.choose_spec.choose_spec hξ₀).trans
        (hL.trans hR.symm))
    let spη₁ := (hp.isStronglyCartesian (F.map (stdPull K (termOver K W₁)))
      (pbHom hp s₀ (g₀ W₁) ≫ ξ₀) _ (hcηW W₁)).choose_spec.1
    let spη₂ := (hp.isStronglyCartesian (F.map (stdPull K (termOver K W₂)))
      (pbHom hp s₀ (g₀ W₂) ≫ ξ₀) _ (hcηW W₂)).choose_spec.1
    let η₁ := (hp.isStronglyCartesian (F.map (stdPull K (termOver K W₁)))
      (pbHom hp s₀ (g₀ W₁) ≫ ξ₀) _ (hcηW W₁)).choose
    let η₂ := (hp.isStronglyCartesian (F.map (stdPull K (termOver K W₂)))
      (pbHom hp s₀ (g₀ W₂) ≫ ξ₀) _ (hcηW W₂)).choose
    have hkt : k ≫ termOver K W₂ = termOver K W₁ := termOver_unique K _
    have hkid : k ≫ autIdOver K W₂ = autIdOver K W₁ :=
      Over.OverMorphism.ext ((Category.assoc k.left W₂.hom _).symm.trans
        (congrArg (· ≫ _) (Over.w k)))
    have hpull_c : stdPull K k ≫ stdPull K (termOver K W₂) = stdPull K (termOver K W₁) := by
      rw [← autOverToMorHom_id K (termOver K W₂), autOverToMorHom_precomp, hkid, hkt,
        autOverToMorHom_id]
    have hη_rel : uK ≫ η₂ = η₁ ≫ F.map (stdPull K k) := by
      let h2 := (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose
      have hcomm_rel : pM.map (pbHom hp s₀ (g₀ W₁) ≫ ξ₀) =
          (eqToHom h1 ≫ k ≫ α.inv.app (stdObj K W₂)) ≫
            pM.map (F.map (stdPull K (termOver K W₂))) := by
        have hsm : pM.map (F.map (stdPull K (termOver K W₂))) =
            α.hom.app (stdObj K W₂) ≫ termOver K W₂ ≫ α.inv.app c₀ :=
          iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K (termOver K W₂)))
        have hL := eqToHom_cancel_mid3 h1 (termOver K W₁) hs₀ (α.inv.app c₀)
        have hR : (eqToHom h1 ≫ k ≫ α.inv.app (stdObj K W₂)) ≫
            (α.hom.app (stdObj K W₂) ≫ termOver K W₂ ≫ α.inv.app c₀) =
            eqToHom h1 ≫ termOver K W₁ ≫ α.inv.app c₀ :=
          (Category.assoc (eqToHom h1) _ _).trans (congrArg (eqToHom h1 ≫ ·)
            ((iso_cancel_mid (α.app (stdObj K W₂)) k (termOver K W₂ ≫ α.inv.app c₀)).trans
              ((Category.assoc k _ _).symm.trans (congrArg (· ≫ α.inv.app c₀) hkt))))
        exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·)
          (hp.exists_pullback s₀ W₁ (g₀ W₁)).choose_spec.choose_spec.choose_spec hξ₀).trans
          (hL.trans ((congrArg _ hsm).trans hR).symm))
      have hu := (hp.isStronglyCartesian (F.map (stdPull K (termOver K W₂)))
        (pbHom hp s₀ (g₀ W₁) ≫ ξ₀) (eqToHom h1 ≫ k ≫ α.inv.app (stdObj K W₂))
        hcomm_rel).choose_spec.2
      refine (hu (uK ≫ η₂) ⟨?_, (Category.assoc uK η₂ _).trans
          ((congrArg (uK ≫ ·) spη₂.2).trans
            ((Category.assoc uK _ ξ₀).symm.trans (congrArg (· ≫ ξ₀) spK.2)))⟩).trans
        (hu (η₁ ≫ F.map (stdPull K k)) ⟨?_, ?_⟩).symm
      · exact (pM.map_comp uK η₂).trans ((congrArg₂ (· ≫ ·) spK.1 spη₂.1).trans
          ((Category.assoc (eqToHom h1) (k ≫ eqToHom h2.symm) _).trans
            (congrArg (eqToHom h1 ≫ ·) (eqToHom_cancel_after k h2 (α.inv.app (stdObj K W₂))))))
      · have hkm : pM.map (F.map (stdPull K k)) =
            α.hom.app (stdObj K W₁) ≫ k ≫ α.inv.app (stdObj K W₂) :=
          iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K k))
        exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) spη₁.1 hkm).trans
          (iso_cancel_mid (α.app (stdObj K W₁)) (eqToHom h1) (k ≫ α.inv.app (stdObj K W₂))))
      · exact (Category.assoc η₁ _ _).trans
          ((congrArg (η₁ ≫ ·) ((F.map_comp _ _).symm.trans (congrArg F.map hpull_c))).trans spη₁.2)
    let h2 := (hp.exists_pullback s₀ W₂ (g₀ W₂)).choose_spec.choose
    have hu := (hp.isStronglyCartesian ξ₀ ((autEq W₁ (k ≫ γ)).1 ≫ ξ₀) (eqToHom h1 ≫ g₀ W₁)
      ((pM.map_comp _ _).trans (congrArg (· ≫ pM.map ξ₀) (autEq W₁ (k ≫ γ)).2))).choose_spec.2
    refine (hu _ ⟨(autEq W₁ _).2, rfl⟩).trans (hu (uK ≫ (autEq W₂ γ).1) ⟨?_, ?_⟩).symm
    · exact (pM.map_comp uK _).trans ((congrArg₂ (· ≫ ·) spK.1 (autEq W₂ γ).2).trans
        ((Category.assoc (eqToHom h1) _ _).trans (congrArg (eqToHom h1 ≫ ·)
          ((eqToHom_cancel_after k h2 (g₀ W₂)).trans hgk.symm))))
    · have h1' : (uK ≫ (autEq W₂ γ).1) ≫ ξ₀ =
          (uK ≫ η₂) ≫ F.map (autOverToMorHom K (termOver K W₂) γ) :=
        (Category.assoc uK _ ξ₀).trans ((congrArg (uK ≫ ·) (haut_post W₂ γ)).trans
          (Category.assoc uK η₂ _).symm)
      have h2' : (uK ≫ η₂) ≫ F.map (autOverToMorHom K (termOver K W₂) γ) =
          η₁ ≫ F.map (stdPull K k ≫ autOverToMorHom K (termOver K W₂) γ) :=
        (congrArg (· ≫ _) hη_rel).trans
          ((Category.assoc η₁ _ _).trans (congrArg (η₁ ≫ ·) (F.map_comp _ _).symm))
      have h3' : stdPull K k ≫ autOverToMorHom K (termOver K W₂) γ =
          autOverToMorHom K (termOver K W₁) (k ≫ γ) :=
        (autOverToMorHom_precomp K k (termOver K W₂) γ).trans (by rw [hkt])
      exact h1'.trans (h2'.trans ((congrArg (fun m => η₁ ≫ F.map m) h3').trans
        (haut_post W₁ (k ≫ γ)).symm))
  obtain ⟨u, hu_atlas⟩ := halg.exists_smooth_atlas
  obtain ⟨P, sP, hetP, hSmoothP, hSurjP⟩ := hu_atlas s₀
  have hs₀_iso : IsIso (pM.obj s₀).hom := by
    have hw : (eqToHom hs₀).left = (pM.obj s₀).hom :=
      (Category.comp_id (eqToHom hs₀).left).symm.trans (Over.w (eqToHom hs₀))
    rw [← hw]
    exact ⟨⟨(eqToHom hs₀.symm).left,
      by change (eqToHom hs₀ ≫ eqToHom hs₀.symm).left = 𝟙 _; rw [eqToHom_trans, eqToHom_refl]; rfl,
      by change (eqToHom hs₀.symm ≫ eqToHom hs₀).left = 𝟙 _; rw [eqToHom_trans, eqToHom_refl]; rfl⟩⟩
  have : Smooth P.hom := by
    rw [← Over.w sP.2.1]
    have hs : Smooth (pM.obj s₀).hom := inferInstance
    exact MorphismProperty.comp_mem @Smooth sP.2.1.left (pM.obj s₀).hom hSmoothP hs
  have : Surjective P.hom := by
    rw [← Over.w sP.2.1]
    have : Surjective (pM.obj s₀).hom := inferInstance
    exact inferInstance
  let U : Over (baseScheme K) := pM.obj u
  obtain ⟨φP, hEtφP, hφP_fst, hφP_diag⟩ :=
    action_pullback_etale K hst hs₀ autEq haut_nat haut_id u P sP hetP P sP
  obtain ⟨𝒰, h𝒰⟩ := hess u
  have ht_prime : (Ideal.span ({(X : BaseRing K)} : Set (BaseRing K))).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let sPt : baseScheme K := ⟨Ideal.span ({(X : BaseRing K)} : Set (BaseRing K)), ht_prime⟩
  obtain ⟨x₀, hx₀⟩ := (inferInstance : Surjective P.hom).surj sPt
  let u₀ : U.left := sP.1.left x₀
  have hu₀ : U.hom u₀ = sPt := by
    change (sP.1.left ≫ U.hom) x₀ = sPt
    rw [Over.w sP.1]; exact hx₀
  obtain ⟨i₀, v₀, hv₀⟩ := 𝒰.jointlySurjective u₀
  let V : Over (baseScheme K) := 𝒰.obj i₀
  have : Flat (𝒰.map i₀).left := 𝒰.flat i₀
  obtain ⟨cV, hcV, φVu, hφVu⟩ := h𝒰 i₀
  have hcV_eq : cV = stdObj K V := by
    have h1 := morCFG_eq_stdObj K cV
    change cV.base = V at hcV
    rw [h1, hcV]
  subst hcV_eq
  let sV : (twoFiberPresheaf hp u s₀).obj (op V) :=
    let hV := (hp.exists_pullback u V (𝒰.map i₀)).choose_spec.choose
    let pbV : pbObj hp u (𝒰.map i₀) ⟶ u := pbHom hp u (𝒰.map i₀)
    have hpbV : pM.map pbV = eqToHom hV ≫ 𝒰.map i₀ :=
      (hp.exists_pullback u V (𝒰.map i₀)).choose_spec.choose_spec.choose_spec
    have hc1 : pM.map pbV = (eqToHom hV ≫ α.inv.app (stdObj K V)) ≫ pM.map φVu := by
      have hR : (eqToHom hV ≫ α.inv.app (stdObj K V)) ≫ pM.map φVu =
          eqToHom hV ≫ eqToHom hcV ≫ 𝒰.map i₀ :=
        (congrArg _ hφVu).trans
          (iso_cancel_mid (α.app (stdObj K V)) (eqToHom hV) (eqToHom hcV ≫ 𝒰.map i₀))
      have hcV_id : eqToHom hcV ≫ 𝒰.map i₀ = 𝒰.map i₀ := Category.id_comp _
      exact hpbV.trans ((congrArg (eqToHom hV ≫ ·) hcV_id.symm).trans hR.symm)
    let l1 : pbObj hp u (𝒰.map i₀) ⟶ F.obj (stdObj K V) :=
      (hp.isStronglyCartesian φVu pbV _ hc1).choose
    have hl1 : pM.map l1 = eqToHom hV ≫ α.inv.app (stdObj K V) :=
      (hp.isStronglyCartesian φVu pbV _ hc1).choose_spec.1.1
    let toC0 : pbObj hp u (𝒰.map i₀) ⟶ F.obj c₀ := l1 ≫ F.map (stdPull K (termOver K V))
    have hc2 : pM.map toC0 = (eqToHom hV ≫ g₀ V) ≫ pM.map ξ₀ := by
      have hsm : pM.map (F.map (stdPull K (termOver K V))) =
          α.hom.app (stdObj K V) ≫ termOver K V ≫ α.inv.app c₀ :=
        iso_shift_assoc (α.app _) (α.hom.naturality (stdPull K (termOver K V)))
      have hL := iso_cancel_mid (α.app (stdObj K V)) (eqToHom hV)
        (termOver K V ≫ α.inv.app c₀)
      have hR := (congrArg _ hξ₀).trans
        (eqToHom_cancel_mid3 hV (termOver K V) hs₀ (α.inv.app c₀))
      exact (pM.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hl1 hsm).trans (hL.trans hR.symm))
    ⟨𝒰.map i₀, g₀ V,
      ⟨(hp.isStronglyCartesian ξ₀ toC0 (eqToHom hV ≫ g₀ V) hc2).choose,
        (hp.isStronglyCartesian ξ₀ toC0 (eqToHom hV ≫ g₀ V) hc2).choose_spec.1.1⟩⟩
  obtain ⟨φV, hEtφV, hφV_fst, _⟩ :=
    action_pullback_etale K hst hs₀ autEq haut_nat haut_id u P sP hetP V sV
  obtain ⟨U₀, hU₀aff, hu₀U₀, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens U.left)
      (x := u₀) (U := ⊤) trivial
  let A : Type u := Γ(U.left, U₀)
  let iA : Spec (.of A) ⟶ U.left := hU₀aff.fromSpec
  have : IsOpenImmersion iA := hU₀aff.isOpenImmersion_fromSpec
  obtain ⟨q₀pt, hq₀pt⟩ : ∃ q : Spec (.of A), iA q = u₀ := by
    have hmem : u₀ ∈ Set.range iA := hU₀aff.range_fromSpec.symm ▸ (hu₀U₀ : u₀ ∈ (U₀ : Set U.left))
    exact hmem
  let fSA := (Scheme.Spec.preimage (iA ≫ U.hom)).unop
  have hfSA : Spec.map fSA = (iA ≫ U.hom) := Scheme.Spec.map_preimage (iA ≫ U.hom)
  let algSA : Algebra (BaseRing K) A := fSA.hom.toAlgebra
  have hiA_S : iA ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) A)) :=
    hfSA.symm
  have htq₀ : algebraMap (BaseRing K) A X ∈ q₀pt.asIdeal := by
    have hmap : (iA ≫ U.hom) q₀pt = sPt := by
      change U.hom (iA q₀pt) = sPt; rw [hq₀pt, hu₀]
    rw [hiA_S] at hmap
    have hcom : Ideal.comap (algebraMap (BaseRing K) A) q₀pt.asIdeal = sPt.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hmap
    change X ∈ Ideal.comap (algebraMap (BaseRing K) A) q₀pt.asIdeal
    rw [hcom]
    exact Ideal.subset_span rfl
  obtain ⟨B, instCB, algAB, iB, instOpenB, p₀pt, hp₀pt, hiB_U, hpq⟩ :=
    exists_affine_chart_over sP.1.left iA x₀ q₀pt hq₀pt.symm
  obtain ⟨C, instCC, algAC, iC, instOpenC, r₀pt, hr₀pt, hiC_U, hrq⟩ :=
    exists_affine_chart_over (𝒰.map i₀).left iA v₀ q₀pt (hv₀.trans hq₀pt.symm)
  let algSB : Algebra (BaseRing K) B := ((algebraMap A B).comp (algebraMap (BaseRing K) A)).toAlgebra
  let algSC : Algebra (BaseRing K) C := ((algebraMap A C).comp (algebraMap (BaseRing K) A)).toAlgebra
  let algKB : Algebra K B := ((algebraMap (BaseRing K) B).comp Polynomial.C).toAlgebra
  have : IsScalarTower (BaseRing K) A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (BaseRing K) A C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower K (BaseRing K) B := IsScalarTower.of_algebraMap_eq' rfl
  have hiB_S : iB ≫ P.hom = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B)) := by
    rw [← Over.w sP.1, ← Category.assoc, hiB_U, Category.assoc, hiA_S,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hiC_S : iC ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) C)) := by
    rw [← Over.w (𝒰.map i₀), ← Category.assoc, hiC_U, Category.assoc, hiA_S,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hSmoothSB : Smooth (Spec.map (CommRingCat.ofHom (algebraMap (BaseRing K) B))) := by
    rw [← hiB_S]; exact inferInstance
  have : Algebra.Smooth (BaseRing K) B := by
    have hs : (algebraMap (BaseRing K) B).Smooth :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSmoothSB
    rw [RingHom.Smooth] at hs
    exact hs
  have hFlatAC_comp : Flat (Spec.map (CommRingCat.ofHom (algebraMap A C)) ≫ iA) := by
    rw [← hiC_U]; exact inferInstance
  have hFlatAC : Flat (Spec.map (CommRingCat.ofHom (algebraMap A C))) :=
    flat_of_comp_openImmersion _ iA
  have : Module.Flat A C := by
    have hf : (algebraMap A C).Flat :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mp hFlatAC
    rw [RingHom.Flat] at hf
    convert hf
    exact Algebra.algebra_ext _ _ fun _ => rfl
  obtain ⟨ψ, algCB, halgCB, hψ_et, _⟩ :=
    restrict_etale_to_affine K P.hom V.hom sP.1.left (𝒰.map i₀).left φV hφV_fst
      iA iB iC hiB_S hiC_S hiB_U hiC_U
  have hψ_flat : @Module.Flat (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) _ _ algCB.toModule := by
    let _ : Algebra (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) := algCB
    have : Algebra.Etale (C ⊗[BaseRing K] AutRing K) (C ⊗[A] B) := hψ_et
    exact inferInstance
  obtain ⟨θ, algBB, halgBB, hθ_et, hθ_comm⟩ :=
    restrict_etale_to_affine K P.hom P.hom sP.1.left sP.1.left φP hφP_fst
      iA iB iB hiB_S hiB_S hiB_U hiB_U
  have hdiag : ∀ z : B ⊗[BaseRing K] AutRing K,
      Algebra.TensorProduct.lmul' A (S := B) (θ z) =
        Algebra.TensorProduct.lift (AlgHom.id (BaseRing K) B)
          ((Algebra.ofId (BaseRing K) B).comp (autIdHom K))
          (fun _ _ => Commute.all _ _) z :=
    affine_diag_eq K A B sP.1.left P.hom iA iB hiB_U hiB_S φP (by exact hφP_diag rfl rfl) θ hθ_comm
  have := q₀pt.isPrime
  have := p₀pt.isPrime
  have := r₀pt.isPrime
  exact no_etale_groupoid_slice K A B C q₀pt.asIdeal p₀pt.asIdeal r₀pt.asIdeal
    hpq hrq htq₀ ψ algCB halgCB hψ_flat θ algBB halgBB hθ_et hdiag

lemma ulift_rat_charZero : CharZero (ULift.{u} ℚ) :=
  ⟨fun {m n} h => Nat.cast_injective (R := ℚ) (by
    have hdown : ∀ k : ℕ, ((k : ULift.{u} ℚ)).down = (k : ℚ) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Nat.cast_succ, Nat.cast_succ]
          exact congrArg (· + 1) ih
    have := congrArg ULift.down h
    rwa [hdown, hdown] at this)⟩

end SchemeStackBridge

end MO379742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379742.main) :=
  have := MO379742.ulift_rat_charZero
  MO379742.disproof_over_field (ULift ℚ)
