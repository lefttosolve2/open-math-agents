import OMAStatements.S_mo_334927
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

namespace D8Var
open MvPolynomial

variable {n s : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
noncomputable def pointEval (x : Fin n → ℂ) (hx : x ∈ zeroLocus ℂ I) :
    (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (aeval x) hx

@[simp] lemma pointEval_mk (x : Fin n → ℂ) (hx : x ∈ zeroLocus ℂ I)
    (p : MvPolynomial (Fin n) ℂ) :
    pointEval I x hx (Ideal.Quotient.mk I p)=aeval x p := rfl

lemma pointEval_injective : Function.Injective (fun x : zeroLocus ℂ I => pointEval I x x.property) := by
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrArg (fun f : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] ℂ =>
    f (Ideal.Quotient.mk I (X i))) h
  simpa using he

lemma points_surjective
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I))
    (hg : Function.Injective g) (hi : g.toRingHom.IsIntegral) (y : Fin s → ℂ) :
    ∃ x : zeroLocus ℂ I, ∀ i, pointEval I x x.property (g (X i))=y i := by
  classical
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  let S := MvPolynomial (Fin s) ℂ
  letI : Algebra S A := g.toAlgebra
  haveI : Algebra.IsIntegral S A := ⟨hi⟩
  let P : Ideal S := vanishingIdeal ℂ {y}
  haveI : P.IsMaximal := by dsimp [P,S]; infer_instance
  have hk : RingHom.ker (algebraMap S A) ≤ P := by
    have he : RingHom.ker (algebraMap S A)=⊥ := (RingHom.injective_iff_ker_eq_bot _).mp hg
    rw [he]
    exact bot_le
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=A) P hk
  haveI := hQ
  let J : Ideal (MvPolynomial (Fin n) ℂ) := Q.comap (Ideal.Quotient.mk I)
  haveI : J.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (Ideal.Quotient.mk_surjective)
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ (I:=J) inferInstance
  have hxJ : ∀ p ∈ J, aeval x p=0 := by
    intro p hp
    rw [hx] at hp
    exact hp x (by simp)
  have hzero : x ∈ zeroLocus ℂ I := by
    intro p hp
    apply hxJ p
    change Ideal.Quotient.mk I p ∈ Q
    simpa only [Ideal.Quotient.eq_zero_iff_mem.mpr hp] using Q.zero_mem
  have hkill : ∀ a ∈ Q, pointEval I x hzero a=0 := by
    intro a ha
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hxJ p ha
  refine ⟨⟨x,hzero⟩,?_⟩
  intro i
  have hmem : X i-C (y i) ∈ P := by
    change ∀ z ∈ ({y} : Set (Fin s → ℂ)), aeval z (X i-C (y i))=0
    intro z hz
    subst z
    simp
  have hmemQ : g (X i-C (y i)) ∈ Q := by
    change X i-C (y i) ∈ Q.comap (algebraMap S A)
    rw [hQP]
    exact hmem
  have he := hkill _ hmemQ
  apply sub_eq_zero.mp
  simpa using he


set_option synthInstance.maxHeartbeats 200000 in
lemma finite_of_zero_normalization
    (g : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I))
    (hf : g.Finite) : (zeroLocus ℂ I).Finite := by
  classical
  let A := MvPolynomial (Fin n) ℂ ⧸ I
  let S := MvPolynomial (Fin 0) ℂ
  letI : Algebra S A := g.toAlgebra
  haveI : IsScalarTower ℂ S A := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  haveI : Module.Finite S A := hf
  haveI : Module.Finite ℂ S := Module.Finite.of_surjective
    (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm.toLinearMap
    (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm.surjective
  haveI : Module.Finite ℂ A := Module.Finite.trans S A
  haveI : Finite (A →ₐ[ℂ] ℂ) := inferInstance
  haveI : Finite (zeroLocus ℂ I) := Finite.of_injective _ (pointEval_injective I)
  exact Set.toFinite _

lemma closed_zeroLocus : IsClosed (zeroLocus ℂ I) := by
  change IsClosed {x : Fin n → ℂ | ∀ p, p ∈ I → eval x p=0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma positive_normalization_unbounded
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I))
    (hg : Function.Injective g) (hi : g.toRingHom.IsIntegral) (hs : 0 < s) :
    ¬ Bornology.IsBounded (zeroLocus ℂ I) := by
  intro hb
  have hc : IsCompact (zeroLocus ℂ I) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨closed_zeroLocus I,hb⟩
  let i : Fin s := ⟨0,hs⟩
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (g (X i))
  have him : (fun x : Fin n → ℂ => eval x p) '' zeroLocus ℂ I=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨x,hx⟩ := points_surjective I g hg hi (fun _ => z)
    refine ⟨x,x.property,?_⟩
    have he := hx i
    rw [← hp] at he
    exact he
  have hcomp := hc.image (MvPolynomial.continuous_eval p)
  rw [him] at hcomp
  exact NormedSpace.unbounded_univ ℂ ℂ hcomp.isBounded

lemma bounded_iff_finite : Bornology.IsBounded (zeroLocus ℂ I) ↔ (zeroLocus ℂ I).Finite := by
  classical
  constructor
  · intro hb
    by_cases hI : I=⊤
    · subst I
      simpa using (Set.finite_empty : (∅ : Set (Fin n → ℂ)).Finite)
    let A := MvPolynomial (Fin n) ℂ ⧸ I
    haveI : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
    obtain ⟨s,g,hg,hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
    have hs : s=0 := by
      by_contra hn
      exact positive_normalization_unbounded I g hg (RingHom.Finite.to_isIntegral hf) (Nat.pos_of_ne_zero hn) hb
    subst s
    exact finite_of_zero_normalization I g hf
  · exact fun hf => hf.isBounded

end D8Var

theorem OMA.solution : type_of% @OMA.S_mo_334927.main := by
  intro n I
  exact D8Var.bounded_iff_finite I
