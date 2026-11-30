import OMAStatements.S_arxiv_1904_13284
import Mathlib

universe u

open OMA.S_arxiv_1904_13284

namespace OMA.P_arxiv_1904_13284

open Polynomial TrivSqZeroExt

variable {A : Type u} [CommRing A]

/-- the ring hom `A[X] → A ⋉ A`, `X ↦ (0, 1)` -/
noncomputable def φ : A[X] →ₐ[A] TrivSqZeroExt A A := aeval (R := A) (inr 1 : TrivSqZeroExt A A)

lemma fst_aeval (p : A[X]) : (φ p).fst = p.coeff 0 := by
  show (TrivSqZeroExt.fstHom A A A) (aeval (R := A) (inr 1 : TrivSqZeroExt A A) p) = _
  rw [← Polynomial.aeval_algHom_apply, coeff_zero_eq_aeval_zero]
  simp

lemma inr_pow (n : ℕ) : (inr 1 : TrivSqZeroExt A A) ^ (n + 2) = 0 := by
  rw [pow_add, sq, inr_mul_inr, mul_zero]

lemma snd_aeval (p : A[X]) : (φ p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, snd_add, hp, hq, coeff_add]
  | monomial n a =>
    rw [φ, aeval_monomial, coeff_monomial]
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · rw [inr_pow, mul_zero]; simp

lemma ker_eq : RingHom.ker (φ (A := A)).toRingHom = Ideal.span {(X : A[X]) ^ 2} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h d hd
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fst_aeval, snd_aeval, fst_zero,
      snd_zero] at h1 h2
    interval_cases d
    · exact h1
    · exact h2
  · intro h
    ext
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fst_aeval, fst_zero]
      exact h 0 (by norm_num)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, snd_aeval, snd_zero]
      exact h 1 (by norm_num)

lemma surj : Function.Surjective (φ (A := A)).toRingHom := by
  intro z
  refine ⟨C z.fst + C z.snd * X, ?_⟩
  ext
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fst_aeval]
    simp
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, snd_aeval]
    simp

end OMA.P_arxiv_1904_13284

open OMA.P_arxiv_1904_13284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  exact ⟨((Ideal.quotEquivOfEq ker_eq).symm.trans
    (RingHom.quotientKerEquivOfSurjective surj)).symm⟩
