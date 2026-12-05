import OMAStatements.S_mo_291030
import Mathlib

theorem OMA.eval_normForm {d n : ℕ} (p : ℕ) (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (y : Fin d → ℝ) :
    MvPolynomial.eval y (OMA.S_mo_291030.normForm p A) = ∑ i : Fin n, (A y i) ^ p := by
  unfold OMA.S_mo_291030.normForm
  simp only [map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp A B hA hB
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(LinearEquiv.ofInjective A hA).trans (e.trans (LinearEquiv.ofInjective B hB).symm), ?_⟩
    apply MvPolynomial.funext
    intro y
    rw [OMA.eval_normForm, OMA.eval_normForm]
    have h := he (LinearEquiv.ofInjective A hA y)
    simp only [hp.pow_abs, LinearEquiv.ofInjective_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp
  · rintro ⟨T, hT⟩
    refine ⟨(LinearEquiv.ofInjective A hA).symm.trans (T.trans (LinearEquiv.ofInjective B hB)), ?_⟩
    intro x
    have h := congrArg (MvPolynomial.eval ((LinearEquiv.ofInjective A hA).symm x)) hT
    rw [OMA.eval_normForm, OMA.eval_normForm] at h
    simp only [hp.pow_abs]
    simp only [LinearEquiv.trans_apply, LinearEquiv.ofInjective_apply]
    rw [LinearEquiv.ofInjective_symm_apply] at h
    rw [h]
    rfl
