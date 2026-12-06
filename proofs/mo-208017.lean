import OMAStatements.S_mo_208017
import Mathlib

open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP heq
  have mono : ∀ (m : Fin 2 →₀ ℕ) (c : ℂ), m 0 + m 1 ≤ 2 →
      (MvPolynomial.aeval (fun i => DirectSum.of OMA.S_mo_208017.Level11Form 2 (φ i))
        (MvPolynomial.monomial m c)) 8 = 0 := by
    intro m c h
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
      ModularForm.directSum_of_pow, ModularForm.directSum_of_pow,
      DirectSum.of_mul_of, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne]
    · simp
    · omega
  have h8 := congrArg (fun x => x 8) heq
  simp only at h8
  rw [ModularForm.directSum_of_pow] at h8
  conv_rhs at h8 => rw [P.as_sum, map_sum]
  rw [DFinsupp.finsetSum_apply] at h8
  rw [Finset.sum_eq_zero (fun m hm => mono m _ ?_)] at h8
  · have : (C.pow 2) = 0 := by
      have := h8; simpa [DirectSum.of_eq_same] using this
    apply hC
    ext z
    have h2 := congrArg (fun g => g z) this
    simp only [ModularForm.coe_pow, Pi.pow_apply, ModularForm.zero_apply] at h2
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  · have := MvPolynomial.le_totalDegree hm
    rw [hP, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    exact this
