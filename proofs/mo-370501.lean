import OMAStatements.S_mo_370501

open OMA.S_mo_370501 PowerSeries
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  let A : ℝ⟦X⟧ := 1 + X ^ 2 * tail γ
  let P : ℝ⟦X⟧ := reciprocalExpansion γ
  have hA0 : A.constantCoeff = 1 := by simp [A]
  have hA1 : A.coeff 1 = 0 := by simp [A, coeff_X_pow_mul']
  have hAi1 : A⁻¹.coeff 1 = 0 := by
    have he := congrArg (coeff (R := ℝ) 1)
      (PowerSeries.mul_inv_cancel A (hA0.trans_ne one_ne_zero))
    change coeff 1 (A * A⁻¹) = coeff 1 (1 : ℝ⟦X⟧) at he
    rw [coeff_one_mul, hA0, hA1, zero_mul, mul_one, zero_add] at he
    simpa using he
  have hP0 : P.constantCoeff = 0 := by simp [P, reciprocalExpansion]
  have hP1 : P.coeff 1 = 1 := by
    change coeff 1 (X * A⁻¹) = 1
    rw [show (X : ℝ⟦X⟧) = X ^ 1 from (pow_one _).symm]
    rw [show 1 = 0 + 1 from rfl, coeff_X_pow_mul, coeff_zero_eq_constantCoeff]
    simp [hA0]
  have hP2 : P.coeff 2 = 0 := by
    change coeff 2 (X * A⁻¹) = 0
    simpa only [pow_one] using (coeff_X_pow_mul A⁻¹ 1 1).trans hAi1
  let : Invertible (P.coeff 1) := hP1 ▸ invertibleOne
  have hi : ⅟(P.coeff 1) = 1 := by
    exact (invOf_eq_inv _).trans (by simp [hP1])
  let Q := P.substInv
  have hQ0 : Q.coeff 0 = 0 := by simp [Q, coeff_zero_eq_constantCoeff]
  have hQ1 : Q.coeff 1 = 1 := by simpa [Q, coeff_one_substInv] using hi
  have hr (n : ℕ) : Q.coeff (n + 2) =
      -coeff (n + 2) (P.subst (∑ i : Fin (n + 2), C (Q.coeff i.val) * X ^ i.val)) := by
    change coeff (n + 2) (mk (substInvFun P)) =
      -coeff (n + 2) (P.subst (∑ i : Fin (n + 2),
        C (coeff i.val (mk (substInvFun P))) * X ^ i.val))
    simp only [coeff_mk]
    nth_rw 1 [substInvFun]
    · rw [hi, neg_mul, one_mul]
    · omega
  refine ⟨Q, P.subst_substInv_right hP0, P.subst_substInv_left hP0, hQ0, hQ1, ?_, hr⟩
  have hsum : (∑ i : Fin 2, C (Q.coeff i.val) * X ^ i.val) = X := by
    simp [Fin.sum_univ_two, hQ0, hQ1]
  simpa [hsum, X_subst, hP2] using hr 0
