import OMAStatements.S_mo_150378

open MeasureTheory Set Polynomial OMA.S_mo_150378

theorem OMA.solution : type_of% @OMA.S_mo_150378.main := by
  intro α δ k n _ hδ
  let P := laguerre α k ^ 3 * laguerre α n
  change _ = ∑ j ∈ Finset.range (P.natDegree + 1),
    P.coeff j * Real.Gamma (α - δ + j + 1)
  have adj (j : ℕ) : -1 < α - δ + (j : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have int (j : ℕ) : IntegrableOn (fun x : ℝ =>
      x ^ (α - δ + (j : ℝ)) * Real.exp (-x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (adj j) zero_lt_one
  calc
    _ = ∫ x : ℝ in Ioi 0, ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (x ^ (α - δ + (j : ℝ)) * Real.exp (-x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : 0 < x := hx
      have heval : (laguerre α k).eval x ^ 3 * (laguerre α n).eval x = P.eval x := by
        simp [P, eval_mul, eval_pow]
      dsimp only
      rw [heval, eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.rpow_add hx₀, Real.rpow_natCast]
      ring
    _ = _ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_const_mul, Real.Gamma_eq_integral (by linarith [adj j]),
          add_sub_cancel_right]
        simp only [mul_comm (Real.exp _)]
      · intro j _
        exact (int j).const_mul _
