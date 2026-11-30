import OMAStatements.S_mo_150378

-- Credit: @Oceanswave
/-! Direct proof of `mo-150378`: expand `laguerre α k ^ 3 * laguerre α n` in monomials and integrate termwise via `Real.Gamma_eq_integral`. -/

open MeasureTheory Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_150378.main := by
  intro α δ k n _ hδα
  dsimp only
  set P := OMA.S_mo_150378.laguerre α k ^ 3 * OMA.S_mo_150378.laguerre α n
  have hs : ∀ j : ℕ, 0 < α - δ + (j : ℝ) + 1 := fun j => by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have heq : EqOn (fun x : ℝ => (OMA.S_mo_150378.laguerre α k).eval x ^ 3 * (OMA.S_mo_150378.laguerre α n).eval x *
      x ^ (α - δ) * Real.exp (-x))
      (fun x : ℝ => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (Real.exp (-x) * x ^ (α - δ + (j : ℝ) + 1 - 1))) (Ioi 0) := by
    intro x hx
    dsimp only
    have hP : (OMA.S_mo_150378.laguerre α k).eval x ^ 3 * (OMA.S_mo_150378.laguerre α n).eval x = P.eval x := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_pow]
    rw [hP, Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show α - δ + (j : ℝ) + 1 - 1 = (α - δ) + (j : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_finsetSum _ fun j _ => (Real.GammaIntegral_convergent (hs j)).integrable.const_mul (P.coeff j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, ← Real.Gamma_eq_integral (hs j)]
