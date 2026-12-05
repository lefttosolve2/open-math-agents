import OMAStatements.S_arxiv_2310_19404

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  classical
  intro k
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  let p : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.monomial (j : ℕ) (a j)
  have hp : p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    let t := Real.arctan x
    have hc : Real.cos t ≠ 0 := (Real.cos_arctan_pos x).ne'
    have hs : Real.sin t = x * Real.cos t := by
      apply (div_eq_iff hc).mp
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.tan_arctan x
    have ht := congrFun h t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
    have hz : p.eval x * Real.cos t ^ k = 0 := by
      dsimp only [p]
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      simp only [Polynomial.eval_monomial]
      rw [← ht]
      apply Finset.sum_congr rfl
      intro j _
      have hj : (j : ℕ) + (k - (j : ℕ)) = k :=
        Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
      have hpow : Real.cos t ^ (j : ℕ) * Real.cos t ^ (k - (j : ℕ)) = Real.cos t ^ k := by
        rw [← pow_add, hj]
      simp only [hs, mul_pow, mul_assoc, hpow]
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hc)
  have hcoeff : p.coeff (i : ℕ) = a i := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_eq_val]
  rw [hp, Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm
