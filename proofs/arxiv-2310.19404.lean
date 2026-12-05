import OMAStatements.S_arxiv_2310_19404

-- Problem: arxiv-2310.19404
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hu : ∀ u : ℝ, ∑ j : Fin (k + 1), g j * u ^ (j : ℕ) = 0 := by
    intro u
    have h1 : ∑ j : Fin (k + 1), g j * (Real.sin (Real.arctan u) ^ (j : ℕ) *
        Real.cos (Real.arctan u) ^ (k - (j : ℕ))) = 0 := by
      have h0 := congrFun hg (Real.arctan u)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h0
    have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h2 : ∑ j : Fin (k + 1), g j * u ^ (j : ℕ) = (Real.sqrt (1 + u ^ 2)) ^ k *
        ∑ j : Fin (k + 1), g j * (Real.sin (Real.arctan u) ^ (j : ℕ) *
          Real.cos (Real.arctan u) ^ (k - (j : ℕ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
      have h3 : (Real.sqrt (1 + u ^ 2)) ^ k =
          (Real.sqrt (1 + u ^ 2)) ^ (j : ℕ) * (Real.sqrt (1 + u ^ 2)) ^ (k - (j : ℕ)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h3, Real.sin_arctan, Real.cos_arctan, div_pow, one_div, inv_pow]
      field_simp
    rw [h2, h1, mul_zero]
  have hp : (∑ j : Fin (k + 1), Polynomial.C (g j) * Polynomial.X ^ (j : ℕ) : Polynomial ℝ) = 0 := by
    apply Polynomial.funext
    intro u
    simp [Polynomial.eval_finsetSum, hu u]
  have hc := congrArg (fun p => Polynomial.coeff p (i : ℕ)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ i) h
