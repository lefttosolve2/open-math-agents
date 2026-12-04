import OMAStatements.S_arxiv_2310_19404
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hx : ∀ x : ℝ, ∑ i : Fin (k + 1), g i * x ^ (i : ℕ) = 0 := by
    intro x
    have h := congrFun hg (Real.arctan x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    set c : ℝ := 1 / Real.sqrt (1 + x ^ 2) with hc
    have hcpos : 0 < c := by positivity
    have hs : Real.sin (Real.arctan x) = x * c := by rw [Real.sin_arctan, hc]; ring
    have hco : Real.cos (Real.arctan x) = c := by rw [Real.cos_arctan, hc]
    have hterm : ∀ i : Fin (k + 1), g i * (Real.sin (Real.arctan x) ^ (i : ℕ) *
        Real.cos (Real.arctan x) ^ (k - (i : ℕ))) = (g i * x ^ (i : ℕ)) * c ^ k := by
      intro i
      have hik : (i : ℕ) + (k - (i : ℕ)) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)
      rw [hs, hco, mul_pow, mul_assoc, mul_assoc, ← pow_add, hik]
    simp_rw [hterm] at h
    rw [← Finset.sum_mul] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact h1
    · exact absurd (pow_eq_zero_iff'.1 h1).1 hcpos.ne'
  set p : Polynomial ℝ := ∑ i : Fin (k + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ) with hp
  have hp0 : p = 0 := by
    apply Polynomial.funext
    intro x
    rw [hp, Polynomial.eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero]
    exact hx x
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (j : ℕ)) hp0
  simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro i _ hij
    rw [if_neg]
    intro h
    exact hij (Fin.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ j) h
