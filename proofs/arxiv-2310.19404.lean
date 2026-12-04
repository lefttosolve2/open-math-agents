import OMAStatements.S_arxiv_2310_19404

namespace OMA.P_arxiv_2310_19404

open OMA.S_arxiv_2310_19404

theorem solution : type_of% @OMA.S_arxiv_2310_19404.main := by
  intro k
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Polynomial ℝ := ∑ j : Fin (k + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hP_eval : ∀ x : ℝ, P.eval x = 0 := by
    intro x
    let t : ℝ := Real.arctan x
    have hcos_pos : 0 < Real.cos t := Real.cos_arctan_pos x
    have htan : Real.tan t = x := Real.tan_arctan x
    have h0 : (∑ j : Fin (k + 1), c j * (Real.sin t ^ (j : ℕ) * Real.cos t ^ (k - (j : ℕ)))) = 0 := by
      have := congrFun hc t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hdiv : P.eval x * Real.cos t ^ k = 0 := by
      rw [← h0]
      simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hpow : Real.cos t ^ k = Real.cos t ^ (j : ℕ) * Real.cos t ^ (k - (j : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hpow, ← htan, Real.tan_eq_sin_div_cos, div_pow]
      have hcosj : Real.cos t ^ (j : ℕ) ≠ 0 := pow_ne_zero _ hcos_pos.ne'
      field_simp [hcosj]
    exact (mul_eq_zero.mp hdiv).resolve_right (pow_ne_zero k hcos_pos.ne')
  have hP_zero : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite (Set.univ : Set ℝ) := Set.infinite_univ
    have hsub : (Set.univ : Set ℝ) ⊆ (P.roots.toFinset : Set ℝ) := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval x))
    exact hinf (P.roots.toFinset.finite_toSet.subset hsub)
  intro j
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (j : ℕ)) hP_zero
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro b _ hbj
    have hne : (j : ℕ) ≠ (b : ℕ) := fun h => hbj (Fin.ext h.symm)
    simp [hne]
  · intro hj_not; exact absurd (Finset.mem_univ j) hj_not

end OMA.P_arxiv_2310_19404

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404.main :=
  OMA.P_arxiv_2310_19404.solution
