import OMAStatements.S_arxiv_2603_13105
import Mathlib

/-!
By the multinomial theorem (`MvPolynomial.coeff_sum_X_pow_of_fintype`) the coefficient of
`d` in `(∑ v, X v) ^ r` is the multinomial of `d` when `∑ v, d v = r` and `0` otherwise.
With `d = free - remaining` and `r = ∑ v, free v`, the degree condition holds exactly when
`remaining = 0`, and then the multinomial is `r ! / ∏ v, (free v)!`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  intro V _ r free hr remaining
  classical
  subst hr
  have hsum : ∀ d : V →₀ ℕ, (d.sum fun _ m => m) = ∑ v, d v :=
    fun d => Finsupp.sum_fintype _ _ (fun _ => rfl)
  by_cases h : remaining ≤ free
  · simp only [OMA.S_arxiv_2603_13105.removalCoeff, h, if_true]
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, hsum]
    by_cases h0 : remaining = 0
    · subst h0
      rw [tsub_zero, if_pos rfl, if_pos rfl,
        Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      rfl
    · rw [if_neg h0, if_neg]
      · exact Nat.cast_zero
      intro hs
      have e : ∑ v, (free - remaining) v + ∑ v, remaining v = ∑ v, free v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl
          (fun v _ => by rw [Finsupp.tsub_apply]; exact tsub_add_cancel_of_le (Finsupp.le_def.1 h v))
      have hz : ∑ v, remaining v = 0 := by omega
      apply h0
      ext v
      exact (Finset.sum_eq_zero_iff.1 hz) v (Finset.mem_univ v)
  · have h0 : remaining ≠ 0 := by
      rintro rfl
      exact h (Finsupp.le_def.2 (fun v => Nat.zero_le (free v)))
    simp only [OMA.S_arxiv_2603_13105.removalCoeff, h, if_false, h0]
