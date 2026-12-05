import OMAStatements.S_arxiv_2603_13105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  classical
  intro V _ r free hr remaining
  unfold OMA.S_arxiv_2603_13105.removalCoeff
  by_cases h0 : remaining = 0
  · subst h0
    have hle : (0 : V →₀ ℕ) ≤ free := by
      intro v
      simp
    have hs : (free - 0).sum (fun _ m => m) = r := by
      rw [tsub_zero, Finsupp.sum_fintype _ _ (fun _ => rfl), hr]
    have hs2 : (free.sum fun _ => id) = r := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), hr]
      rfl
    rw [if_pos hle, if_pos rfl, MvPolynomial.coeff_sum_X_pow_of_fintype, if_pos hs, tsub_zero]
    simp only [Finsupp.multinomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero), hs2]
    simp
  · rw [if_neg h0]
    split_ifs with hle
    · have hne : ¬ ((free - remaining).sum (fun _ m => m) = r) := by
        intro hs
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs
        obtain ⟨v, hv⟩ : ∃ v, remaining v ≠ 0 := by
          by_contra hne
          push_neg at hne
          exact h0 (Finsupp.ext hne)
        have hlt : ∑ v, (free - remaining) v < ∑ v, free v := by
          apply Finset.sum_lt_sum
          · intro i _
            simp [Finsupp.tsub_apply]
          · refine ⟨v, Finset.mem_univ _, ?_⟩
            have := hle v
            simp only [Finsupp.tsub_apply]
            omega
        omega
      rw [MvPolynomial.coeff_sum_X_pow_of_fintype, if_neg hne]
      simp
    · rfl
