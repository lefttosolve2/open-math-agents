import OMAStatements.S_arxiv_2603_13105
import Mathlib
open OMA.S_arxiv_2603_13105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  intro V _ r free hr remaining
  classical
  unfold removalCoeff
  by_cases hle : remaining ≤ free
  · rw [if_pos hle, MvPolynomial.coeff_sum_X_pow_of_fintype]
    by_cases h0 : remaining = 0
    · subst h0
      rw [if_pos rfl, tsub_zero, if_pos (by rw [Finsupp.sum_fintype _ _ (by simp)]; exact hr.symm),
        Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      rw [Nat.multinomial, ← hr]
      exact Nat.cast_id _
    · have hne : ¬ ((free - remaining).sum fun _ m => m) = r := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_tsub, Pi.sub_apply]
        have hle' : ∀ v, remaining v ≤ free v := fun v => hle v
        rw [Finset.sum_tsub_distrib _ (fun v _ => hle' v)]
        have hpos : 0 < ∑ v, remaining v := by
          obtain ⟨v, hv⟩ : ∃ v, remaining v ≠ 0 := by
            by_contra hc; push Not at hc; exact h0 (Finsupp.ext hc)
          exact lt_of_lt_of_le (Nat.pos_of_ne_zero hv)
            (Finset.single_le_sum (f := fun v => remaining v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
        have hsum : ∑ v, remaining v ≤ ∑ v, free v := Finset.sum_le_sum (fun v _ => hle' v)
        omega
      rw [if_neg h0, if_neg hne]
      rfl
  · rw [if_neg hle]
    have : remaining ≠ 0 := by rintro rfl; exact hle zero_le
    rw [if_neg this]
