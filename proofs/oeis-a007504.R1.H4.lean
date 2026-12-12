import OMAReductions.R_oeis_a007504_R1
import Mathlib

-- Brown criterion by induction on a bound t: every m up to the sum of the divisors below t
-- is a sum of distinct divisors below t. A new divisor t is at most one more than that sum.

theorem OMA.solution : OMA.R_oeis_a007504_R1.H4 := by
  intro q hq hcond
  refine ⟨hq, fun m _ hmq => ?_⟩
  have key : ∀ t : ℕ, ∀ m : ℕ, m ≤ ∑ e ∈ q.divisors.filter (fun e => e < t), e →
      ∃ D : Finset ℕ, D ⊆ q.divisors.filter (fun e => e < t) ∧ m = ∑ d ∈ D, d := by
    intro t
    induction t with
    | zero =>
      intro m hm
      have h0 : q.divisors.filter (fun e => e < 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro e _
        exact Nat.not_lt_zero e
      rw [h0, Finset.sum_empty] at hm
      exact ⟨∅, Finset.empty_subset _, by rw [Finset.sum_empty]; omega⟩
    | succ t ih =>
      intro m hm
      by_cases ht : t ∈ q.divisors
      · have hfil : q.divisors.filter (fun e => e < t + 1) =
            insert t (q.divisors.filter (fun e => e < t)) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨he, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨he, h⟩
            · exact Or.inl h
          · rintro (h | ⟨he, hlt⟩)
            · subst h
              exact ⟨ht, Nat.lt_succ_self _⟩
            · exact ⟨he, Nat.lt_succ_of_lt hlt⟩
        have hnot : t ∉ q.divisors.filter (fun e => e < t) := by simp
        rw [hfil, Finset.sum_insert hnot] at hm
        have hc := hcond t ht
        by_cases hsmall : m ≤ ∑ e ∈ q.divisors.filter (fun e => e < t), e
        · obtain ⟨D, hD, hsum⟩ := ih m hsmall
          exact ⟨D, hD.trans (by rw [hfil]; exact Finset.subset_insert _ _), hsum⟩
        · obtain ⟨D, hD, hsum⟩ := ih (m - t) (by omega)
          refine ⟨insert t D, ?_, ?_⟩
          · rw [hfil]
            exact Finset.insert_subset_insert _ hD
          · rw [Finset.sum_insert (fun h => hnot (hD h)), ← hsum]
            omega
      · have hfil : q.divisors.filter (fun e => e < t + 1) =
            q.divisors.filter (fun e => e < t) := by
          ext e
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨he, hlt⟩
            refine ⟨he, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact h
            · exact absurd (h ▸ he) ht
          · rintro ⟨he, hlt⟩
            exact ⟨he, Nat.lt_succ_of_lt hlt⟩
        rw [hfil] at hm ⊢
        exact ih m hm
  have hall : q.divisors.filter (fun e => e < q + 1) = q.divisors := by
    apply Finset.filter_true_of_mem
    intro e he
    exact Nat.lt_succ_of_le (Nat.divisor_le he)
  have hq_le : q ≤ ∑ e ∈ q.divisors, e :=
    Finset.single_le_sum (f := fun e => e) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self q hq.ne')
  obtain ⟨D, hD, hsum⟩ := key (q + 1) m (by rw [hall]; exact hmq.trans hq_le)
  exact ⟨D, by rw [hall] at hD; exact hD, hsum⟩
