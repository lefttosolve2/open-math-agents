import OMAReductions.R_UnionClosed_union_closed_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R2_H2_R1.H1 := by
  intro _ A _ u e _ n
  obtain ⟨M, ⟨a, b⟩, f⟩ := exists_minimal_of_wellFoundedLT _ e
  obtain ⟨i, c⟩ := nonempty_of_ne_empty b
  use i
  cancel_denoms
  norm_cast
  rw [← card_filter_add_card_filter_not (s := A) (i ∈ ·), two_mul, add_le_add_iff_left]
  exact card_le_card_of_injOn (· ∪ M)
    (fun Y h => by simp at h; simp [c, u Y h.1 M a])
    ((disjoint_injOn_union_left M).mono fun Y h => by
      simp at h
      exact disjoint_iff.2 (not_not.1 fun d =>
        h.2 (mem_inter.1 (f ⟨n M a Y h.1, d⟩ inter_subset_left c)).2))
