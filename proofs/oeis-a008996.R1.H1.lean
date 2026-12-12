import OMAReductions.R_oeis_a008996_R1

open scoped Classical

namespace A008996Ranks

/-- At a strict record, the earlier record times correspond bijectively
to the smaller record values. No infinitude assumption is needed. -/
theorem rank_transport (g : ℕ → ℕ) (R : ℕ → Prop) [DecidablePred R]
    (rise : ∀ i, R i → ∀ j < i, g j < g i) (i : ℕ) (hi : R i) :
    Nat.count (fun v => ∃ j, R j ∧ g j = v) (g i) = Nat.count R i := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hlt, hr⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (rise i hi j (Finset.mem_range.mp hlt)), j, hr, rfl⟩
  · intro j hj k hk heq
    rcases lt_trichotomy j k with h | h | h
    · exact ((rise k (Finset.mem_filter.mp hk).2 j h).ne heq).elim
    · exact h
    · exact ((rise j (Finset.mem_filter.mp hj).2 k h).ne heq.symm).elim
  · intro v hv
    obtain ⟨hlt, j, hj, rfl⟩ := Finset.mem_filter.mp hv
    have hji : j < i := by
      rcases lt_trichotomy j i with h | h | h
      · exact h
      · subst j
        exact (lt_irrefl _ (Finset.mem_range.mp hlt)).elim
      · exact (not_lt_of_ge (rise j hj i h).le (Finset.mem_range.mp hlt)).elim
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hj⟩, rfl⟩

end A008996Ranks

open OMA.S_oeis_a008996

theorem OMA.solution : OMA.R_oeis_a008996_R1.H1 := by
  intro i hi
  exact A008996Ranks.rank_transport gap IsRecord (fun _ h => h) i hi
