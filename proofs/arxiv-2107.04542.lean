import OMAStatements.S_arxiv_2107_04542
import Mathlib


theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542.main := by
  intro Ω _ p q hp hq hp1 hq1
  classical
  set d : Ω → ℝ := fun ω => p ω - q ω with hd
  have hsum : ∑ ω, d ω = 0 := by simp [hd, Finset.sum_sub_distrib, hp1, hq1]
  set P := ∑ ω, max (d ω) 0 with hP
  set N := ∑ ω, max (-d ω) 0 with hN
  have e1 : P - N = 0 := by
    have : ∑ ω, (max (d ω) 0 - max (-d ω) 0) = ∑ ω, d ω := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rcases le_total 0 (d ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [hP, hN, ← Finset.sum_sub_distrib, this, hsum]
  have e2 : P + N = ∑ ω, |p ω - q ω| := by
    rw [hP, hN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    show max (d ω) 0 + max (-d ω) 0 = |d ω|
    rcases le_total 0 (d ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hPval : P = (∑ ω, |p ω - q ω|) / 2 := by linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun ω _ => le_max_right _ _
  have hE : ∀ E : Finset Ω, (∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω = ∑ ω ∈ E, d ω := by
    intro E; simp [hd, Finset.sum_sub_distrib]
  rw [← hPval]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨Finset.univ.filter (fun ω => 0 ≤ d ω), ?_⟩
    simp only
    rw [hE, Finset.sum_filter, abs_of_nonneg]
    · rw [hP]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · exact (max_eq_left h).symm
      · exact (max_eq_right (by linarith)).symm
    · exact Finset.sum_nonneg fun ω _ => by split_ifs with h <;> linarith
  · rintro x ⟨E, rfl⟩
    simp only
    rw [hE, abs_le]
    constructor
    · have : ∑ ω ∈ E, -d ω ≤ N := by
        calc ∑ ω ∈ E, -d ω ≤ ∑ ω ∈ E, max (-d ω) 0 :=
              Finset.sum_le_sum fun ω _ => le_max_left _ _
          _ ≤ N := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun ω _ _ => le_max_right _ _
      rw [Finset.sum_neg_distrib] at this
      linarith
    · calc ∑ ω ∈ E, d ω ≤ ∑ ω ∈ E, max (d ω) 0 :=
              Finset.sum_le_sum fun ω _ => le_max_left _ _
          _ ≤ P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun ω _ _ => le_max_right _ _
