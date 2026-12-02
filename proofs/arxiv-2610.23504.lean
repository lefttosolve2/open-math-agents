import OMAStatements.S_arxiv_2610_23504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23504.main := by
  intro N β α hβ hsum h0 h1
  constructor
  · rintro ⟨q, hq, hT⟩
    have h := hT Finset.univ (by positivity) (by rw [hsum]; norm_num)
    rw [hsum, abs_of_pos (by linarith)] at h
    have h2 : (1 - α) / α < 1 := lt_of_le_of_lt h hq
    rw [div_lt_one h0] at h2
    linarith
  · intro hα
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hsum
      simp at hsum
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ β hne
    refine ⟨max (1 - α) (α - β j) / α, ?_, ?_⟩
    · rw [div_lt_one h0, max_lt_iff]
      constructor <;> linarith [hβ j]
    · intro T _ hS
      have hTne : T.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h] at hS
        simp at hS
      obtain ⟨i, hi⟩ := hTne
      have hlo : β j ≤ ∑ k ∈ T, β k :=
        le_trans (hj i (Finset.mem_univ _)) (Finset.single_le_sum (fun k _ => (hβ k).le) hi)
      have hhi : ∑ k ∈ T, β k ≤ ∑ k, β k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun k _ _ => (hβ k).le)
      rw [hsum] at hhi
      apply div_le_div_of_nonneg_right _ h0.le
      rw [abs_le]
      constructor
      · have := le_max_right (1 - α) (α - β j)
        linarith
      · have := le_max_left (1 - α) (α - β j)
        linarith
