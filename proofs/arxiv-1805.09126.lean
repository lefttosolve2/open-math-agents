import OMAStatements.S_arxiv_1805_09126

-- Lemma 3.1 and Lemma 4.3 of arXiv:1805.09126. The product rules are algebraic identities after
-- unfolding the stencils. For Lemma 4.3, if c_k ≥ 0 for all k ≠ 0 then every term of the fourth
-- moment sum is nonnegative, so all terms vanish, hence all terms of the second moment sum vanish,
-- contradicting that it equals 2.

open OMA.S_arxiv_1805_09126 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h u v i hh
    simp only [perD, perA]
    field_simp
    ring
  · intro N h u v i hh hN hi
    simp only [bdD, bdA]
    split_ifs <;> field_simp <;> ring
  · intro x j s c hm
    by_contra hcon
    push Not at hcon
    have h4 := hm 4 (le_refl 4)
    have h2 := hm 2 (by norm_num)
    norm_num at h4 h2
    have hnn : ∀ k ∈ s, 0 ≤ c k * (x (j + k) - x j) ^ 4 := by
      intro k hk
      by_cases h0 : k = 0
      · subst h0
        simp
      · exact mul_nonneg (hcon k hk h0) (by positivity)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h4
    have h2z : ∑ k ∈ s, c k * (x (j + k) - x j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rcases mul_eq_zero.mp (hz k hk) with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff (by norm_num)] at h
        rw [h]
        ring
    rw [h2z] at h2
    norm_num at h2
