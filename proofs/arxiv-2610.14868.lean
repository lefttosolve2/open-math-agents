import OMAStatements.S_arxiv_2610_14868
import Mathlib

/-!
arXiv 2610.14868, proof of Proposition 4.1: the vectors q n = 2^n e_n.
The weighted sum of a single is 2^(-n) * 2^n = 1, coordinates are 0 or 2^n,
and 2^n is unbounded.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14868.main := by
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold OMA.S_arxiv_2610_14868.q
    rw [Finsupp.sum_single_index (by simp)]
    exact inv_mul_cancel₀ (by positivity)
  · simp [OMA.S_arxiv_2610_14868.q]
  · intro i
    unfold OMA.S_arxiv_2610_14868.q
    rw [Finsupp.single_apply]
    split_ifs
    · positivity
    · exact le_rfl
  · intro R
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
    exact ⟨n, by simpa [OMA.S_arxiv_2610_14868.q] using hn⟩
