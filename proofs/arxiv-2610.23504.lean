import OMAStatements.S_arxiv_2610_23504
import Mathlib

open OMA.S_arxiv_2610_23504

namespace OMA.P_arxiv_2610_23504
end OMA.P_arxiv_2610_23504

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23504.main := by
  intro N β α hβ hsum hα0 hα1
  have hS1 : ∀ T : Finset (Fin N), ∑ i ∈ T, β i ≤ 1 := by
    intro T
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun i _ _ => (hβ i).le)
  have hprob : ∀ T : Finset (Fin N), 0 < α ^ T.card * (1 - α) ^ (N - T.card) := fun T =>
    mul_pos (pow_pos hα0 _) (pow_pos (by linarith) _)
  constructor
  · rintro ⟨q, hq, h⟩
    have := h Finset.univ (hprob _) (by rw [hsum]; norm_num)
    rw [hsum, abs_of_pos (by linarith), div_le_iff₀ hα0] at this
    nlinarith
  · intro hα
    let g : Finset (Fin N) → ℝ := fun T =>
      if 0 < ∑ i ∈ T, β i then |∑ i ∈ T, β i - α| / α else 0
    have hg : ∀ T, g T < 1 := by
      intro T
      simp only [g]
      split_ifs with hT
      · rw [div_lt_one hα0, abs_lt]
        constructor <;> linarith [hS1 T]
      · norm_num
    refine ⟨Finset.univ.sup' Finset.univ_nonempty g, ?_, ?_⟩
    · rw [Finset.sup'_lt_iff]
      exact fun T _ => hg T
    · intro T _ hT
      have := Finset.le_sup' g (Finset.mem_univ T)
      simp only [g, if_pos hT] at this
      exact this
