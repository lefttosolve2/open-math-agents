import OMAStatements.S_arxiv_2310_06742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742.main := by
  intro X M Y A _ _ _ _ π Q W d _ _ _ _ _
  set h : Y → A → ℝ := fun y a => ∑ x, d x a * W (Q x) y * π x with hh
  refine ⟨?_, ?_⟩
  · have : ∀ y, ∃ a, Finset.univ.inf' Finset.univ_nonempty (h y) = h y a := by
      intro y
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (h y)
      exact ⟨a, ha⟩
    choose g hg using this
    refine ⟨g, ?_⟩
    simp only
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hg y]
  · rintro _ ⟨g, rfl⟩
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact Finset.inf'_le (h y) (Finset.mem_univ (g y))
