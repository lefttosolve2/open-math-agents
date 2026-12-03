import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have hx : (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl ?_, 0, ?_⟩
    · intro i
      fin_cases i
      exacts [⟨-1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩,
        ⟨0, by simp⟩, ⟨0, by simp⟩]
    · simp [Fin.sum_univ_succ]
  have hn : ∑ i, (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i ^ 2 ≤ 10 := by
    simp [Fin.sum_univ_succ]; norm_num
  have hc : Finset.univ.filter (fun i => (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i < 0) = {0} := by
    ext i; fin_cases i <;> simp
  have := h _ hx hn
  rw [hc] at this
  simp at this
