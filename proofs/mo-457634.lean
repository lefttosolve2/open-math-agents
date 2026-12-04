import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have hx : (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl ?_, 0, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨-1, by simp⟩
      · exact ⟨1, by simp⟩
      all_goals exact ⟨0, by simp⟩
    · simp [Fin.sum_univ_eight]
  have h2 := h _ hx (by simp [Fin.sum_univ_eight]; norm_num)
  have h5 : Even (1 : ℕ) := by
    convert h2 using 1
    symm
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp
  exact absurd h5 (by decide)
