import OMAStatements.S_mo_457634
import Mathlib

-- The statement is false: x = (-1, 1, 0, 0, 0, 0, 0, 0) is an integer vector with coordinate
-- sum 0 and squared norm 2, and it has exactly one negative coordinate.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have hmem : (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl ?_, 0, ?_⟩
    · intro i
      refine ⟨(![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ) i, ?_⟩
      fin_cases i <;> simp
    · norm_num [Fin.sum_univ_succ]
  have hsq : ∑ i, (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i ^ 2 ≤ 10 := by
    norm_num [Fin.sum_univ_succ]
  have h1 := h _ hmem hsq
  have hc : (Finset.univ.filter
      (fun i : Fin 8 => (![-1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i < 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp
  rw [hc] at h1
  exact Nat.not_even_one h1
