import OMAStatements.S_mo_457634
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

-- Problem: Efficient decoding of the E8/Leech lattice (MathOverflow 457634)
-- Credit: @yhay81
-- The root v = (-1, 1, 0, 0, 0, 0, 0, 0) lies in E8, has squared norm 2 ≤ 10 and exactly one
-- negative coordinate.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  let v : Fin 8 → ℝ := ![-1, 1, 0, 0, 0, 0, 0, 0]
  have hv : v ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl fun i => ?_, 0, ?_⟩
    · fin_cases i
      · exact ⟨-1, by simp [v]⟩
      · exact ⟨1, by simp [v]⟩
      all_goals exact ⟨0, by simp [v]⟩
    · simp [v, Fin.sum_univ_eight]
  have hn : ∑ i, v i ^ 2 ≤ 10 := by
    simp [v, Fin.sum_univ_eight]; norm_num
  have hf : (Finset.univ.filter (fun i => v i < 0)) = {0} := by
    ext i; fin_cases i <;> simp [v]
  have := h v hv hn
  rw [hf, Finset.card_singleton] at this
  exact Nat.not_even_one this
