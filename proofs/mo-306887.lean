import OMAStatements.S_mo_306887
import Mathlib

open OMA.S_mo_306887


theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg R
  have hS : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hl i).le
  have hR : 1 / g ≤ R := by simp only [R]; linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hR0]
  rw [div_le_iff₀ hg] at hR
  linarith
