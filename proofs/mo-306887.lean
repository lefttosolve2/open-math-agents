import OMAStatements.S_mo_306887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  show 0 < 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ∧ 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ≤ g
  have hS : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hl i)))
  have hg' : 0 < 1 / g := one_div_pos.mpr hg
  have hR : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  refine ⟨one_div_pos.mpr hR, ?_⟩
  have h1 : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  calc 1 / ((∑ i, a i ^ 2 / l i) + 1 / g) ≤ 1 / (1 / g) := one_div_le_one_div_of_le hg' h1
    _ = g := one_div_one_div g
