import OMAStatements.S_mo_306887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by

  intro m a l g hl hg R
  have hS : 0 ≤ ∑ i, a i ^ 2 / l i :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hl i).le)
  have hR : 1 / g ≤ R := by
    show 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g
    linarith
  have hg' : 0 < 1 / g := by positivity
  have hRpos : 0 < R := lt_of_lt_of_le hg' hR
  refine ⟨one_div_pos.mpr hRpos, ?_⟩
  rw [div_le_iff₀ hRpos]
  calc (1:ℝ) = g * (1 / g) := by field_simp
    _ ≤ g * R := by gcongr
