import OMAStatements.S_mse_4721061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4721061.main := by
  intro x n
  obtain ⟨t, ht⟩ : ∃ t, t = -x := ⟨_, rfl⟩
  rw [← ht]
  rcases le_or_gt 0 t with h | h
  · rw [Finset.sum_range_succ', pow_zero]
    have hs : 0 ≤ ∑ i ∈ Finset.range (2 * n), t ^ (i + 1) := Finset.sum_nonneg (fun i _ => pow_nonneg h _)
    linarith
  · have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
    have h1 : t ^ (2 * n + 1) < 0 := hodd.pow_neg_iff.mpr h
    have hg := geom_sum_mul t (2 * n + 1)
    nlinarith [hg, h1, h]
