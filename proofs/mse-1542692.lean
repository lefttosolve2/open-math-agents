import OMAStatements.S_mse_1542692
import Mathlib

open OMA.S_mse_1542692

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, area]
      push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨hpart, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold area; positivity)]
  simp_rw [hpart]
  have ht : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub ht
