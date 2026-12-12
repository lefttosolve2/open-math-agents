import OMAStatements.S_mse_1542692
import Mathlib

open OMA.S_mse_1542692

theorem OMA.part1542692 (n : ℕ) : ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold area
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  refine ⟨OMA.part1542692, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold area; positivity)]
  have ht := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1)).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [sub_zero] at ht
  exact ht.congr (fun n => (OMA.part1542692 n).symm)
