import OMAStatements.S_mse_3116417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3116417.main := by
  intro h
  have hm : Monotone (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    show ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1)
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hd : Filter.Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1) - ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => ?_)
    rw [Finset.sum_range_succ]
    ring
  obtain ⟨L, hL⟩ := h _ hm hd
  exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop L hL
