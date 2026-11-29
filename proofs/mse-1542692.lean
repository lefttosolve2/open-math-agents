import OMAStatements.S_mse_1542692
import Mathlib

open OMA.S_mse_1542692

private lemma area_telescope (i : ℕ) :
    area i = 1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2) := by
  unfold area
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma partial_sums (n : ℕ) :
    ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, area_telescope]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  constructor
  · exact partial_sums
  · apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by
        unfold area
        positivity) 1).2
    simp_rw [partial_sums]
    convert (tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) using 1 <;> norm_num
