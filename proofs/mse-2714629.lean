import OMAStatements.S_mse_2714629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2714629.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have hs : ∀ N : ℕ, 1 / 4 - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) = ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast
      have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h3 : (0 : ℝ) < (N : ℝ) + 3 := by positivity
      rw [show (N : ℝ) + 1 + 1 = N + 2 by ring, show (N : ℝ) + 1 + 2 = N + 3 by ring]
      first | (field_simp; ring) | field_simp
  refine Filter.Tendsto.congr hs ?_
  have h0 : Filter.Tendsto (fun N : ℕ => 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun N => by positivity) (fun N => ?_)
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub h0
  rwa [sub_zero] at this
