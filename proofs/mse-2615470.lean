import OMAStatements.S_mse_2615470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2615470.main := by
  have hnn : ∀ n : ℕ, 0 ≤ 1 / Real.sqrt ((n : ℝ) + 2) - 1 / Real.sqrt ((n : ℝ) + 3) := fun n => by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hs : ∀ N : ℕ, 1 / Real.sqrt 2 - 1 / Real.sqrt ((N : ℝ) + 2) = ∑ i ∈ Finset.range N, (1 / Real.sqrt ((i : ℝ) + 2) - 1 / Real.sqrt ((i : ℝ) + 3)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast
      rw [show (N : ℝ) + 1 + 2 = N + 3 by ring]
      ring
  have h0 : Filter.Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)))
    refine h.congr (fun N => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, one_div]
  refine Filter.Tendsto.congr hs ?_
  rw [show nhds (1 / Real.sqrt 2) = nhds (1 / Real.sqrt 2 - 0) by rw [sub_zero]]
  exact tendsto_const_nhds.sub h0
