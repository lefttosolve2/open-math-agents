import OMAStatements.S_mse_288802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_288802.main := by
  have hu : Filter.Tendsto (fun i : ℕ => Real.cos (1 / ((i : ℝ) + 1))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.cos_zero] at h
    exact h
  have e : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Real.cos (1 / (k : ℝ)) =
      ∑ i ∈ Finset.range n, Real.cos (1 / ((i : ℝ) + 1)) := by
    intro n
    induction n with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num)]
      simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Nat.cast_succ]
  refine hu.cesaro.congr (fun n => ?_)
  rw [e n]
  simp only [one_div]
