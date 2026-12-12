import OMAStatements.S_mse_2854691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2854691.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have hs : ∀ N : ℕ, 1 - 1 / (Nat.factorial (N + 1) : ℝ) = ∑ i ∈ Finset.range N, 1 / ((Nat.factorial i : ℝ) * ((i : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num [Nat.factorial]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
      push_cast
      have h1 : (Nat.factorial N : ℝ) ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h4 : (N : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
  refine Filter.Tendsto.congr hs ?_
  have h0 : Filter.Tendsto (fun N : ℕ => 1 / (Nat.factorial (N + 1) : ℝ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun N => by positivity) (fun N => ?_)
    have h : (N : ℝ) + 1 ≤ (Nat.factorial (N + 1) : ℝ) := by
      exact_mod_cast Nat.self_le_factorial (N + 1)
    exact one_div_le_one_div_of_le (by positivity) h
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rwa [sub_zero] at this
