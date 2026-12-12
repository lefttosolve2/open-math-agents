import OMAStatements.S_mse_449510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_449510.main := by
  have hterm : ∀ k : ℕ, ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4) =
      (1 / ((k : ℝ) ^ 2 + k + 1) - 1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1)) / 2 := by
    intro k
    have h1 : (0 : ℝ) < (k : ℝ) ^ 2 + k + 1 := by positivity
    have h2 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1 := by positivity
    have h3 : (0 : ℝ) < 1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4 := by positivity
    field_simp
    ring
  have hpartial : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4) =
      (1 - 1 / ((n : ℝ) ^ 2 + n + 1)) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hterm m]
      push_cast
      ring
  have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4) :=
    fun k => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hfun : (fun n : ℕ => ∑ k ∈ Finset.range n,
      ((k : ℝ) + 1) / (1 + ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 4)) =
      fun n : ℕ => (1 - 1 / ((n : ℝ) ^ 2 + n + 1)) / 2 := funext hpartial
  rw [hfun]
  have hlim : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) ^ 2 + n + 1)) Filter.atTop (nhds 0) := by
    apply tendsto_const_nhds.div_atTop
    apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n
      have := sq_nonneg (n : ℝ)
      linarith
    · exact tendsto_natCast_atTop_atTop
  convert (tendsto_const_nhds.sub hlim).div_const 2 using 2
  norm_num
