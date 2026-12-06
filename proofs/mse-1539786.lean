import OMAStatements.S_mse_1539786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1539786.main := by
  apply Filter.Tendsto.cauchySeq (x := 2)
  have e : ∀ n : ℕ, (1 + 4 * (n : ℝ) ^ 2) / (2 + 2 * (n : ℝ) ^ 2) = 2 - 3 / (2 + 2 * (n : ℝ) ^ 2) := by
    intro n
    have hpos : (2 + 2 * (n : ℝ) ^ 2) ≠ 0 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hpos]
    ring
  have hden : Filter.Tendsto (fun n : ℕ => 2 + 2 * (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hden
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub h
  rw [sub_zero] at h2
  exact h2.congr (fun n => (e n).symm)
