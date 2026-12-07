import OMAStatements.S_mse_4370323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4370323.main := by
  rintro ⟨L, hL⟩
  have hb : Filter.Tendsto (fun n : ℕ => (3 * (n : ℝ) + 2) / ((n : ℝ) + 1)) Filter.atTop (nhds 3) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.const_sub 3
    rw [sub_zero] at this
    refine this.congr (fun n => ?_)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have h3 : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hE : Filter.Tendsto (fun n : ℕ => (3 * ((2 * n : ℕ) : ℝ) + 2) / (((2 * n : ℕ) : ℝ) + 1)) Filter.atTop (nhds L) := by
    refine (hL.comp h2).congr (fun n => ?_)
    simp [Function.comp, pow_mul]
  have hO : Filter.Tendsto (fun n : ℕ => -((3 * ((2 * n + 1 : ℕ) : ℝ) + 2) / (((2 * n + 1 : ℕ) : ℝ) + 1))) Filter.atTop (nhds L) := by
    refine (hL.comp h3).congr (fun n => ?_)
    simp [Function.comp, pow_succ, pow_mul]
  have l1 : L = 3 := tendsto_nhds_unique hE (hb.comp h2)
  have l2 : L = -3 := tendsto_nhds_unique hO (hb.comp h3).neg
  linarith
