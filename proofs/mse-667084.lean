import OMAStatements.S_mse_667084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_667084.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      simpa using h.abs
    · intro h
      exact squeeze_zero_norm (fun n => le_of_eq (Real.norm_eq_abs (x n))) h
  · intro x L h
    exact h.abs
  · intro h
    have h1 := h (fun n => (-1 : ℝ) ^ n) 1 (by
      have hc : ∀ n : ℕ, (1 : ℝ) = |(-1 : ℝ) ^ n| := fun n => by
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [abs_one]
      exact Filter.Tendsto.congr hc tendsto_const_nhds)
    have hφ : StrictMono (fun n : ℕ => 2 * n + 1) := fun a b hab => show 2 * a + 1 < 2 * b + 1 by omega
    have h2 : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1)) Filter.atTop (nhds 1) :=
      h1.comp hφ.tendsto_atTop
    have h3 : (fun n : ℕ => (-1 : ℝ) ^ (2 * n + 1)) = fun _ => -1 := by
      funext n
      rw [pow_succ, pow_mul]
      norm_num
    rw [h3] at h2
    have := tendsto_nhds_unique h2 tendsto_const_nhds
    norm_num at this
