import OMAStatements.S_mse_775310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_775310.main := by
  intro f hf h x
  have step : ∀ y, f y = f (2 / 3 * y) := by
    intro y
    have h1 := h (y / 3)
    rw [show 3 * (y / 3) = y by ring, show 2 * (y / 3) = 2 / 3 * y by ring] at h1
    exact h1.symm
  have hn : ∀ n : ℕ, f x = f ((2 / 3) ^ n * x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ih, step ((2 / 3) ^ k * x)]
      congr 1
      ring
  have h1 : Filter.Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * x) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).mul_const x
    simpa using h2
  have ht : Filter.Tendsto (fun n : ℕ => f ((2 / 3) ^ n * x)) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp h1
  have hc : Filter.Tendsto (fun n : ℕ => f ((2 / 3) ^ n * x)) Filter.atTop (nhds (f x)) :=
    tendsto_const_nhds.congr hn
  exact tendsto_nhds_unique hc ht
