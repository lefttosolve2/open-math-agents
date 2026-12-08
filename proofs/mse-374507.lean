import OMAStatements.S_mse_374507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_374507.main := by
  intro f hf h
  have key : ∀ x, f x = f 0 := by
    intro x
    have h1 : ∀ n : ℕ, f (x / 2 ^ n) = f x := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [← ih, h (x / 2 ^ (k + 1))]
        congr 1
        rw [pow_succ]
        field_simp
        try ring
    have h2 : Filter.Tendsto (fun n : ℕ => x / 2 ^ n) Filter.atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have h3 := h0.const_mul x
      rw [mul_zero] at h3
      refine h3.congr (fun n => ?_)
      rw [one_div_pow, mul_one_div]
    have h3 : Filter.Tendsto (fun n : ℕ => f (x / 2 ^ n)) Filter.atTop (nhds (f 0)) :=
      (hf.tendsto 0).comp h2
    have h4 : Filter.Tendsto (fun n : ℕ => f (x / 2 ^ n)) Filter.atTop (nhds (f x)) :=
      tendsto_const_nhds.congr (fun n => (h1 n).symm)
    exact tendsto_nhds_unique h4 h3
  intro x y
  rw [key x, key y]
