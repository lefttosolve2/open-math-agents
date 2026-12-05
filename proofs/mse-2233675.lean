import OMAStatements.S_mse_2233675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2233675.main := by
  intro f hf hc x
  have hseq : ∀ n : ℕ, f (1 + (x - 1) / 2 ^ n) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [← ih, hf (1 + (x - 1) / 2 ^ (k + 1))]
      congr 1
      field_simp
      ring
  have ht : Filter.Tendsto (fun n : ℕ => 1 + (x - 1) / 2 ^ n) Filter.atTop (nhds 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ => (x - 1) * ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds ((x - 1) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (x - 1)
    have h3 := h2.const_add 1
    rw [mul_zero, add_zero] at h3
    refine h3.congr (fun n => ?_)
    rw [div_pow, one_pow]
    ring
  have hlim := hc.tendsto.comp ht
  have hconst : Filter.Tendsto (fun n : ℕ => f (1 + (x - 1) / 2 ^ n)) Filter.atTop (nhds (f x)) :=
    tendsto_const_nhds.congr (fun n => (hseq n).symm)
  exact tendsto_nhds_unique hconst hlim
