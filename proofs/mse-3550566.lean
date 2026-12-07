import OMAStatements.S_mse_3550566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3550566.main := by
  intro a b α r hr ha hb
  have hg : Filter.Tendsto (fun n : ℕ => r / 2 ^ n) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r
    rw [mul_zero] at h0
    refine h0.congr (fun n => ?_)
    rw [one_div_pow, mul_one_div]
  have hd : Filter.Tendsto (fun n => b n - a n) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) hg
  have hs := ha.add hd
  rw [add_zero] at hs
  refine hs.congr (fun n => ?_)
  ring
