import OMAStatements.S_mse_427410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_427410.main := by
  have ht := Real.tendsto_one_add_div_pow_exp (-2)
  have hg : Filter.Tendsto (fun n : ℕ => (1 + (-2) / ((n : ℝ) + 1)) ^ (n + 1)) Filter.atTop (nhds (Real.exp (-2))) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hn1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => 1 + (-2) / ((n : ℝ) + 1)) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds (x := (-2 : ℝ))).div_atTop hn1)
  have hprod := (hg.pow 2).mul (h1.pow 2)
  rw [show Real.exp (-2) ^ 2 * (1 + 0) ^ 2 = Real.exp (-4) by
    rw [add_zero, one_pow, mul_one, ← Real.exp_nat_mul]
    norm_num] at hprod
  refine Filter.Tendsto.congr (fun n => ?_) hprod
  beta_reduce
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have e : 1 + (-2) / ((n : ℝ) + 1) = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    first
    | (field_simp; ring)
    | (field_simp; done)
  rw [e, ← pow_mul, ← pow_add]
  congr 1
  ring
