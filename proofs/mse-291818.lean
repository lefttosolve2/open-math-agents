import OMAStatements.S_mse_291818
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_291818.main := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.sqrt (2 - x) + 1) (nhds 1) (nhds (Real.sqrt (2 - 1) + 1)) :=
    ((continuous_const.sub continuous_id).sqrt.add continuous_const).tendsto 1
  have h2 : Filter.Tendsto (fun x : ℝ => Real.sqrt (5 - x) + 2) (nhds 1) (nhds (Real.sqrt (5 - 1) + 2)) :=
    ((continuous_const.sub continuous_id).sqrt.add continuous_const).tendsto 1
  have v1 : Real.sqrt (2 - 1) + 1 = (2 : ℝ) := by norm_num
  have v2 : Real.sqrt (5 - 1) + 2 = (4 : ℝ) := by
    rw [show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [v1] at h1
  rw [v2] at h2
  have h3 := h1.div h2 (by norm_num)
  have e : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  rw [e] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)), self_mem_nhdsWithin] with x hx2 hx1
  have hx2' : x < 2 := hx2
  have hx1' : x ≠ 1 := hx1
  have hA0 := Real.sqrt_nonneg (2 - x)
  have hB0 := Real.sqrt_nonneg (5 - x)
  have hA2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 - x by linarith)
  have hB2 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 - x by linarith)
  show (Real.sqrt (2 - x) + 1) / (Real.sqrt (5 - x) + 2) = (Real.sqrt (5 - x) - 2) / (Real.sqrt (2 - x) - 1)
  generalize Real.sqrt (2 - x) = A at hA0 hA2 ⊢
  generalize Real.sqrt (5 - x) = B at hB0 hB2 ⊢
  have hA1 : A - 1 ≠ 0 := by
    intro h
    apply hx1'
    have hA : A = 1 := by linarith
    rw [hA] at hA2
    linarith
  have hB : B + 2 ≠ 0 := by
    intro h
    linarith
  rw [div_eq_div_iff hB hA1]
  linear_combination hA2 - hB2
