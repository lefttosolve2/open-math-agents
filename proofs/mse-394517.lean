import OMAStatements.S_mse_394517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_394517.main := by
  have hs : Filter.Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hlo : Filter.Tendsto (fun x : ℝ => 1 - (Real.sqrt x)⁻¹) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hs
    rw [sub_zero] at h
    exact h
  have hhi : Filter.Tendsto (fun x : ℝ => 1 + (Real.sqrt x)⁻¹) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hs
    rw [add_zero] at h
    exact h
  have key : ∀ x : ℝ, 4 ≤ x →
      1 - (Real.sqrt x)⁻¹ ≤ Real.sqrt (x + Real.sqrt x) - Real.sqrt (x - Real.sqrt x) ∧
      Real.sqrt (x + Real.sqrt x) - Real.sqrt (x - Real.sqrt x) ≤ 1 + (Real.sqrt x)⁻¹ := by
    intro x hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    have hs2 : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
    set s := Real.sqrt x with hsdef
    have hst : s * s⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have ht0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
    have ht : s⁻¹ ≤ 1 / 2 := by nlinarith
    have htt : s⁻¹ * s⁻¹ ≤ s⁻¹ * (1 / 2) := mul_le_mul_of_nonneg_left ht ht0.le
    have hA : s + 1 / 2 - s⁻¹ ≤ Real.sqrt (x + s) :=
      (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
    have hA' : Real.sqrt (x + s) ≤ s + 1 / 2 :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hB : Real.sqrt (x - s) ≤ s - 1 / 2 :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hB' : s - 1 / 2 - s⁻¹ ≤ Real.sqrt (x - s) :=
      (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
    constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with x hx
    exact (key x hx).1
  · filter_upwards [Filter.eventually_ge_atTop 4] with x hx
    exact (key x hx).2
