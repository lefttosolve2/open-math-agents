import OMAStatements.S_mse_456465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_456465.main := by
  intro a n ha hn
  have hroot : (a ^ ((n : ℝ)⁻¹)) ^ n = a := Real.rpow_inv_natCast_pow ha.le hn.ne'
  refine ⟨a ^ ((n : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos ha _, hroot⟩, ?_⟩
  rintro y ⟨hy, hyn⟩
  have hz : 0 ≤ a ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg ha.le _
  first
    | exact (pow_left_inj₀ hy.le hz hn.ne').mp (hyn.trans hroot.symm)
    | exact (pow_left_inj hy.le hz hn.ne').mp (hyn.trans hroot.symm)
