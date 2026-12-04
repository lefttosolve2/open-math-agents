import OMAStatements.S_mo_232048
import Mathlib

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h2 := congrArg PowerSeries.order h
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow] at h2
  cases hy' : y.order with
  | top => rw [hy'] at h2; simp at h2
  | coe m =>
    rw [hy'] at h2
    simp only [nsmul_eq_mul] at h2
    norm_cast at h2
    omega
