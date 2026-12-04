import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.mp hy).symm
  have ho := congrArg PowerSeries.order h
  rw [PowerSeries.order_pow, PowerSeries.order_X_pow] at ho
  cases hk : y.order with
  | top =>
    rw [hk] at ho
    simp at ho
  | coe k =>
    rw [hk] at ho
    simp only [nsmul_eq_mul] at ho
    norm_cast at ho
    omega
