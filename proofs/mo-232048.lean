import OMAStatements.S_mo_232048
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.1 hy).symm
  have ho := congrArg PowerSeries.order h
  rw [PowerSeries.order_pow, PowerSeries.order_X_pow] at ho
  cases hy' : PowerSeries.order y with
  | top => rw [hy'] at ho; simp at ho
  | coe k =>
    rw [hy'] at ho
    have : ((3 * k : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
      rw [← ho]; push_cast; rfl
    have h2 : 3 * k = 2 := by exact_mod_cast this
    omega
