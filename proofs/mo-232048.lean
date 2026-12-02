import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : y ^ 3 = PowerSeries.X ^ 2 := (sub_eq_zero.mp hy).symm
  have ho := congrArg PowerSeries.order h
  rw [PowerSeries.order_pow, PowerSeries.order_X_pow] at ho
  rcases eq_or_ne y.order ⊤ with htop | hne
  · rw [htop] at ho
    simp at ho
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk, nsmul_eq_mul] at ho
    have h3 : 3 * k = 2 := by exact_mod_cast ho
    omega
