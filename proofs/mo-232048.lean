import OMAStatements.S_mo_232048
import Mathlib

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have he : (X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have ho := congrArg order he
  rw [order_X_pow, order_pow] at ho
  cases h : order y with
  | top => simp [h, succ_nsmul] at ho
  | coe k =>
    rw [h] at ho
    have hh : (3 : ℕ) • (k : ℕ∞) = ((3 * k : ℕ) : ℕ∞) := by
      rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul]
      rw [← Nat.cast_add, ← Nat.cast_add]
      congr 1
      omega
    rw [hh] at ho
    have hnat := ENat.natCast_inj.mp ho
    omega
