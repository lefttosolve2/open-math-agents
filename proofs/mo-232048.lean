import OMAStatements.S_mo_232048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h1 : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.1 hy
  have h2 := congrArg PowerSeries.order h1
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow] at h2
  cases ho : y.order with
  | top =>
    rw [ho] at h2
    simp at h2
  | coe n =>
    rw [ho] at h2
    have h3 : ((2 : ℕ) : ℕ∞) = ((3 * n : ℕ) : ℕ∞) := by
      rw [h2]
      push_cast
      rfl
    have h4 : 2 = 3 * n := by exact_mod_cast h3
    omega
