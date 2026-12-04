import OMAStatements.S_mo_232048
import Mathlib

-- Compare orders: order (X^2) = 2 while order (y^3) = 3 * order y, and 2 is not a
-- multiple of 3 (nor infinite).

theorem OMA.solution : type_of% @OMA.S_mo_232048.main := by
  rintro ⟨y, hy⟩
  have h : (PowerSeries.X : PowerSeries ℂ) ^ 2 = y ^ 3 := sub_eq_zero.mp hy
  have h2 := congrArg PowerSeries.order h
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow] at h2
  cases ho : y.order with
  | top => rw [ho] at h2; simp at h2
  | coe k =>
    rw [ho] at h2
    have h3 : ((2 : ℕ) : ℕ∞) = ((3 * k : ℕ) : ℕ∞) := by
      rw [h2]; push_cast; simp
    have := ENat.natCast_inj.mp h3
    omega
