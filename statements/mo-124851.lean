import Mathlib

theorem main (c d : ℂ) (a : ℕ → ℂ)
    (h : ∀ n : ℕ, ((n : ℂ) + 1) * a (n + 1) = (c * n + d) * a n) :
    (1 - PowerSeries.C c * PowerSeries.X) * (PowerSeries.derivative ℂ (PowerSeries.mk a))
      = PowerSeries.C d * PowerSeries.mk a := by sorry