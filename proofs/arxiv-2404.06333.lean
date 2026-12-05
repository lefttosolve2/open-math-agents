import OMAStatements.S_arxiv_2404_06333
import Mathlib

/-!
The powers of Δ cancel (1 - 16 + 15 = 0), and the remaining product is the image of a power
series whose constant coefficient is 1/2 * k * 8 * (1/12) = k / 3.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have hexp : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = Δ ^ ((1 : ℤ) + (-16) + 15) := by
    rw [zpow_add₀ hΔ, zpow_add₀ hΔ, zpow_one]
  have hpow : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [hexp, show (1 : ℤ) + (-16) + 15 = 0 by norm_num, zpow_zero]
  have key : ∀ u v : LaurentSeries ℚ,
      C (1 / 2) * Δ * C (k : ℚ) * u * ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * v
        = (Δ * u * v) * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (1 / 2) *
          PowerSeries.C (k : ℚ) * PowerSeries.C 8 * (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
    intro u v
    simp only [C, ι, RingHom.comp_apply, map_mul]
    ring
  rw [key, hpow, one_mul]
  have hc := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := ℚ) (PowerSeries.C (1 / 2) *
    PowerSeries.C (k : ℚ) * PowerSeries.C 8 * (PowerSeries.C (1 / 12) + PowerSeries.X * a)) 0
  rw [Nat.cast_zero] at hc
  rw [hc]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_add,
    PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]
  ring
