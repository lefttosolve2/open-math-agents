import OMAStatements.S_arxiv_2404_06333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ
  simp only
  have hD : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [mul_assoc, ← zpow_add₀ hΔ]
    norm_num
    exact mul_inv_cancel₀ hΔ
  simp only [RingHom.comp_apply]
  have heq : HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (1 / 2)) * Δ *
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (k : ℚ)) * Δ ^ (-16 : ℤ) *
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (1 / 12) + PowerSeries.X * a) *
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C 8) * Δ ^ (15 : ℤ)
      = HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) *
          PowerSeries.C 8 * (PowerSeries.C (1 / 12) + PowerSeries.X * a)) *
        (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by
    simp only [map_mul]
    ring
  rw [heq, hD, mul_one, show (0 : ℤ) = ((0 : ℕ) : ℤ) by simp, HahnSeries.ofPowerSeries_apply_coeff]
  simp
  ring
