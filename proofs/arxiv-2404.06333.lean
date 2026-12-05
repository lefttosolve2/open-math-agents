import OMAStatements.S_arxiv_2404_06333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have h1 : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [← zpow_one_add₀ hΔ, ← zpow_add₀ hΔ]
    norm_num
  have hC : ∀ c : ℚ, C c = ι (PowerSeries.C c) := fun c => rfl
  have h2 : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ)
      = ι (PowerSeries.C ((1 / 2) * (k : ℚ) * 8) *
          (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
    have h3 : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
        ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ)
        = (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) *
          (C (1 / 2) * C (k : ℚ) * C 8 *
            ι (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
      ring
    rw [h3, h1, one_mul, hC, hC, hC, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  rw [h2]
  have h4 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (PowerSeries.C ((1 / 2) * (k : ℚ) * 8) *
      (PowerSeries.C (1 / 12) + PowerSeries.X * a)) 0
  rw [Nat.cast_zero] at h4
  rw [show ι = HahnSeries.ofPowerSeries ℤ ℚ from rfl, h4,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [map_mul, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
    zero_mul, add_zero]
  ring
