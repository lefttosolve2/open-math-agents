import OMAStatements.S_arxiv_2404_06333

namespace OMA.P_arxiv_2404_06333

open OMA.S_arxiv_2404_06333

theorem solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ
  dsimp only
  let ι := HahnSeries.ofPowerSeries ℤ ℚ
  let C := ι.comp PowerSeries.C
  have hΔ_pow : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [← zpow_one_add₀ hΔ, ← zpow_add₀ hΔ]
    norm_num
  have hrearr :
      C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
        ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ) =
      (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) *
        (C (1 / 2) * C (k : ℚ) * C 8 * ι (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
    ring
  rw [hrearr, hΔ_pow, one_mul]
  have hprod : C (1 / 2) * C (k : ℚ) * C 8 * ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) =
      ι (PowerSeries.C ((k : ℚ) / 3) + PowerSeries.X * (PowerSeries.C (4 * (k : ℚ)) * a)) := by
    simp only [C, RingHom.comp_apply, ← map_mul]
    congr 1
    rw [mul_add, ← map_mul]
    rw [show (1 / 2 : ℚ) * (k : ℚ) * 8 * (1 / 12) = (k : ℚ) / 3 by ring,
      show (1 / 2 : ℚ) * (k : ℚ) * 8 = 4 * (k : ℚ) by ring]
    ring
  rw [hprod]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
  simp only [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X_mul, add_zero]

end OMA.P_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main :=
  OMA.P_arxiv_2404_06333.solution
