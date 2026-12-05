import OMAStatements.S_arxiv_2404_06333

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333.main := by
  intro Δ k a hΔ ι C
  have hpow : Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ) = 1 := by
    rw [mul_assoc, ← zpow_add₀ hΔ, show (-16 : ℤ) + 15 = -1 by norm_num, zpow_neg_one,
      mul_inv_cancel₀ hΔ]
  have e : C (1 / 2) * Δ * C (k : ℚ) * Δ ^ (-16 : ℤ) *
      ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) * C 8 * Δ ^ (15 : ℤ) =
      ι (PowerSeries.C (1 / 2) * PowerSeries.C (k : ℚ) * PowerSeries.C 8 *
        (PowerSeries.C (1 / 12) + PowerSeries.X * a)) := by
    simp only [C, RingHom.coe_comp, Function.comp_apply, map_mul]
    calc _ = ι (PowerSeries.C (1 / 2)) * ι (PowerSeries.C (k : ℚ)) * ι (PowerSeries.C 8) *
          ι (PowerSeries.C (1 / 12) + PowerSeries.X * a) *
          (Δ * Δ ^ (-16 : ℤ) * Δ ^ (15 : ℤ)) := by ring
      _ = _ := by rw [hpow, mul_one]
  rw [e]
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
  simp
  ring
