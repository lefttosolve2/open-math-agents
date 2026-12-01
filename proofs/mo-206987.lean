import OMAStatements.S_mo_206987

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score hg hgs h1 K hK hb
  have i1 : ∫ ω, (θhat ω - θ) * score ω ∂μ ≤ ∫ ω, K * |θhat ω - θ| ∂μ := by
    apply MeasureTheory.integral_mono_ae hgs (hg.abs.const_mul K)
    filter_upwards [hb] with ω hω
    calc (θhat ω - θ) * score ω ≤ |(θhat ω - θ) * score ω| := le_abs_self _
      _ = |θhat ω - θ| * |score ω| := abs_mul _ _
      _ ≤ |θhat ω - θ| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
      _ = K * |θhat ω - θ| := mul_comm _ _
  rw [h1, MeasureTheory.integral_const_mul] at i1
  rw [div_le_iff₀ hK]
  linarith
