import OMAStatements.S_mo_479292

/-!
# Disproof for MathOverflow 479292

We refute `OMA.S_mo_479292.main` using the counterexample noted by Christian Remling: for any
`α ∈ (0, 1]`, the singleton `E = {0} ⊂ ℝ/ℤ` is closed and directionally `α`-porous (taking
`ε₀ = min (1 / 4) ((1 / 2) ^ α⁻¹)` and the open-avoiding arc `[ε, ε + ε ^ α] ⊂ (0, 1)` for
`0 < ε < ε₀`), while the Dirac probability measure `μ = Measure.dirac 0` is supported on `E` and
has constant Fourier coefficients `μ̂(n) = 1`, contradicting `‖μ̂(n)‖ ≤ C * φ n → 0`.
-/

open MeasureTheory Filter Topology

/-- Disproof of `OMA.S_mo_479292.main`: for every `α ∈ (0, 1]`, the Dirac measure at `0` on
`ℝ/ℤ` is supported on the closed `α`-porous singleton `{0}` yet has non-decaying Fourier
coefficients `|μ̂(n)| = 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα_pos, _, φ, _, hφ_tend, hbound⟩
  let E : Set UnitAddCircle := {0}
  have hE_closed : IsClosed E := isClosed_singleton
  have hE_porous : OMA.S_mo_479292.DirPorous α E := by
    let ε₀ : ℝ := min (1 / 4 : ℝ) ((1 / 2 : ℝ) ^ α⁻¹)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨ε₀, hε₀_pos, fun θ hθ ε hε hε₀ => ?_⟩
    rw [Set.mem_singleton_iff] at hθ
    subst hθ
    have hε_quarter : ε < 1 / 4 := lt_of_lt_of_le hε₀ (min_le_left _ _)
    have hε_rpow : ε < (1 / 2 : ℝ) ^ α⁻¹ := lt_of_lt_of_le hε₀ (min_le_right _ _)
    have hεα_lt : ε ^ α < 1 / 2 := by
      have h1 : ε ^ α < ((1 / 2 : ℝ) ^ α⁻¹) ^ α := Real.rpow_lt_rpow hε.le hε_rpow hα_pos
      rwa [Real.rpow_inv_rpow (by norm_num) hα_pos.ne'] at h1
    have hεα_nonneg : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le α
    refine ⟨ε, ε + ε ^ α, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Set.disjoint_singleton_right]
      rintro ⟨t, ⟨ht1, ht2⟩, ht0⟩
      rw [AddCircle.coe_eq_zero_iff] at ht0
      obtain ⟨k, hk⟩ := ht0
      have hk1 : (0 : ℝ) < (k : ℝ) := by
        have hsmul : (k : ℝ) * 1 = t := by simpa [zsmul_eq_mul] using hk
        linarith
      have hk2 : (k : ℝ) < 1 := by
        have hsmul : (k : ℝ) * 1 = t := by simpa [zsmul_eq_mul] using hk
        linarith
      have hk_int1 : 0 < k := by exact_mod_cast hk1
      have hk_int2 : k < 1 := by exact_mod_cast hk2
      omega
    · have ha_mem : (ε : UnitAddCircle) ∈ OMA.S_mo_479292.arc ε (ε + ε ^ α) :=
        ⟨ε, ⟨le_rfl, by linarith⟩, rfl⟩
      calc
        Metric.infDist (0 : UnitAddCircle) (OMA.S_mo_479292.arc ε (ε + ε ^ α))
            ≤ dist (0 : UnitAddCircle) (ε : UnitAddCircle) :=
          Metric.infDist_le_dist_of_mem ha_mem
        _ = ‖(ε : UnitAddCircle)‖ := by rw [dist_zero_left]
        _ ≤ ‖ε‖ := QuotientAddGroup.norm_mk_le_norm
        _ = ε := Real.norm_of_nonneg hε.le
  let μ : Measure UnitAddCircle := Measure.dirac 0
  have hμ_supp : μ Eᶜ = 0 := by
    dsimp [μ, E]
    rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
    simp
  obtain ⟨C, hC⟩ := hbound μ inferInstance E hE_closed hE_porous hμ_supp
  have htend : Tendsto (fun n : ℕ => C * φ n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hφ_tend
  have h1_le : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [hC] with n hn
    have hint : ∫ θ, fourier (-(n : ℤ)) θ ∂μ = 1 := by
      dsimp [μ]
      rw [MeasureTheory.integral_dirac]
      simp
    rwa [hint, norm_one] at hn
  norm_num at h1_le
