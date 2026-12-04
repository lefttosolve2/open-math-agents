import OMAStatements.S_mo_352708

/-!
# Proof of MathOverflow 352708

On a locally compact Hausdorff space with its Borel σ-algebra, the Riesz–Markov–Kakutani
representation theorem gives a bijection between positive linear functionals on `C_c(X, ℝ)` and
regular Borel measures via `RealRMK.rieszMeasure` and
`CompactlySupportedContinuousMap.integralPositiveLinearMap`.
-/

-- Credit: @Oceanswave

open CompactlySupported MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro hreg
    have : μ.Regular := hreg
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    ext f
    rw [CompactlySupportedContinuousMap.integralPositiveLinearMap_apply, ← hΛ,
      RealRMK.integral_rieszMeasure]
  · rintro ⟨Λ, hΛ, -⟩
    rw [← hΛ]
    exact RealRMK.regular_rieszMeasure Λ
