import OMAStatements.S_mo_187032
import Mathlib

/-!
# Disproof for MO 187032 (Time-change invariance alone does not imply weak-star continuity)

We take `Λ = {u | IsTimeChange u}` (all increasing piecewise-affine time changes fixing `0` and
`1`) and `ξ μ = if μ Set.univ = 0 then 0 else 1`. Since `u 1 = 1` for every `u ∈ Λ`, any
`ν` obtained by a time change from `μ` satisfies `ν Set.univ = μ Set.univ`, so `ξ ν = ξ μ`
and `TimeChangeCondition Λ ξ` holds trivially. However, `ξ` is not weak-star continuous at `0`,
witnessed by the vanishing sequence `(n + 1 : ℝ)⁻¹ • (Measure.dirac 0).toSignedMeasure → 0`.
-/

open MeasureTheory Set Filter Topology

/-- Disproof of `OMA.S_mo_187032.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro hmain
  let Λ : Set C(unitInterval, unitInterval) := {u | OMA.S_mo_187032.IsTimeChange u}
  let ξ : SignedMeasure unitInterval → ℝ := fun μ => if μ Set.univ = 0 then 0 else 1
  have hTCC : OMA.S_mo_187032.TimeChangeCondition Λ ξ := by
    intro ε hε
    refine ⟨1, one_pos, fun u hu _ μ ν hcum => ?_⟩
    have hu1 : u 1 = 1 := hu.2.2.1
    have h1 := hcum 1
    rw [hu1] at h1
    have huniv : ν Set.univ = μ Set.univ := by
      have hIic : Iic (1 : unitInterval) = Set.univ := by
        ext t
        simp only [Set.mem_Iic, Set.mem_univ, iff_true]
        exact t.2.2
      simpa [OMA.S_mo_187032.cumulative, hIic] using h1
    simp [ξ, huniv, hε.le]
  have hcont := hmain Λ (fun _ hu => hu) ξ hTCC
  let δ₀ : SignedMeasure unitInterval := (Measure.dirac (0 : unitInterval)).toSignedMeasure
  let s : ℕ → SignedMeasure unitInterval := fun n => ((n + 1 : ℝ)⁻¹ : ℝ) • δ₀
  have hs_univ : ∀ n : ℕ, s n Set.univ ≠ 0 := by
    intro n
    dsimp [s, δ₀]
    rw [smul_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    simp
    positivity
  have hs_tendsto :
      Tendsto s atTop (@nhds _ OMA.S_mo_187032.weakStar 0) := by
    rw [nhds_induced, tendsto_comap_iff, Function.comp_def, tendsto_pi_nhds]
    intro f
    have hzero : (∫ᵛ t, f t ∂<•(0 : SignedMeasure unitInterval)) = 0 := by
      simp
    have hsmul : ∀ n : ℕ,
        (∫ᵛ t, f t ∂<•(s n)) = ((n + 1 : ℝ)⁻¹) * (∫ᵛ t, f t ∂<•δ₀) := by
      intro n
      dsimp [s]
      simp [smul_eq_mul]
    simp_rw [hsmul, hzero]
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∫ᵛ t, f t ∂<•δ₀)
  have hξ_tendsto : Tendsto (fun n => ξ (s n)) atTop (nhds (ξ 0)) :=
    (@Continuous.tendsto _ _ OMA.S_mo_187032.weakStar inferInstance ξ hcont 0).comp hs_tendsto
  have hξ0 : ξ 0 = 0 := by simp [ξ]
  have hξn : ∀ n : ℕ, ξ (s n) = 1 := fun n => if_neg (hs_univ n)
  simp_rw [hξn, hξ0] at hξ_tendsto
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hξ_tendsto (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at h01
