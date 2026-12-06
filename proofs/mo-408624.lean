import OMAStatements.S_mo_408624

/-!
# Proof of MathOverflow 408624 (Pushforward and exponential tilting of base measure)

Let `w x = ENNReal.ofReal (Real.exp (carrier x))` and `μ = Measure.map stat (dx.withDensity w)`.
1. For any measurable set `S`, `μ S = (dx.withDensity w) (stat ⁻¹' S)` evaluates by
   `withDensity_apply` to `∫⁻ x in stat ⁻¹' S, w x ∂dx`.
2. Since `exp ((∑ i, theta i * stat x i) + carrier x - psi) = exp (carrier x) * exp ((∑ i, theta i * stat x i) - psi)`,
   applying `withDensity_apply`, `lintegral_map`, and `lintegral_withDensity_eq_lintegral_mul` shows
   that pushing forward the tilted `dx`-measure agrees with tilting `μ` by `tilt theta psi` on
   every measurable set `S`.
-/

namespace OMA.P_mo_408624

open OMA.S_mo_408624 MeasureTheory
open scoped ENNReal

universe u

private theorem base_measure_and_tilt (Ω : Type u) [MeasurableSpace Ω] (dx : Measure Ω)
    (n : ℕ) (stat : Ω → Fin n → ℝ) (carrier : Ω → ℝ) (theta : Fin n → ℝ) (psi : ℝ)
    (hstat : Measurable stat) (hcarrier : Measurable carrier) :
    let μ := Measure.map stat (dx.withDensity fun x => ENNReal.ofReal (Real.exp (carrier x)))
    (∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ S = ∫⁻ x in stat ⁻¹' S, ENNReal.ofReal (Real.exp (carrier x)) ∂dx) ∧
    Measure.map stat (dx.withDensity fun x =>
      ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi))) =
      μ.withDensity (tilt theta psi) := by
  dsimp only
  let w : Ω → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (carrier x))
  have hw : Measurable w := (Real.measurable_exp.comp hcarrier).ennreal_ofReal
  have htilt : Measurable (tilt theta psi) := by
    refine (Real.measurable_exp.comp ?_).ennreal_ofReal
    exact (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul (measurable_pi_apply i)).sub_const psi
  have hfac : ∀ x : Ω,
      ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi)) =
        w x * tilt theta psi (stat x) := by
    intro x
    dsimp [w, tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply w (hstat hS)]
  · ext S hS
    rw [Measure.map_apply hstat hS]
    have hw_tilt : Measurable fun x =>
        ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi)) := by
      have hfac_fun :
          (fun x => ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi))) =
            fun x => w x * tilt theta psi (stat x) := funext hfac
      rw [hfac_fun]
      exact hw.mul (htilt.comp hstat)
    rw [withDensity_apply _ (hstat hS), withDensity_apply (tilt theta psi) hS]
    rw [← lintegral_indicator (hstat hS), ← lintegral_indicator hS]
    rw [lintegral_map (htilt.indicator hS) hstat]
    change _ = ∫⁻ a : Ω, (S.indicator (tilt theta psi) ∘ stat) a ∂dx.withDensity w
    rw [lintegral_withDensity_eq_lintegral_mul dx hw ((htilt.indicator hS).comp hstat)]
    refine lintegral_congr fun x => ?_
    by_cases hx : stat x ∈ S
    · simp [Set.indicator_of_mem, hx, hfac]
    · simp [Set.indicator_of_notMem, hx]

end OMA.P_mo_408624

theorem OMA.solution : type_of% @OMA.S_mo_408624.main :=
  OMA.P_mo_408624.base_measure_and_tilt
