import OMAStatements.S_mo_237367
open OMA.S_mo_237367
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace OMAAux_S_mo_237367
open MeasureTheory ProbabilityTheory
open scoped NNReal
theorem main_aux : ∀ {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ≥0 → Ω → Ω),
    ∃ Z : Ω × ℝ≥0 → ℝ≥0, Measurable Z ∧
      (∀ μ : Measure Ω, IsProbabilityMeasure μ →
        IndepFun Prod.fst Z (μ.prod clockMeasure) ∧
          ∀ a : ℝ≥0, (μ.prod clockMeasure) {p | a < Z p} =
            ENNReal.ofReal (Real.exp (-(a : ℝ)))) ∧
      ∀ (s : ℝ≥0) (ω : Ω) (ξ : ℝ≥0), Z (θ s ω, ξ - s) = Z (ω, ξ) - s  := by
  intro Ω _ θ
  refine ⟨Prod.snd, measurable_snd, fun μ hμ => ?_, fun s ω ξ => rfl⟩
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure clockMeasure :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  refine ⟨?_, fun a => ?_⟩
  · exact indepFun_prod (μ := μ) (ν := clockMeasure) (X := fun x => x) (Y := fun x => x)
      measurable_id measurable_id
  · have e : {p : Ω × ℝ≥0 | a < p.2} = Set.univ ×ˢ Set.Ioi a := by
      ext p; simp
    rw [e, Measure.prod_prod, measure_univ, one_mul, clockMeasure,
      Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
    have e2 : Real.toNNReal ⁻¹' Set.Ioi a = (Set.Iic (a:ℝ))ᶜ := by
      ext t
      simp [Real.lt_toNNReal_iff_coe_lt]
    rw [e2, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
      cdf_expMeasure_eq one_pos, if_pos a.coe_nonneg, one_mul,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
    · congr 1; ring
    · rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; exact a.coe_nonneg
end OMAAux_S_mo_237367

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by exact @OMAAux_S_mo_237367.main_aux
