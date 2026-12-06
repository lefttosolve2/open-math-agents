import OMAStatements.S_mo_237367

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.X_mo_237367

theorem clock_prob : IsProbabilityMeasure OMA.S_mo_237367.clockMeasure := by
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold OMA.S_mo_237367.clockMeasure
  exact Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable

theorem clock_tail (a : ℝ≥0) :
    OMA.S_mo_237367.clockMeasure (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(a : ℝ))) := by
  haveI := isProbabilityMeasure_expMeasure (r := 1) one_pos
  unfold OMA.S_mo_237367.clockMeasure
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
  have hset : Real.toNNReal ⁻¹' Set.Ioi a = (Set.Iic (a : ℝ))ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact Real.lt_toNNReal_iff_coe_lt
  rw [hset, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  have h0 : (0 : ℝ) ≤ (a : ℝ) := a.2
  rw [if_pos h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
    have := Real.exp_pos (-(1 * (a : ℝ))); linarith [Real.exp_le_one_iff.mpr (by linarith : -(1 * (a : ℝ)) ≤ 0)])]
  congr 1
  ring_nf

end OMA.X_mo_237367

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  haveI := OMA.X_mo_237367.clock_prob
  refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
  · intro μ hμ
    refine ⟨?_, ?_⟩
    · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    · intro a
      have : {p : Ω × ℝ≥0 | a < p.2} = Set.univ ×ˢ Set.Ioi a := by
        ext p; simp
      rw [this, Measure.prod_prod, measure_univ, one_mul, OMA.X_mo_237367.clock_tail]
  · intro s ω ξ
    rfl
