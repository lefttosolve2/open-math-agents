import OMAStatements.S_mo_237367
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  haveI hP : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  haveI hC : IsProbabilityMeasure OMA.S_mo_237367.clockMeasure :=
    Measure.isProbabilityMeasure_map measurable_real_toNNReal.aemeasurable
  refine ⟨Prod.snd, measurable_snd, ?_, ?_⟩
  · intro μ hμ
    refine ⟨indepFun_prod (X := id) (Y := id) measurable_id measurable_id, ?_⟩
    intro a
    have h1 : {p : Ω × NNReal | a < p.2} = Set.univ ×ˢ Set.Ioi a := by
      ext p
      simp
    rw [h1, Measure.prod_prod, measure_univ, one_mul]
    unfold OMA.S_mo_237367.clockMeasure
    rw [Measure.map_apply measurable_real_toNNReal measurableSet_Ioi]
    have h2 : Real.toNNReal ⁻¹' Set.Ioi a = Set.Ioi (a : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact Real.lt_toNNReal_iff_coe_lt
    rw [h2]
    have h3 : expMeasure 1 (Set.Ioi (a : ℝ)) = 1 - expMeasure 1 (Set.Iic (a : ℝ)) := by
      rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    have h4 : (0 : ℝ) ≤ 1 - Real.exp (-(1 * (a : ℝ))) := by
      have h5 : Real.exp (-(1 * (a : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := a.coe_nonneg; linarith)
      linarith
    rw [h3, ← ofReal_cdf, cdf_expMeasure_eq one_pos, if_pos a.coe_nonneg,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h4, one_mul, sub_sub_cancel]
  · intro s ω ξ
    rfl
