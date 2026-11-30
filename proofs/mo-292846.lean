import OMAStatements.S_mo_292846

open OMA.S_mo_292846
open scoped BigOperators

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_292846.main := by
  intro Ω E F _ _ _ _ _ _ _ _ _ _ _ _ μ _ X Y ν p b hY hX hp hlaw hc hb hi
  let g : F → E := fun y => ∫ x, (p y x : ℝ) • x ∂ν
  refine ⟨g, continuous_of_dominated (bound := b) ?_ ?_ hi ?_, ?_⟩
  · intro y
    apply Measurable.aestronglyMeasurable
    have h := hp y
    fun_prop
  · intro y
    filter_upwards [hb y] with x hx
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (p y x).coe_nonneg] using hx
  · filter_upwards [hc] with x hx
    exact hx.smul continuous_const
  · refine Filter.EventuallyEq.trans ?_ (condExp_ae_eq_integral_condDistrib' hY hX).symm
    filter_upwards [ae_of_ae_map hY.aemeasurable hlaw] with ω h
    change (∫ x, (p (Y ω) x : ℝ) • x ∂ν) = ∫ x, x ∂condDistrib X Y μ (Y ω)
    rw [h, integral_withDensity_eq_integral_smul (hp (Y ω))]
    rfl
