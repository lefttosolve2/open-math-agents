import OMAStatements.S_mo_443885
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Real

theorem OMA.solution : type_of% @OMA.S_mo_443885.main := by
  intro D X Y _ _ _ _ _ _ _ e T μ s α a b dense ha pa pb finite src dst
  have bound (v : D) : ‖T v‖ ≤ b*a*‖e v‖ := by
    have le : ∀ᵐ x ∂(μ v).restrict (Ici 0),
        (1+x)^(s-2*α)*x^(2*α) ≤ (1+x)^s := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hx' : 0 ≤ x := hx
      calc
        _ ≤ (1+x)^(s-2*α)*(1+x)^(2*α) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow hx' (by linarith) (by positivity)) (by positivity)
        _ = _ := by rw [← rpow_add (by positivity : 0 < 1+x),sub_add_cancel]
    have out : IntegrableOn (fun x => (1+x)^(s-2*α)*x^(2*α)) (Ici 0) (μ v) := by
      refine Integrable.mono' (finite v) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [le,ae_restrict_mem measurableSet_Ici] with x h hx
      have hx' : 0 ≤ (x:ℝ) := hx
      rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+x)^(s-2*α)*x^(2*α))]
    have h := (dst v out).trans (mul_le_mul_of_nonneg_left
      ((integral_mono_ae out (finite v) le).trans (src v)) (sq_nonneg _))
    nlinarith [show 0 ≤ b*a*‖e v‖ by positivity]
  have unique (U : X →L[ℝ] Y) (h : ∀ v, U (e v) = T v) : T.extendOfNorm e = U :=
    LinearMap.extendOfNorm_unique dense (b*a) bound U (LinearMap.ext h)
  constructor
  · exact ⟨T.extendOfNorm e,LinearMap.extendOfNorm_eq dense ⟨_,bound⟩,
      fun U h => (unique U h).symm⟩
  · intro U h
    rw [← unique U h]
    exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg pb pa)
      (LinearMap.norm_extendOfNorm_apply_le dense _ bound)
