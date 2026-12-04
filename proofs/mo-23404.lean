import OMAStatements.S_mo_23404

open Set MeasureTheory ProbabilityTheory OMA.S_mo_23404
open scoped ENNReal
namespace OMA.X_mo_23404
theorem unifInt (g : ℝ → ℝ) (h : Continuous g) : Integrable g uniform := by
  unfold uniform
  exact h.integrableOn_Ioc.smul_measure (by norm_num)
theorem unifMom (c : ℝ) : (∫ x,c-x ∂uniform)=c ∧ (∫ x,(c-x)^2 ∂uniform)=c^2+1/3 := by
  have le : (-1:ℝ)≤1 := by norm_num
  constructor
  · unfold uniform
    rw [integral_smul_measure,← intervalIntegral.integral_of_le le,
      intervalIntegral.integral_comp_sub_left (fun z : ℝ => z) c,integral_id]
    norm_num [smul_eq_mul]
    ring
  · unfold uniform
    rw [integral_smul_measure,← intervalIntegral.integral_of_le le,
      intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^2) c,integral_pow]
    norm_num [smul_eq_mul]
    ring
end OMA.X_mo_23404
open OMA.X_mo_23404 in
theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  let X := fun w => differences known target (U w)
  let X₀ := differences known target 0
  have pull (i : Fin m) (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ w,g (U w i) ∂μ)=∫ y,g y ∂uniform := by
    rw [←(hU i).map_eq,integral_map (hU i).measurable.aemeasurable hg.aestronglyMeasurable]
  have integr (i : Fin m) (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun w => g (U w i)) μ := (hU i).integrable_comp_of_integrable (unifInt g hg)
  have coord (i : Fin k ⊕ Fin m) : Integrable (fun w => X w i) μ := by
    cases i with
    | inl i => exact integrable_const (μ := μ) (known i)
    | inr i => exact integr i _ (continuous_const.sub continuous_id)
  have coord₂ (i : Fin k ⊕ Fin m) : Integrable (fun w => (X w i)^2) μ := by
    cases i with
    | inl i => exact integrable_const (μ := μ) ((known i)^2)
    | inr i => exact integr i _ ((continuous_const.sub continuous_id).pow 2)
  have mean : (∫ w,X w ∂μ)=X₀ := by
    ext i
    rw [eval_integral_piLp coord]
    cases i with
    | inl i => simp [X,X₀,differences]
    | inr i => simpa [X,X₀,differences] using
        (pull i _ (continuous_const.sub continuous_id)).trans (unifMom (target i)).1
  have second : (∫ w, ‖X w‖^2 ∂μ)=‖X₀‖^2+(m:ℝ)/3 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun j _ => coord₂ j,Fintype.sum_sum_type,Fintype.sum_sum_type]
    have hi (j : Fin m) : (∫ w,(X w (.inr j))^2 ∂μ)=(target j)^2+1/3 :=
      (pull j _ ((continuous_const.sub continuous_id).pow 2)).trans (unifMom _).2
    simp_rw [hi]
    simp [X,X₀,differences,Finset.sum_add_distrib,nsmul_eq_mul]
    ring
  have hlp : MemLp X 2 μ := MemLp.of_eval_piLp fun j =>
    (memLp_two_iff_integrable_sq (coord j).aestronglyMeasurable).mpr (coord₂ j)
  have upper := variance_nonneg (fun w => ‖X w‖) μ
  rw [variance_eq_sub hlp.norm] at upper
  change 0 ≤ (∫ w,‖X w‖^2 ∂μ)-(∫ w,‖X w‖ ∂μ)^2 at upper
  rw [second] at upper
  refine ⟨?_,Real.le_sqrt_of_sq_le (sub_nonneg.mp upper)⟩
  change ‖X₀‖ ≤ ∫ w,‖X w‖ ∂μ
  rw [← mean]
  exact norm_integral_le_integral_norm _
