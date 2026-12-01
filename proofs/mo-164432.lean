import OMAStatements.S_mo_164432

open MeasureTheory
open OMA.S_mo_164432

theorem OMA.solution : type_of% @OMA.S_mo_164432.main := by
  intro m G _ _ _ _ _ _ _ _ μ _ _ hcd hc
  let E := EuclideanSpace ℝ (Fin m)
  let B (g : G) : E →L[ℝ] E := fderiv ℝ (fun x : E => g⁻¹ • x) (g • (0 : E))
  have hd (g : G) (x : E) : HasFDerivAt (fun y : E => g • y)
      (fderiv ℝ (fun y : E => g • y) x) x :=
    ((hcd g).differentiable (by norm_num) x).hasFDerivAt
  have hleft (g : G) : (B g).comp (D g) = ContinuousLinearMap.id ℝ E := by
    have h := (hd g⁻¹ (g • (0 : E))).comp (0 : E) (hd g 0)
    have hh : HasFDerivAt (fun x : E => x) ((B g).comp (D g)) 0 := by
      simpa only [Function.comp_def, inv_smul_smul, B, D] using h
    exact hh.unique ((ContinuousLinearMap.id ℝ E).hasFDerivAt)
  have hright (g : G) : (D g).comp (B g) = ContinuousLinearMap.id ℝ E := by
    have h := (hd g (g⁻¹ • (g • (0 : E)))).comp (g • (0 : E)) (hd g⁻¹ (g • (0 : E)))
    have hh : HasFDerivAt (fun x : E => x) ((D g).comp (B g)) (g • (0 : E)) := by
      simpa only [Function.comp_def, inv_smul_smul, smul_inv_smul, B, D] using h
    exact hh.unique ((ContinuousLinearMap.id ℝ E).hasFDerivAt)
  have hinv (g : G) : (D g).inverse = B g := by
    let e : E ≃L[ℝ] E :=
      { toLinearEquiv :=
          { toLinearMap := (D g).toLinearMap
            invFun := B g
            left_inv := fun x => DFunLike.congr_fun (hleft g) x
            right_inv := fun x => DFunLike.congr_fun (hright g) x }
        continuous_toFun := (D g).continuous
        continuous_invFun := (B g).continuous }
    change (e : E →L[ℝ] E).inverse = B g
    rw [ContinuousLinearMap.inverse_equiv]
    ext x
    rfl
  have hB : Continuous B := hc.comp (continuous_inv.prodMk (continuous_id.smul continuous_const))
  let I (x : E) (g : G) : E := B g (g • x)
  let J (x : E) (g : G) : E →L[ℝ] E := (B g).comp (fderiv ℝ (fun y : E => g • y) x)
  have hI (x : E) : Continuous (I x) := hB.clm_apply (continuous_id.smul continuous_const)
  have hJ : Continuous (fun p : G × E => J p.2 p.1) :=
    (hB.comp continuous_fst).clm_comp hc
  have hJ0 (g : G) : J 0 g = ContinuousLinearMap.id ℝ E := hleft g
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hJ.continuousOn
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F := I) (F' := J) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : E) zero_lt_one)
    (Filter.Eventually.of_forall (fun x => (hI x).aestronglyMeasurable))
    ((hI 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hJ.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun g x hx => hC (g, x) ⟨Set.mem_univ _, Metric.ball_subset_closedBall hx⟩))
    (integrable_const C)
    (Filter.Eventually.of_forall (fun g x _ => (B g).hasFDerivAt.comp x (hd g x)))
  have hF : F μ = fun x => ∫ g, I x g ∂μ := by
    funext x
    change (∫ g : G, (D g).inverse (g • x) ∂μ) = ∫ g : G, I x g ∂μ
    simp only [hinv, I]
  rw [hF]
  simpa only [hJ0, integral_const, probReal_univ, one_smul] using hh
