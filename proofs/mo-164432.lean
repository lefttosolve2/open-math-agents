import OMAStatements.S_mo_164432
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_164432.main := by
  intro m G _ _ _ _ _ _ _ _ μ _ _ hsmooth hcont
  -- D g is invertible
  have hdiff : ∀ (g : G) (x : (EuclideanSpace ℝ (Fin m))), HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin m)) => g • y)
      (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x) x := fun g x =>
    ((hsmooth g).differentiable one_ne_zero x).hasFDerivAt
  have hDeq : ∀ g : G, ∃ e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m)), (e : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) = OMA.S_mo_164432.D g := by
    intro g
    have h1 := (hdiff g⁻¹ (g • (0:(EuclideanSpace ℝ (Fin m))))).comp (0:(EuclideanSpace ℝ (Fin m))) (hdiff g 0)
    have h1' : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • g • y)
        ((fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • y) (g • (0:(EuclideanSpace ℝ (Fin m))))).comp
          (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) 0)) 0 := h1
    have e1 : (fun y : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • g • y) = id := by funext y; simp
    rw [e1] at h1'
    have L1 := (hasFDerivAt_id (0:(EuclideanSpace ℝ (Fin m)))).unique h1'
    have h2 := (hdiff g (g⁻¹ • g • (0:(EuclideanSpace ℝ (Fin m))))).comp (g • (0:(EuclideanSpace ℝ (Fin m)))) (hdiff g⁻¹ (g • (0:(EuclideanSpace ℝ (Fin m)))))
    have e2 : (fun y : (EuclideanSpace ℝ (Fin m)) => g • g⁻¹ • y) = id := by funext y; simp
    have h2' : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin m)) => g • g⁻¹ • y)
        ((fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) (g⁻¹ • g • (0:(EuclideanSpace ℝ (Fin m))))).comp
          (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • y) (g • (0:(EuclideanSpace ℝ (Fin m)))))) (g • (0:(EuclideanSpace ℝ (Fin m)))) := h2
    rw [e2] at h2'
    have L2 := (hasFDerivAt_id (g • (0:(EuclideanSpace ℝ (Fin m))))).unique h2'
    simp only [inv_smul_smul] at L2
    refine ⟨ContinuousLinearEquiv.equivOfInverse (OMA.S_mo_164432.D g)
      (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g⁻¹ • y) (g • (0:(EuclideanSpace ℝ (Fin m))))) ?_ ?_, rfl⟩
    · intro x
      have := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) => L x) L1
      simpa [OMA.S_mo_164432.D] using this.symm
    · intro x
      have := congrArg (fun L : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) => L x) L2
      simpa [OMA.S_mo_164432.D] using this.symm
  have hDcont : Continuous (fun g : G => OMA.S_mo_164432.D (m := m) g) :=
    hcont.comp (continuous_id.prodMk (continuous_const (y := (0 : EuclideanSpace ℝ (Fin m)))))
  have hInvCont : Continuous (fun g : G => (OMA.S_mo_164432.D (m := m) g).inverse) := by
    rw [continuous_iff_continuousAt]
    intro g
    obtain ⟨e, he⟩ := hDeq g
    let u : ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)))ˣ :=
      ⟨(e : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))),
        (e.symm : (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))),
        ContinuousLinearMap.ext fun x => by simp,
        ContinuousLinearMap.ext fun x => by simp⟩
    have hu : ContinuousAt Ring.inverse (OMA.S_mo_164432.D (m := m) g) := by
      have := NormedRing.inverse_continuousAt u
      rw [← he]
      exact this
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    exact hu.comp hDcont.continuousAt
  have hInvD : ∀ g : G, ((OMA.S_mo_164432.D (m := m) g).inverse).comp
      (OMA.S_mo_164432.D (m := m) g) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    intro g
    obtain ⟨e, he⟩ := hDeq g
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.ext fun x => by simp
  -- the integrand and its derivative
  let Φ : (EuclideanSpace ℝ (Fin m)) → G → (EuclideanSpace ℝ (Fin m)) := fun x g => (OMA.S_mo_164432.D (m := m) g).inverse (g • x)
  let Φ' : (EuclideanSpace ℝ (Fin m)) → G → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x g =>
    ((OMA.S_mo_164432.D (m := m) g).inverse).comp (fderiv ℝ (fun y : (EuclideanSpace ℝ (Fin m)) => g • y) x)
  have hΦcont : ∀ x : (EuclideanSpace ℝ (Fin m)), Continuous (Φ x) := by
    intro x
    exact hInvCont.clm_apply (continuous_id.smul continuous_const)
  have hΦ'cont : Continuous (fun p : G × (EuclideanSpace ℝ (Fin m)) => Φ' p.2 p.1) :=
    (hInvCont.comp continuous_fst).clm_comp hcont
  have hK : IsCompact (Set.univ ×ˢ Metric.closedBall (0:(EuclideanSpace ℝ (Fin m))) 1 : Set (G × (EuclideanSpace ℝ (Fin m)))) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ'cont.continuousOn
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := Φ) (F' := Φ')
    (x₀ := (0:(EuclideanSpace ℝ (Fin m)))) (bound := fun _ => C) (Metric.closedBall_mem_nhds (0:(EuclideanSpace ℝ (Fin m))) one_pos)
    (Filter.Eventually.of_forall fun x => (hΦcont x).aestronglyMeasurable)
    ((hΦcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hΦ'cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g x hx => hC (g, x) ⟨Set.mem_univ _, hx⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun g x _ =>
      (ContinuousLinearMap.hasFDerivAt _).comp x (hdiff g x))
  have hF' : (fun g => Φ' 0 g) = fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
    funext g
    exact hInvD g
  have hFeq : OMA.S_mo_164432.F μ = fun x => ∫ g, Φ x g ∂μ := rfl
  rw [hFeq]
  rw [hF', integral_const] at key
  simpa using key

