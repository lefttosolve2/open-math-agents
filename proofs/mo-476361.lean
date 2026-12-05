import OMAStatements.S_mo_476361

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hconv
  let E := Lp (EuclideanSpace ℝ (Fin p)) 2 μ
  let S : Set E := {f | ∀ᵐ x ∂μ, f x ∈ Y}
  have hS : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g),
      Lp.coeFn_smul a f, Lp.coeFn_smul b g] with x hfx hgx hadd hfa hgb
    have heq : (a • f + b • g) x = a • f x + b • g x := by
      rw [hadd]
      change (a • f) x + (b • g) x = _
      rw [hfa, hgb]
      rfl
    rw [heq]
    exact hconv hfx hgx ha hb hab
  have hc : IsClosed S := IsSeqClosed.isClosed (by
    intro u f hu hf
    obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
    filter_upwards [ae_all_iff.2 hu, hns] with x hx hxlim
    exact hY.isClosed.mem_of_tendsto hxlim (Eventually.of_forall fun n => hx (ns n)))
  have hb : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall 0
    let C := max R 0
    apply (Metric.isBounded_closedBall (x := (0 : E))
      (r := measureUnivNNReal μ ^ (2 : ENNReal).toReal⁻¹ * C)).subset
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    change ∀ᵐ x ∂μ, f x ∈ Y at hf
    exact Lp.norm_le_of_ae_bound (le_max_right _ _) (hf.mono fun x hx => by
      have h := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact h.trans (le_max_left _ _))
  let W := toWeakSpace ℝ E
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) := by
    intro q
    let d := InnerProductSpace.toDual ℝ E
    let q' : StrongDual ℝ (StrongDual ℝ E) := q
    let v := d.symm (q'.comp d.toContinuousLinearEquiv.toContinuousLinearMap)
    refine ⟨W v, ?_⟩
    apply ContinuousLinearMap.ext
    intro ℓ
    obtain ⟨w, rfl⟩ := d.surjective ℓ
    change d w v = q' (d w)
    rw [show d w v = d v w by exact real_inner_comm (x := v) (y := w)]
    change d (d.symm _) w = _
    simp [d, ContinuousLinearMap.comp_apply]
  change IsCompact (W '' S)
  rw [← hc.closure_eq, hS.toWeakSpace_closure ℝ]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
  · rw [hsurj.range_eq]
    exact subset_univ _
