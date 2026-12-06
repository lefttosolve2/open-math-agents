import OMAStatements.S_mo_439461

open Set MeasureTheory Filter
open OMA.S_mo_439461

namespace OMA.P_mo_439461

noncomputable section

private def direction : Space := (1, 0, 0)

private def line : TangentLine :=
  ⟨(ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)),
    direction, by norm_num [dot, direction], by
      intro v
      simp [dot, direction]
      rfl⟩

private lemma line_apply (a : Space) : line.val a = a.1 • direction := by
  simp [line, direction]
  rfl

private def base : Measure Space := volume.restrict side

private instance : IsLocallyFiniteMeasure base := by
  unfold base
  infer_instance

private instance : SFinite base := by
  unfold base
  infer_instance

private def interiorSide : Set Space := (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)

private lemma side_eq : side = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici 0) := by
  ext p
  simp [side]

private lemma side_closed : IsClosed side :=
  isClosed_le continuous_const (continuous_snd.comp continuous_snd)

private lemma base_support : base.support = side := by
  have hclosure : closure interiorSide = side := by
    rw [interiorSide, side_eq]
    simp only [closure_prod_eq, closure_univ, closure_Ioi]
  have hopen : IsOpen interiorSide := isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)
  have hin : interiorSide ⊆ interior side :=
    interior_maximal (by
      intro p hp
      exact show 0 ≤ p.2.2 from le_of_lt (show 0 < p.2.2 from hp.2.2)) hopen
  apply Subset.antisymm
  · simpa only [base, side_closed.closure_eq] using
      (Measure.support_restrict_subset (μ := (volume : Measure Space)) (s := side)).trans
        inter_subset_left
  · rw [← hclosure]
    apply closure_minimal _ Measure.isClosed_support
    intro p hp
    apply Measure.interior_inter_support (μ := (volume : Measure Space)) (s := side)
    exact ⟨hin hp, by rw [Measure.support_eq_univ]; trivial⟩

private lemma side_connected : IsConnected side := by
  rw [side_eq]
  exact isConnected_univ.prod (isConnected_univ.prod isConnected_Ici)

private lemma base_prod : base = (volume : Measure ℝ).prod
    ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ici 0)) := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).restrict side = _
  rw [side_eq, ← Measure.prod_restrict, Measure.restrict_univ]

private def counterexample : Varifold := base.prod (Measure.dirac line)

private lemma counterexample_stationary : Stationary counterexample := by
  intro f a hf hcompact
  let df : Space → ℝ := fun x => fderiv ℝ f x direction
  let dg : Space → ℝ := fun x => fderiv ℝ f x (line.val a)
  have hdf : Integrable df base :=
    ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcompact.fderiv_apply ℝ direction)
  have hdg : Integrable dg base :=
    ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcompact.fderiv_apply ℝ (line.val a))
  have hfi : Integrable f base := hf.continuous.integrable_of_hasCompactSupport hcompact
  have hm : Measurable (fun x : Space => (x, line)) := measurable_id.prodMk measurable_const
  have hv : Continuous (variation f a) := by
    unfold variation
    apply ((hf.continuous_fderiv (by decide)).comp continuous_fst).clm_apply
    exact (continuous_subtype_val.comp continuous_snd).clm_apply continuous_const
  rw [counterexample, Measure.prod_dirac]
  constructor
  · exact (integrable_map_measure hv.aestronglyMeasurable hm.aemeasurable).2 hdg
  rw [integral_map hm.aemeasurable hv.aestronglyMeasurable]
  change (∫ x, dg x ∂base) = 0
  have hscale : dg = fun x => a.1 * df x := by
    funext x
    simp [dg, df, line_apply]
  rw [hscale, integral_const_mul]
  suffices hzero : (∫ x, df x ∂base) = 0 by rw [hzero, mul_zero]
  rw [base_prod] at hdf hfi ⊢
  rw [integral_prod_symm df hdf]
  calc
    _ = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂(volume.restrict (univ ×ˢ Ici (0 : ℝ))) := by
      apply integral_congr_ae
      filter_upwards [hdf.prod_left_ae, hfi.prod_left_ae] with y hdy hfy
      apply integral_eq_zero_of_hasDerivAt_of_integrable _ hdy hfy
      intro t
      have hi : HasDerivAt (fun x : ℝ => (x, y)) direction t := by
        change HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ × ℝ)) t
        exact (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact ((hf.differentiable (by decide) (t, y)).hasFDerivAt).comp_hasDerivAt t hi
    _ = 0 := by simp

end

end OMA.P_mo_439461

open OMA.P_mo_439461 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439461.main) := by
  intro h
  have hw : counterexample.fst.support = side := by
    rw [counterexample, Measure.fst_prod, base_support]
  have hl : IsLocallyFiniteMeasure counterexample := by
    unfold counterexample base
    infer_instance
  have hconn : IsConnected counterexample.fst.support := by rw [hw]; exact side_connected
  have hsub : counterexample.fst.support ⊆ side := by rw [hw]
  specialize h counterexample hl counterexample_stationary hconn hsub
  rw [hw] at h
  rcases h with hd | hs
  · have hz : ((0, 0, 0) : Space) ∈ side := by simp [side]
    have hb : ((0, 0, 0) : Space) ∈ barrier := by simp [barrier]
    exact Set.disjoint_left.mp hd hz hb
  · have hx := hs (show ((0, 0, 1) : Space) ∈ side by norm_num [side])
    norm_num [barrier] at hx
