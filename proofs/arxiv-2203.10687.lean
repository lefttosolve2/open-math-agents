import OMAStatements.S_arxiv_2203_10687

open Set Metric NormedSpace InnerProductGeometry OMA.S_arxiv_2203_10687

namespace OMA.S_arxiv_2203_10687

lemma normalize_dist_le_of_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    dist (normalize x) (normalize y) ≤ (2 / r) * dist x y := by
  have hscale : ‖x‖ • (normalize x - normalize y) =
      (x - y) + (‖y‖ - ‖x‖) • normalize y := by
    rw [smul_sub, norm_smul_normalize, sub_smul, norm_smul_normalize]
    abel
  simp only [dist_eq_norm]
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  calc
    ‖normalize x - normalize y‖ * r ≤ ‖normalize x - normalize y‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = ‖‖x‖ • (normalize x - normalize y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le hx), mul_comm]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • normalize y‖ := by
      rw [hscale]
      exact norm_add_le _ _
    _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
      rw [norm_smul, Real.norm_eq_abs, norm_normalize (norm_pos_iff.mp (hr.trans_le hy)), mul_one]
    _ ≤ 2 * ‖x - y‖ := by
      rw [abs_sub_comm ‖y‖ ‖x‖, two_mul]
      exact add_le_add le_rfl (abs_norm_sub_norm_le x y)

end OMA.S_arxiv_2203_10687

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set E := sphere 0 1
  let normalizePair : E × E → E × E := fun p => (normalize p.1, normalize p.2)
  have hnormalize : UniformContinuousOn normalizePair (angleDomain m r) := by
    refine (LipschitzOnWith.of_dist_le' (K := 2 / r) ?_).uniformContinuousOn
    intro p hp q hq
    change dist (normalize p.1, normalize p.2) (normalize q.1, normalize q.2) ≤ _
    simp only [Prod.dist_eq]
    have hK : 0 ≤ 2 / r := by positivity
    exact max_le
      ((normalize_dist_le_of_le_norm hr hp.1 hq.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hK))
      ((normalize_dist_le_of_le_norm hr hp.2 hq.2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hK))
  have hmaps : MapsTo normalizePair (angleDomain m r) (S ×ˢ S) := by
    intro p hp
    exact ⟨mem_sphere_zero_iff_norm.mpr (norm_normalize (norm_pos_iff.mp (hr.trans_le hp.1))),
      mem_sphere_zero_iff_norm.mpr (norm_normalize (norm_pos_iff.mp (hr.trans_le hp.2)))⟩
  have hcompact : IsCompact (S ×ˢ S) :=
    (isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)
  have hangle : UniformContinuousOn (fun p : E × E => angle p.1 p.2) (S ×ˢ S) := by
    apply hcompact.uniformContinuousOn_of_continuous
    intro p hp
    have hx : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1
    have hy : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    have hpx : p.1 ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have hpy : p.2 ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
    exact (continuousAt_angle (x := p) hpx hpy).continuousWithinAt
  have huniform : UniformContinuousOn (fun p : E × E => angle p.1 p.2)
      (angleDomain m r) := by
    simpa only [Function.comp_def, normalizePair, angle_normalize_left, angle_normalize_right] using
      hangle.comp hnormalize hmaps
  exact ⟨Real.lipschitzWith_cos.uniformContinuous.comp_uniformContinuousOn huniform,
    Real.lipschitzWith_sin.uniformContinuous.comp_uniformContinuousOn huniform⟩
