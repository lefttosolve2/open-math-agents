import OMAStatements.S_mo_265618

open OMA.S_mo_265618
open scoped RealInnerProductSpace

private theorem width_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) : 0 ≤ width A := by
  exact Real.sInf_nonneg (by rintro _ ⟨u, rfl⟩; exact Metric.diam_nonneg)

private theorem width_le_direction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (u : E) (hu : ‖u‖ = 1) : width A ≤ directionalWidth A u :=
  csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact Metric.diam_nonneg⟩ ⟨⟨u, hu⟩, rfl⟩

private theorem segment_width {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u : E) :
    directionalWidth (segment ℝ x y) u = |⟪u, y - x⟫| := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
  change Metric.diam (f '' segment ℝ x y) = _
  rw [← convexHull_pair, f.image_convexHull, convexHull_diam]
  simp [Set.image_insert_eq, Metric.diam_pair, Real.dist_eq, inner_sub_right, abs_sub_comm, f]

theorem OMA.solution : type_of% @OMA.S_mo_265618.main := by
  intro E _ _ _ A hne hc hv reduced minimal u v hu hv'
  obtain ⟨p, hp, hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  let x := p.1
  let y := p.2
  have hxy : dist x y = Metric.diam A := by
    apply le_antisymm (Metric.dist_le_diam_of_mem hc.isBounded hp.1 hp.2)
    exact Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
      hmax (show (a, b) ∈ A ×ˢ A from ⟨ha, hb⟩)
  have hseg : segment ℝ x y = A := by
    have hs : segment ℝ x y ⊆ A := hv.segment_subset hp.1 hp.2
    by_contra h
    have hlt := minimal _ ⟨x, left_mem_segment ℝ x y⟩ (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop))
      (convex_segment x y) (lt_of_le_of_ne hs h)
    rw [← convexHull_pair, convexHull_diam, Metric.diam_pair, hxy] at hlt
    exact lt_irrefl _ hlt
  have hu0 : u ≠ 0 := by intro he; simpa [he] using hu
  by_cases hdim : Module.finrank ℝ E = 1
  · obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).mp hdim v
    have ha : |a| = 1 := by simpa [norm_smul, Real.norm_eq_abs, hu] using hv'
    rw [← hseg, segment_width, segment_width, real_inner_smul_left, abs_mul, ha, one_mul]
  have hA : A = {x} := by
    by_contra hn
    have hxys : x ≠ y := by
      intro he
      apply hn
      simpa [he, segment_same] using hseg.symm
    have hd0 : y - x ≠ 0 := sub_ne_zero.mpr hxys.symm
    let L : Submodule ℝ E := ℝ ∙ (y - x)
    have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hd0
    have horth : Lᗮ ≠ ⊥ := by
      intro he
      have h := L.finrank_add_finrank_orthogonal
      rw [hL, he, finrank_bot, add_zero] at h
      exact hdim h.symm
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth
    let t : E := ‖w‖⁻¹ • w
    have ht : ‖t‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hortho : ⟪t, y - x⟫ = 0 := by
      rw [real_inner_smul_left]
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw, mul_zero]
    have hzero : width A ≤ 0 := by
      simpa [← hseg, segment_width, hortho] using width_le_direction A t ht
    have hproper : ({x} : Set E) ⊂ A :=
      lt_of_le_of_ne (Set.singleton_subset_iff.mpr hp.1) (Ne.symm hn)
    have hred := reduced {x} (Set.singleton_nonempty _) isCompact_singleton
      (convex_singleton _) hproper
    linarith [width_nonneg ({x} : Set E)]
  simp [hA, directionalWidth]
