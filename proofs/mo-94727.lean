import OMAStatements.S_mo_94727

/- The crux is the tangential endpoint formula for first variation.
   ∀ (S : Square) (g : Plane → Plane), ContDiff ℝ 1 g →
     S.firstVariation g = ∑ i : Fin 4,
       (inner ℝ (S.edgeTangent i) (g (S.edgePoint i S.side)) -
        inner ℝ (S.edgeTangent i) (g (S.edgePoint i 0))). -/

open OMA.S_mo_94727
open MeasureTheory Set Filter
open scoped BigOperators Topology

private theorem edgePoint_continuous (S : Square) (i : Fin 4) :
    Continuous (S.edgePoint i) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem firstVariation_endpoints (S : Square) (g : Plane → Plane)
    (hg : ContDiff ℝ 1 g) :
    S.firstVariation g = ∑ i : Fin 4,
      (inner ℝ (S.edgeTangent i) (g (S.edgePoint i S.side)) -
        inner ℝ (S.edgeTangent i) (g (S.edgePoint i 0))) := by
  unfold Square.firstVariation
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : Plane →L[ℝ] ℝ := innerSL ℝ (S.edgeTangent i)
  have hpath (t : ℝ) : HasDerivAt (S.edgePoint i) (S.edgeTangent i) t := by
    change HasDerivAt (fun s : ℝ => S.edgeStart i + s • S.edgeTangent i)
      (S.edgeTangent i) t
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (S.edgeTangent i)).const_add (S.edgeStart i)
  have hderiv (t : ℝ) :
      HasDerivAt (fun s => L (g (S.edgePoint i s)))
        (L (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) t := by
    have hgt := (hg.differentiable one_ne_zero (S.edgePoint i t)).hasFDerivAt
    exact L.hasFDerivAt.comp_hasDerivAt t (hgt.comp_hasDerivAt t (hpath t))
  have hcont : Continuous (fun t => L (fderiv ℝ g (S.edgePoint i t) (S.edgeTangent i))) :=
    L.continuous.comp ((hg.continuous_fderiv_apply one_ne_zero).comp
      ((edgePoint_continuous S i).prodMk continuous_const))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le S.side_pos.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 S.side)

private theorem lengthMeasure_singleton (S : Square) (x : Plane) :
    S.lengthMeasure {x} = 0 := by
  rw [Square.lengthMeasure, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.map_apply (edgePoint_continuous S i).measurable (measurableSet_singleton x)]
  have hnorm : ‖S.edgeTangent i‖ = 1 := by
    fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]
  have hne : S.edgeTangent i ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hinj : Function.Injective (S.edgePoint i) := by
    intro a b h
    have hab : a • S.edgeTangent i = b • S.edgeTangent i := add_left_cancel h
    have hz : (a - b) • S.edgeTangent i = 0 := by rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
  have hsub : ((S.edgePoint i) ⁻¹' {x}).Subsingleton := by
    intro a ha b hb
    change S.edgePoint i a = x at ha
    change S.edgePoint i b = x at hb
    exact hinj (ha.trans hb.symm)
  exact hsub.measure_zero _

private theorem firstVariation_at_corner (S : Square) (g : Plane → Plane)
    (hg : ContDiff ℝ 1 g) (hc : g S.corner = S.u)
    (hu : g (S.corner + S.side • S.u) = 0)
    (hv : g (S.corner + S.side • S.v) = 0)
    (huv : g (S.corner + S.side • S.u + S.side • S.v) = 0) :
    S.firstVariation g = -1 := by
  have hvu : g (S.corner + S.side • S.v + S.side • S.u) = 0 := by
    simpa only [add_right_comm S.corner (S.side • S.u) (S.side • S.v)] using huv
  have ho : inner ℝ S.v S.u = 0 := by
    rw [real_inner_comm, S.orthogonal]
  rw [firstVariation_endpoints S g hg, Fin.sum_univ_four]
  simp [Square.edgePoint, Square.edgeStart, Square.edgeTangent, hc, hu, hv, huv, hvu,
    real_inner_self_eq_norm_sq, S.norm_u, ho]

theorem OMA.solution : type_of% @OMA.S_mo_94727.main := by
  intro S ⟨H, hH, hrep⟩
  let r (n : ℕ) : ℝ := S.side * (1 / ((n : ℝ) + 1))
  have hr_pos (n : ℕ) : 0 < r n := by
    dsimp [r]
    have := S.side_pos
    positivity
  have hr_le (n : ℕ) : r n ≤ S.side := by
    dsimp [r]
    apply mul_le_of_le_one_right S.side_pos.le
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S.side
  let b (n : ℕ) : ContDiffBump S.corner :=
    ⟨r n / 2, r n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  let g (n : ℕ) (x : Plane) : Plane := b n x • S.u
  have hg (n : ℕ) : ContDiff ℝ 1 (g n) := (b n).contDiff.smul_const S.u
  have hg_compact (n : ℕ) : HasCompactSupport (g n) := (b n).hasCompactSupport.smul_right
  have hvanish (n : ℕ) (x : Plane) (hx : S.side ≤ dist x S.corner) : g n x = 0 := by
    change b n x • S.u = 0
    rw [(b n).zero_of_le_dist ((hr_le n).trans hx), zero_smul]
  have hdist (w : Plane) (hw : ‖w‖ = 1) :
      dist (S.corner + S.side • w) S.corner = S.side := by
    simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos S.side_pos, hw]
  have hop : S.side ≤ dist (S.corner + S.side • S.u + S.side • S.v) S.corner := by
    rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
    have ho : inner ℝ (S.side • S.u) (S.side • S.v) = 0 := by
      simp [real_inner_smul_left, real_inner_smul_right, S.orthogonal]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    simp only [norm_smul, S.norm_u, S.norm_v, mul_one, Real.norm_eq_abs,
      abs_of_pos S.side_pos] at h
    nlinarith [norm_nonneg (S.side • S.u + S.side • S.v)]
  have hvariation (n : ℕ) : S.firstVariation (g n) = -1 := by
    apply firstVariation_at_corner S (g n) (hg n)
    · change b n S.corner • S.u = S.u
      rw [(b n).one_of_mem_closedBall (Metric.mem_closedBall_self (b n).rIn_pos.le), one_smul]
    · exact hvanish n _ (hdist S.u S.norm_u).ge
    · exact hvanish n _ (hdist S.v S.norm_v).ge
    · exact hvanish n _ hop
  have hae : ∀ᵐ x ∂S.lengthMeasure, x ≠ S.corner := by
    change {S.corner}ᶜ ∈ ae S.lengthMeasure
    exact compl_mem_ae_iff.mpr (lengthMeasure_singleton S S.corner)
  have hlim : Tendsto (fun n => ∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure)
        atTop (𝓝 (∫ _ : Plane, (0 : ℝ) ∂S.lengthMeasure)) by
      simpa only [integral_zero] using h
    refine tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
      (fun n => (hg n).continuous.aestronglyMeasurable.inner hH.aestronglyMeasurable)
      hH.norm (fun n => Eventually.of_forall fun x => ?_) ?_
    · apply (norm_inner_le_norm (g n x) (H x)).trans
      have hb : ‖g n x‖ ≤ 1 := by
        change ‖b n x • S.u‖ ≤ 1
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b n).nonneg, S.norm_u,
          mul_one] using (b n).le_one (x := x)
      exact mul_le_of_le_one_left (norm_nonneg _) hb
    · filter_upwards [hae] with x hx
      have hsmall : ∀ᶠ n in atTop, r n < dist x S.corner :=
        hr.eventually (gt_mem_nhds (dist_pos.mpr hx))
      apply tendsto_const_nhds.congr'
      filter_upwards [hsmall] with n hn
      change 0 = inner ℝ (b n x • S.u) (H x)
      rw [(b n).zero_of_le_dist hn.le, zero_smul, inner_zero_left]
  have hval (n : ℕ) : (∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure) = 1 := by
    have h := hrep (g n) (hg n) (hg_compact n)
    rw [hvariation n] at h
    linarith
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := hlim.congr hval
  exact one_ne_zero (tendsto_nhds_unique hconst tendsto_const_nhds).symm
