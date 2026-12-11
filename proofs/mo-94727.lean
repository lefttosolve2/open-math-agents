import OMAStatements.S_mo_94727

open OMA.S_mo_94727
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace OMA.P_mo_94727

lemma edgeFTC (g : Plane → Plane) (hg : ContDiff ℝ 1 g)
    (a v : Plane) (s : ℝ) (hs : 0 ≤ s) :
    (∫ t in Icc 0 s, inner ℝ v (fderiv ℝ g (a + t • v) v)) =
        inner ℝ v (g (a + s • v)) - inner ℝ v (g a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hp : ∀ t : ℝ, HasDerivAt (fun r : ℝ => a + r • v) v t := by
    intro t
    simpa using ((hasDerivAt_id' t).smul_const v).const_add a
  have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => inner ℝ v (g (a + r • v)))
      (inner ℝ v (fderiv ℝ g (a + t • v) v)) t := by
    intro t
    have h := (hg.differentiable one_ne_zero (a + t • v)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa [Function.comp_def] using (hasDerivAt_const t v).inner ℝ h
  have hc : Continuous (fun t : ℝ => inner ℝ v (fderiv ℝ g (a + t • v) v)) :=
    continuous_const.inner (((hg.continuous_fderiv one_ne_zero).comp
      (by fun_prop : Continuous (fun t : ℝ => a + t • v))).clm_apply continuous_const)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := s) (fun t _ => hd t) (hc.intervalIntegrable 0 s)

lemma nullLength (S : Square) (x : Plane) : S.lengthMeasure {x} = 0 := by
  unfold Square.lengthMeasure
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hv : ‖S.edgeTangent i‖ = 1 := by
    fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]
  have hn : S.edgeTangent i ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hi : Function.Injective (S.edgePoint i) := by
    intro t r h
    exact smul_left_injective ℝ hn (add_left_cancel h)
  have hm : Measurable (S.edgePoint i) := by
    unfold Square.edgePoint
    fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton x)]
  exact ((Set.subsingleton_singleton : ({x} : Set Plane).Subsingleton).preimage hi).measure_zero _

noncomputable def bump (S : Square) (n : ℕ) : ContDiffBump S.corner where
  rIn := (S.side / ((n : ℝ) + 1)) / 2
  rOut := S.side / ((n : ℝ) + 1)
  rIn_pos := by have := S.side_pos; positivity
  rIn_lt_rOut := by
    have : 0 < S.side / ((n : ℝ) + 1) := by have := S.side_pos; positivity
    linarith

lemma radius_le (S : Square) (n : ℕ) : (bump S n).rOut ≤ S.side := by
  change S.side / ((n : ℝ) + 1) ≤ S.side
  apply div_le_self S.side_pos.le
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

lemma bump_limit (S : Square) (x : Plane) (hx : x ≠ S.corner) :
    ∀ᶠ n : ℕ in atTop, bump S n x = 0 := by
  have ht : Tendsto (fun n : ℕ => (bump S n).rOut) atTop (𝓝 0) := by
    simpa [bump, div_eq_mul_inv, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S.side
  filter_upwards [ht.eventually_lt_const (dist_pos.mpr hx)] with n hn
  exact (bump S n).zero_of_le_dist hn.le

lemma firstVar (S : Square) (n : ℕ) :
    S.firstVariation (fun x => bump S n x • S.u) = -1 := by
  let b := bump S n
  have hd : ContDiff ℝ 1 (fun x => b x • S.u) := b.contDiff.smul contDiff_const
  have hc : b S.corner = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hu : b (S.corner + S.side • S.u) = 0 := by
    apply b.zero_of_le_dist
    simpa [dist_eq_norm, norm_smul, S.norm_u, abs_of_pos S.side_pos] using radius_le S n
  have hv : b (S.corner + S.side • S.v) = 0 := by
    apply b.zero_of_le_dist
    simpa [dist_eq_norm, norm_smul, S.norm_v, abs_of_pos S.side_pos] using radius_le S n
  have huv : b (S.corner + S.side • S.v + S.side • S.u) = 0 := by
    apply b.zero_of_le_dist
    apply (radius_le S n).trans
    have h := real_inner_le_norm S.u (S.corner + S.side • S.v + S.side • S.u - S.corner)
    rw [show S.corner + S.side • S.v + S.side • S.u - S.corner =
      S.side • S.v + S.side • S.u by abel] at h
    simp [inner_add_right, real_inner_smul_right, S.orthogonal,
      real_inner_self_eq_norm_sq, S.norm_u] at h
    simpa [dist_eq_norm, show S.corner + S.side • S.v + S.side • S.u - S.corner =
      S.side • S.v + S.side • S.u by abel] using h
  have ho : inner ℝ S.v S.u = 0 := by simpa [real_inner_comm] using S.orthogonal
  change S.firstVariation (fun x => b x • S.u) = -1
  unfold Square.firstVariation
  simp_rw [Square.edgePoint, edgeFTC _ hd _ _ _ S.side_pos.le]
  simp [Fin.sum_univ_succ, Square.edgeStart, Square.edgeTangent,
    real_inner_smul_right, hc, hu, hv, huv, ho, real_inner_self_eq_norm_sq, S.norm_u]

end OMA.P_mo_94727

open OMA.P_mo_94727

theorem OMA.solution : type_of% @OMA.S_mo_94727.main := by
  intro S ⟨H, hH, hh⟩
  let g : ℕ → Plane → Plane := fun n x => bump S n x • S.u
  have hg : ∀ n, ContDiff ℝ 1 (g n) := fun n =>
    (bump S n).contDiff.smul contDiff_const
  have hs : ∀ n, HasCompactSupport (g n) := fun n =>
    (bump S n).hasCompactSupport.smul_right
  have he : ∀ n, (∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure) = 1 := by
    intro n
    have h := hh (g n) (hg n) (hs n)
    rw [show S.firstVariation (g n) = -1 from firstVar S n] at h
    linarith
  letI : NullSingletonClass S.lengthMeasure := ⟨nullLength S⟩
  have ht : Tendsto (fun n => ∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_integral_of_dominated_convergence
      (μ := S.lengthMeasure) (f := fun _ => (0 : ℝ))
      (F := fun n x => inner ℝ (g n x) (H x)) (fun x => ‖H x‖)
      (fun n => (hg n).continuous.aestronglyMeasurable.inner hH.aestronglyMeasurable)
      hH.norm (by
        intro n
        filter_upwards [] with x
        have h := abs_real_inner_le_norm (g n x) (H x)
        change |inner ℝ (g n x) (H x)| ≤ ‖H x‖
        have hb : ‖g n x‖ ≤ 1 := by
          simpa [g, norm_smul, S.norm_u, abs_of_nonneg (bump S n).nonneg] using
            (bump S n).le_one (x := x)
        exact h.trans (by nlinarith [norm_nonneg (H x)])) (by
        filter_upwards [Measure.ae_ne S.lengthMeasure S.corner] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [bump_limit S x hx] with n hn
        simp [g, hn]))
  have ht' : Tendsto (fun n => ∫ x, inner ℝ (g n x) (H x) ∂S.lengthMeasure)
      atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds.congr (fun n => (he n).symm)
  have := tendsto_nhds_unique ht ht'
  norm_num at this
