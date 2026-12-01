import OMAStatements.S_mo_218992

-- Problem: How to characterize a Banach space X such that any operator from X to l_p is compact?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_218992.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO218992

open Filter
open scoped ENNReal Topology

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma realizeCoordinates (hp : 0 < p.toReal) (f : ℕ → X →L[𝕜] 𝕜)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ (x : X) (s : Finset ℕ),
      ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) :
    ∃ T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p, ∀ x i, T x i = f i x := by
  let L : X →ₗ[𝕜] lp (fun _ : ℕ => 𝕜) p :=
    { toFun := fun x => ⟨fun i => f i x, memℓp_gen' (h x)⟩
      map_add' := fun x y => lp.ext (funext fun i => (f i).map_add x y)
      map_smul' := fun c x => lp.ext (funext fun i => (f i).map_smul c x) }
  have hL (x : X) : ‖L x‖ ≤ C * ‖x‖ :=
    lp.norm_le_of_forall_sum_le hp (mul_nonneg hC (norm_nonneg x)) (h x)
  exact ⟨L.mkContinuous C hL, fun _ _ => rfl⟩

lemma uniformOnCompact (hp : 0 < p.toReal) {K : Set (lp (fun _ : ℕ => 𝕜) p)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun N (y : lp (fun _ : ℕ => 𝕜) p) =>
        ∑ i ∈ Finset.range N, ‖y i‖ ^ p.toReal)
      (fun y => ∑' i, ‖y i‖ ^ p.toReal) atTop K := by
  simp_rw [← lp.norm_rpow_eq_tsum hp]
  apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK
  · intro N
    apply Continuous.continuousOn
    apply continuous_finsetSum
    intro i _
    exact (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).continuous.norm.rpow_const
      (fun _ => Or.inr hp.le)
  · intro y _ m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (by intros; positivity)
  · exact (continuous_norm.rpow_const (fun _ => Or.inr hp.le)).continuousOn
  · intro y _
    exact (lp.hasSum_norm hp y).tendsto_sum_nat

lemma forwardDirection (hp : 0 < p.toReal)
    (hcompact : ∀ T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p, IsCompactOperator T)
    (f : ℕ → X →L[𝕜] 𝕜)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : Finset ℕ),
      ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) :
    TendstoUniformlyOn (fun N x => ∑ i ∈ Finset.range N, ‖f i x‖ ^ p.toReal)
      (fun x => ∑' i, ‖f i x‖ ^ p.toReal) atTop (Metric.closedBall 0 1) := by
  obtain ⟨C, hC, hsum⟩ := hf
  obtain ⟨T, hT⟩ := realizeCoordinates hp f hC hsum
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    (hcompact T).isCompact_closure_image_closedBall 1
  have hu := (uniformOnCompact hp hK).comp (T : X → lp (fun _ : ℕ => 𝕜) p)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε] with n hn
  intro x hx
  simpa only [Function.comp_apply, hT] using hn x (subset_closure (Set.mem_image_of_mem T hx))

theorem reverseDirection {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (h : ∀ f : ℕ → X →L[𝕜] 𝕜,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : Finset ℕ),
        ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (C * ‖x‖) ^ p.toReal) →
      TendstoUniformlyOn (fun N x => ∑ i ∈ Finset.range N, ‖f i x‖ ^ p.toReal)
        (fun x => ∑' i, ‖f i x‖ ^ p.toReal) atTop (Metric.closedBall 0 1))
    (T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p) : IsCompactOperator T := by
  classical
  let f (i : ℕ) : X →L[𝕜] 𝕜 := (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) p i).comp T
  have hf (i : ℕ) (x : X) : f i x = T x i := rfl
  have hb (x : X) (s : Finset ℕ) : ∑ i ∈ s, ‖f i x‖ ^ p.toReal ≤ (‖T‖ * ‖x‖) ^ p.toReal := by
    simp only [hf]
    exact (lp.sum_rpow_le_norm_rpow hp (T x) s).trans
      (Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm x) hp.le)
  have hu := Metric.tendstoUniformlyOn_iff.mp (h f ⟨‖T‖, norm_nonneg _, hb⟩)
  let A (i : ℕ) : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p :=
    (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i).comp (f i)
  let S (N : ℕ) := ∑ i ∈ Finset.range N, A i
  have hA (i : ℕ) : IsCompactOperator (A i) :=
    (isCompactOperator_of_locallyCompactSpace_dom (f i)).clm_comp
      (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => 𝕜) p i)
  have hS (N : ℕ) : IsCompactOperator (S N) := by
    induction N with
    | zero =>
      simpa [S] using (isCompactOperator_zero : IsCompactOperator (0 : X → lp (fun _ : ℕ => 𝕜) p))
    | succ N ih =>
      rw [show S (N + 1) = S N + A N from Finset.sum_range_succ A N]
      exact ih.add (hA N)
  refine isCompactOperator_of_tendsto (l := atTop) (F := S) ?_ (Eventually.of_forall hS)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  filter_upwards [hu _ (Real.rpow_pos_of_pos hδ p.toReal)] with N hN
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le ?_) (half_lt_self hε)
  intro x hx
  have hx' : x ∈ Metric.closedBall 0 1 := mem_closedBall_zero_iff.mpr hx.le
  have H := hN x hx'
  simp only [hf, ← lp.norm_rpow_eq_tsum hp (T x), Real.dist_eq] at H
  have hSN : S N x = ∑ i ∈ Finset.range N, lp.single p i (T x i) := by
    simp only [S, A, sum_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply, hf]
  rw [sub_apply, hSN]
  apply le_of_lt
  rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) hδ.le hp,
    lp.norm_compl_sum_single hp (T x) (Finset.range N)]
  exact (le_abs_self _).trans_lt H

end MO218992

theorem OMA.solution : type_of% @OMA.S_mo_218992.main := by
  intro 𝕜 _ X _ _ _ p hp htop
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' htop
  exact ⟨MO218992.forwardDirection hpos, MO218992.reverseDirection hpos⟩
