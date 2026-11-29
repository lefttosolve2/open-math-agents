import OMAStatements.S_mo_235083

open Set Filter Topology TopologicalSpace MeasureTheory

namespace OMA.S_mo_235083

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private def localBound {d : ℕ} {Ω : Set (Space d)} (f : Ω → ℝ)
    (x : Ω) (p : Space d) (ε δ : ℝ) : Prop :=
  ∀ y : Ω, dist y x < δ →
    f y ≤ f x + inner ℝ p (y.val - x.val) + ε * dist y x

private theorem localBound_change {d : ℕ} {Ω : Set (Space d)} {f : Ω → ℝ}
    {x : Ω} {p q : Space d} {ε δ ε' δ' : ℝ}
    (h : localBound f x p ε δ) (hδ : δ' ≤ δ) (hε : ε + ‖p - q‖ ≤ ε') :
    localBound f x q ε' δ' := by
  intro y hy
  have hb := h y (hy.trans_le hδ)
  have hi := real_inner_le_norm (p - q) (y.val - x.val)
  rw [inner_sub_left, ← dist_eq_norm] at hi
  change inner ℝ p (y.val - x.val) - inner ℝ q (y.val - x.val) ≤
    ‖p - q‖ * dist y x at hi
  have he := mul_le_mul_of_nonneg_right hε (dist_nonneg (x := y) (y := x))
  linarith only [hb, hi, he]

/-- A countable description of the points where a supergradient exists. -/
private def good {d : ℕ} {Ω : Set (Space d)} (f : Ω → ℝ) (x : Ω) : Prop :=
  ∃ R : ℕ, ∀ m : ℕ, ∃ i j : ℕ,
    ‖denseSeq (Space d) i‖ ≤ (R : ℝ) ∧
    localBound f x (denseSeq (Space d) i) (scale m) (scale j)

private theorem good_iff {d : ℕ} {Ω : Set (Space d)} {f : Ω → ℝ} (x : Ω) :
    good f x ↔ (superdifferential f x).Nonempty := by
  constructor
  · rintro ⟨R, hR⟩
    choose i j hi hB using hR
    let v : ℕ → Space d := fun m => denseSeq (Space d) (i m)
    have hv (m : ℕ) : v m ∈ Metric.closedBall 0 (R : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right, v] using hi m
    obtain ⟨p, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Space d) (R : ℝ)).isSeqCompact hv
    refine ⟨p, ?_⟩
    intro ε hε
    have ht : Tendsto (scale ∘ φ) atTop (𝓝 0) := by
      have hz : Tendsto scale atTop (𝓝 0) := by
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      exact hz.comp hφ.tendsto_atTop
    have hε' : 0 < ε / 2 := half_pos hε
    have hs : ∀ᶠ k in atTop, scale (φ k) < ε / 2 :=
      ht.eventually (gt_mem_nhds hε')
    have hd : ∀ᶠ k in atTop, ‖v (φ k) - p‖ < ε / 2 := by
      simpa only [Function.comp_apply, ← dist_eq_norm] using
        (Metric.tendsto_nhds.mp hlim (ε / 2) hε')
    obtain ⟨k, hk, hk'⟩ := (hs.and hd).exists
    refine ⟨scale (j (φ k)), scale_pos _, ?_⟩
    exact localBound_change (hB (φ k)) le_rfl (by change scale (φ k) + ‖v (φ k) - p‖ ≤ ε; linarith)
  · rintro ⟨p, hp⟩
    obtain ⟨R, hR⟩ := exists_nat_gt (‖p‖ + 1)
    refine ⟨R, fun m => ?_⟩
    have hm := scale_pos m
    obtain ⟨δ, hδ, hB⟩ := hp (scale m / 2) (half_pos hm)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (Space d)) p
      (min 1 (scale m / 2)) (lt_min zero_lt_one (half_pos hm))
    have hdist : ‖p - denseSeq (Space d) i‖ < min 1 (scale m / 2) := by
      simpa only [dist_eq_norm] using hi
    have hir : ‖denseSeq (Space d) i‖ ≤ (R : ℝ) := calc
      ‖denseSeq (Space d) i‖ ≤ ‖denseSeq (Space d) i - p‖ + ‖p‖ := by
        simpa only [sub_add_cancel] using norm_add_le (denseSeq (Space d) i - p) p
      _ ≤ (R : ℝ) := by
        rw [norm_sub_rev]
        linarith [hdist.trans_le (min_le_left _ _)]
    refine ⟨i, j, hir, localBound_change hB hj.le ?_⟩
    linarith [hdist.trans_le (min_le_right _ _)]

private theorem measurable_localBound {d : ℕ} {Ω : Set (Space d)} {f : Ω → ℝ}
    (hf : Measurable f) [Nonempty Ω] (p : Space d) (ε δ : ℝ) :
    MeasurableSet {x : Ω | localBound f x p ε δ} := by
  let graph : Set (Space d × ℝ) := range fun y : Ω => (y.val, f y)
  let : Nonempty graph := ⟨⟨_, ⟨Classical.choice ‹Nonempty Ω›, rfl⟩⟩⟩
  let g : ℕ → graph := denseSeq graph
  let B (x : Ω) (v : graph) : Prop :=
    δ ≤ dist v.val.1 x.val ∨
      v.val.2 ≤ f x + inner ℝ p (v.val.1 - x.val) + ε * dist v.val.1 x.val
  have hB (x : Ω) : IsClosed {v : graph | B x v} := by
    have hfst : Continuous (fun v : graph => v.val.1) := continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous (fun v : graph => v.val.2) := continuous_snd.comp continuous_subtype_val
    have hd := hfst.dist (continuous_const (y := x.val))
    have hi : Continuous (fun v : graph => inner ℝ p (v.val.1 - x.val)) :=
      continuous_const.inner (hfst.sub continuous_const)
    exact (isClosed_le continuous_const hd).union
      (isClosed_le hsnd ((continuous_const.add hi).add (continuous_const.mul hd)))
  have hBg (n : ℕ) : MeasurableSet {x : Ω | B x (g n)} := by
    have hv : Continuous (fun x : Ω => x.val) := continuous_subtype_val
    have hd := (continuous_const (y := (g n).val.1)).dist hv
    have hi : Continuous (fun x : Ω => inner ℝ p ((g n).val.1 - x.val)) :=
      continuous_const.inner (continuous_const.sub hv)
    exact (measurableSet_le measurable_const hd.measurable).union
      (measurableSet_le measurable_const ((hf.add hi.measurable).add
        (measurable_const.mul hd.measurable)))
  have heq : {x : Ω | localBound f x p ε δ} = ⋂ n : ℕ, {x : Ω | B x (g n)} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx n
      obtain ⟨y, hy⟩ := (g n).property
      change B x (g n)
      unfold B
      rw [← hy]
      exact (le_or_gt δ (dist y x)).imp_right (hx y)
    · intro hx y hy
      have hD : DenseRange g := denseRange_denseSeq graph
      have h := hD.induction_on (p := B x) ⟨(y.val, f y), y, rfl⟩ (hB x) hx
      exact h.resolve_left (not_le_of_gt hy)
  rw [heq]
  exact MeasurableSet.iInter hBg

end OMA.S_mo_235083

/-- Use bounded approximate slopes and a countable dense subset of the graph of `f`.
The slope compactness argument is due to Fedor Petrov (MathOverflow 235083). -/
theorem OMA.solution : type_of% @OMA.S_mo_235083.main := by
  classical
  intro d Ω hΩ hC _ f hf
  let : Nonempty Ω := hC.nonempty.to_subtype
  have hfm : Measurable f := hf.elim Continuous.measurable UpperSemicontinuous.measurable
  have hg : MeasurableSet {x : Ω | OMA.S_mo_235083.good f x} := by
    unfold OMA.S_mo_235083.good
    simp only [ofPred_exists, ofPred_forall, ofPred_and]
    refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
    exact (MeasurableSet.const _).inter (OMA.S_mo_235083.measurable_localBound hfm _ _ _)
  have heq : {x : Ω | OMA.S_mo_235083.superdifferential f x = ∅} =
      {x : Ω | OMA.S_mo_235083.good f x}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, OMA.S_mo_235083.good_iff, not_nonempty_iff_eq_empty]
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe hΩ.measurableSet).measurableSet_image.mpr
    hg.compl).nullMeasurableSet
