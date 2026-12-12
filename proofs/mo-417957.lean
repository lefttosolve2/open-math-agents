import OMAStatements.S_mo_417957
import Mathlib

-- Problem: mo-417957
-- Upstream: https://mathoverflow.net/questions/417957
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate


noncomputable section

namespace OMA.Aux_mo_417957

open OMA.S_mo_417957

private theorem unitBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {r : ℝ} (A : E →ₛₗ[starRingEnd ℂ] F)
    (h : ∀ x, ‖x‖ = 1 → ‖A x‖ ≤ r) (x : E) : ‖A x‖ ≤ r * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℂ := (↑‖x‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c, Complex.norm_real]
  have hn : ‖c • x‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hp.ne']
  have hb := h (c • x) hn
  rw [map_smulₛₗ, norm_smul, RCLike.norm_conj, hc, ← div_eq_inv_mul] at hb
  exact (div_le_iff₀ hp).mp hb

private theorem bound_iff {n : ℕ} (k : D n → H n) (r : ℝ) (hr : 0 ≤ r) :
    Bound k r ↔ ∃ T : X n, Represents k T.val ∧ ‖T‖ ≤ r := by
  constructor
  · intro h
    choose y hy hb using h
    let A : H n →ₛₗ[starRingEnd ℂ] H n :=
      { toFun := y
        map_add' := fun g j => by
          apply Lp.ext
          filter_upwards [hy (g + j), hy g, hy j, Lp.coeFn_add (y g) (y j)] with x hgj hg hj ha
          rw [hgj, ha]
          change coord k (g + j) x = y g x + y j x
          rw [hg, hj]
          exact inner_add_left _ _ _
        map_smul' := fun c g => by
          apply Lp.ext
          filter_upwards [hy (c • g), hy g, Lp.coeFn_smul ((starRingEnd ℂ) c) (y g)] with x hcg hg hs
          rw [hcg, hs]
          change coord k (c • g) x = (starRingEnd ℂ) c • y g x
          rw [hg]
          exact inner_smul_left _ _ _ }
    have hA : ∀ x, ‖A x‖ ≤ r * ‖x‖ := unitBound A hb
    let T : Op n := A.mkContinuous r hA
    have hT : Represents k T := hy
    exact ⟨⟨T, k, hT⟩, hT, A.mkContinuous_norm_le hr hA⟩
  · rintro ⟨T, hT, hb⟩ g
    refine ⟨T.val g, hT g, fun hg => ?_⟩
    exact (T.val.le_opNorm g).trans (by simpa [hg] using hb)

private def testMap {n : ℕ} (g f : H n) : X n →L[ℂ] ℂ :=
  let ev : X n →ₗ[ℂ] H n :=
    { toFun := fun T => T.val g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (innerSL ℂ f).comp (ev.mkContinuous ‖g‖ (fun T => by
    change ‖T.val g‖ ≤ ‖g‖ * ‖T‖
    rw [mul_comm]
    exact T.val.le_opNorm g))

private theorem testMap_bound {n : ℕ} (g f : H n) (hg : ‖g‖ ≤ 1) (hf : ‖f‖ ≤ 1) :
    ∀ T : X n, ‖testMap (n := n) g f T‖ ≤ ‖T‖ := by
  intro T
  change ‖⟪f, T.val g⟫_ℂ‖ ≤ ‖T‖
  calc
    _ ≤ ‖f‖ * ‖T.val g‖ := norm_inner_le_norm _ _
    _ ≤ ‖T.val g‖ := mul_le_of_le_one_left (norm_nonneg _) hf
    _ ≤ ‖T.val‖ * ‖g‖ := T.val.le_opNorm g
    _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hg

private theorem testMap_detect {n : ℕ} (T : X n) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ g f : H n, ‖g‖ ≤ 1 → ‖f‖ ≤ 1 → (testMap (n := n) g f T).re ≤ a) : ‖T‖ ≤ a := by
  change ‖T.val‖ ≤ a
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ha
  intro g hg
  let v := T.val g
  change ‖v‖ ≤ a
  by_cases hv : v = 0
  · simpa [hv] using ha
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := ‖v‖⁻¹
  let f := c • v
  have hf : ‖f‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  have hb := h g f hg.le hf.le
  have he : (testMap (n := n) g f T).re = ‖v‖ := by
    change (⟪c • v, v⟫_ℂ).re = ‖v‖
    rw [inner_smul_left_eq_smul, inner_self_eq_norm_sq_to_K]
    change (c • ((↑‖v‖ : ℂ) ^ 2)).re = ‖v‖
    rw [Complex.smul_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    dsimp [c]
    field_simp
  rwa [he] at hb

private theorem dualBall_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsClosed (dualBall E) := by
  have he : dualBall E =
      {F : E → ℂ | (∀ x y, F (x + y) = F x + F y) ∧
        (∀ (c : ℂ) x, F (c • x) = c • F x) ∧ (∀ x, ‖F x‖ ≤ ‖x‖)} := by
    ext F
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨L.map_add, L.map_smul, fun x => by simpa using L.le_of_opNorm_le hL x⟩
    · rintro ⟨ha, hm, hb⟩
      let L : E →ₗ[ℂ] ℂ := ⟨⟨F, ha⟩, hm⟩
      have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := fun x => by
        change ‖F x‖ ≤ 1 * ‖x‖
        rw [one_mul]
        exact hb x
      exact ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, rfl⟩
  rw [he]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))).inter
    ((isClosed_iInter fun c => isClosed_iInter fun x => isClosed_eq
      (continuous_apply (c • x)) ((continuous_apply x).const_smul c)).inter
      (isClosed_iInter fun x => isClosed_le (continuous_apply x).norm continuous_const))

private theorem dualBall_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Convex ℝ (dualBall E) := by
  let e : (E →L[ℂ] ℂ) →ₗ[ℝ] (E → ℂ) :=
    ((LinearMap.ltoFun ℂ E ℂ ℂ).comp (ContinuousLinearMap.coeLM ℂ)).restrictScalars ℝ
  have he : dualBall E = e '' Metric.closedBall 0 1 := by
    ext F
    simp only [dualBall, Set.mem_ofPred_eq, Set.mem_image, mem_closedBall_zero_iff]
    exact exists_congr fun L => and_congr_right fun _ => eq_comm
  rw [he]
  exact (convex_closedBall (0 : E →L[ℂ] ℂ) 1).linear_image e

private theorem dualBall_eq_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Set (E →L[ℂ] ℂ))
    (hs : ∀ L ∈ s, ∀ x, ‖L x‖ ≤ ‖x‖)
    (hzero : 0 ∈ s)
    (hd : ∀ x a, 0 ≤ a → (∀ L ∈ s, (L x).re ≤ a) → ‖x‖ ≤ a) :
    dualBall E = closure (convexHull ℝ ((fun L : E →L[ℂ] ℂ => (L : E → ℂ)) '' s)) := by
  -- Weak-star continuous linear functionals are evaluations at vectors in E.
  let B := topDualPairing ℂ E
  let W := WeakBilin B
  let : ContinuousSMul ℝ W := IsScalarTower.continuousSMul ℂ
  let e : W →ₗ[ℝ] (E → ℂ) := ((LinearMap.ltoFun ℂ E ℂ ℂ).comp B).restrictScalars ℝ
  have he : Continuous e := WeakBilin.coeFn_continuous B
  let S : Set W := {L | (show E →L[ℂ] ℂ from L) ∈ s}
  have himage : e '' S = (fun L : E →L[ℂ] ℂ => (L : E → ℂ)) '' s := rfl
  change dualBall E = closure (convexHull ℝ _)
  rw [← himage, ← LinearMap.image_convexHull]
  apply Set.Subset.antisymm
  · rintro F ⟨L, hL, rfl⟩
    let l : W := L
    have hl : l ∈ closure (convexHull ℝ S) := by
      by_contra h
      obtain ⟨φ, a, hφ, ha⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
        (convex_convexHull ℝ S).closure isClosed_closure h
      obtain ⟨x, rfl⟩ := B.dualEmbedding_surjective φ
      have ha' (K : E →L[ℂ] ℂ) (hK : K ∈ s) : (K x).re < a :=
        hφ K (subset_closure (subset_convexHull ℝ S hK))
      have hnonneg : 0 ≤ a := by simpa using (ha' 0 hzero).le
      have hx := hd x a hnonneg fun K hK => (ha' K hK).le
      have hlx : ‖L x‖ ≤ ‖x‖ := by simpa using L.le_of_opNorm_le hL x
      change a < (L x).re at ha
      exact ha.not_ge ((RCLike.re_le_norm (L x)).trans (hlx.trans hx))
    exact he.continuousOn.image_closure ⟨l, hl, rfl⟩
  · refine closure_minimal ?_ dualBall_closed
    rw [LinearMap.image_convexHull, himage]
    refine convexHull_min ?_ dualBall_convex
    rintro F ⟨L, hL, rfl⟩
    exact ⟨L, L.opNorm_le_bound zero_le_one (fun x => by simpa using hs L hL x), rfl⟩

private theorem dual_eq (n : ℕ) :
    dualBall (X n) = closure (convexHull ℝ (tests n)) := by
  let s : Set (X n →L[ℂ] ℂ) :=
    {L | ∃ g f : H n, ‖g‖ ≤ 1 ∧ ‖f‖ ≤ 1 ∧ L = testMap (n := n) g f}
  have hs : (fun L : X n →L[ℂ] ℂ => (L : X n → ℂ)) '' s = tests n := by
    ext F
    constructor
    · rintro ⟨L, ⟨g, f, hg, hf, rfl⟩, rfl⟩
      exact ⟨g, f, hg, hf, rfl⟩
    · rintro ⟨g, f, hg, hf, rfl⟩
      exact ⟨testMap (n := n) g f, ⟨g, f, hg, hf, rfl⟩, rfl⟩
  rw [← hs]
  refine @dualBall_eq_closure (X n) (X n).normedAddCommGroup (X n).normedSpace s ?_ ?_ ?_
  · rintro L ⟨g, f, hg, hf, rfl⟩
    exact testMap_bound g f hg hf
  · exact ⟨0, 0, by simp, by simp, by
      apply ContinuousLinearMap.ext
      intro T
      change (0 : ℂ) = ⟪(0 : H n), T.val 0⟫_ℂ
      simp⟩
  · intro T a ha h
    exact testMap_detect T a ha fun g f hg hf =>
      h _ ⟨g, f, hg, hf, rfl⟩

open scoped ENNReal

private theorem truncate_memLp {n : ℕ} {s : Set (D n)} (hs : IsCompact s)
    (f : C(D n, ℂ)) : MemLp (s.indicator f) 2 volume := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let : IsFiniteMeasure ((volume : Measure (D n)).restrict s) :=
    isFiniteMeasure_restrict.mpr hs.measure_lt_top.ne
  rw [memLp_indicator_iff_restrict hs.measurableSet]
  apply MemLp.of_bound f.continuous.aestronglyMeasurable ‖f.restrict s‖
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (D n))) hs.measurableSet] with x hx
  exact (f.restrict s).norm_coe_le_norm ⟨x, hx⟩

private def truncate {n : ℕ} {s : Set (D n)} (hs : IsCompact s) (f : C(D n, ℂ)) : H n :=
  (truncate_memLp hs f).toLp _

private theorem continuous_truncate {n : ℕ} {s : Set (D n)} (hs : IsCompact s) :
    Continuous (truncate hs) := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let C := (volume s : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hs.measure_lt_top.ne).ne
  have hb (f g : C(D n, ℂ)) :
      dist (truncate hs f) (truncate hs g) ≤ dist (f.restrict s) (g.restrict s) * C.toReal := by
    rw [Lp.dist_edist, truncate, truncate, Lp.edist_toLp_toLp]
    change (eLpNorm (fun x => s.indicator f x - s.indicator g x) 2 volume).toReal ≤ _
    rw [← Set.indicator_sub]
    have h := eLpNorm_indicator_sub_le_of_dist_bdd (volume : Measure (D n))
      (p := 2) (by norm_num) hs.measurableSet
      (f := (f : D n → ℂ)) (g := (g : D n → ℂ))
      (c := dist (f.restrict s) (g.restrict s)) dist_nonneg
      (fun x hx => by
        rw [dist_eq_norm, dist_eq_norm]
        exact ((f - g).restrict s).norm_coe_le_norm ⟨x, hx⟩)
    have htop : ENNReal.ofReal (dist (f.restrict s) (g.restrict s)) * C ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
    change (eLpNorm (s.indicator ((f : D n → ℂ) - (g : D n → ℂ))) 2 volume).toReal ≤ _
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg] using
      ENNReal.toReal_mono htop h
  rw [continuous_iff_continuousAt]
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hcont : Continuous fun g : C(D n, ℂ) =>
      dist (g.restrict s) (f.restrict s) * C.toReal :=
    ((ContinuousMap.continuous_restrict s).dist continuous_const).mul continuous_const
  have hlim := hcont.continuousAt (x := f)
  simp only [ContinuousAt, dist_self, zero_mul] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (fun g => hb g f) hlim

private theorem separable_H (n : ℕ) : TopologicalSpace.SeparableSpace (H n) := by
  -- Compactly supported continuous functions lie in the union of the truncated ranges.
  let s (m : ℕ) := Metric.closedBall (0 : D n) (m : ℝ)
  let A (m : ℕ) := Set.range (truncate (isCompact_closedBall (0 : D n) (m : ℝ)))
  have hs : TopologicalSpace.IsSeparable (⋃ m, A m) :=
    TopologicalSpace.IsSeparable.iUnion fun m =>
      TopologicalSpace.isSeparable_range (continuous_truncate (s := s m) (isCompact_closedBall _ _))
  have hd : Dense (⋃ m, A m) := by
    apply EMetric.dense_iff.mpr
    intro f ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨g, hg, hfg, hc, hp⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ.ne'
    obtain ⟨r, hr⟩ := hg.isBounded.subset_ball (0 : D n)
    obtain ⟨m, hm⟩ := exists_nat_ge r
    have hg' : Function.support g ⊆ s m :=
      (subset_tsupport g).trans (hr.trans
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hm)))
    let G : C(D n, ℂ) := ⟨g, hc⟩
    have ht : truncate (isCompact_closedBall (0 : D n) (m : ℝ)) G = hp.toLp g := by
      apply Lp.ext
      refine ((truncate_memLp (isCompact_closedBall (0 : D n) (m : ℝ)) G).coeFn_toLp).trans ?_
      change (s m).indicator g =ᵐ[volume] _
      rw [Set.indicator_eq_self.mpr hg']
      exact hp.coeFn_toLp.symm
    refine ⟨hp.toLp g, ?_, Set.mem_iUnion.mpr ⟨m, G, ht⟩⟩
    change edist (hp.toLp g) f < ε
    rw [edist_comm, ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]
    exact hfg.trans_lt hδε
  exact hd.isSeparable_iff.mp hs

private theorem represents_unique {n : ℕ} (k l : D n → H n) (T U : X n)
    (hk : Represents k T.val) (hl : Represents l U.val) :
    T = U ↔ k =ᵐ[volume] l := by
  constructor
  · rintro rfl
    let := separable_H n
    have h (g : H n) : (fun x => ⟪g, k x - l x⟫_ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hk g, hl g] with x hx hy
      change T.val g x = ⟪g, k x⟫_ℂ at hx
      change T.val g x = ⟪g, l x⟫_ℂ at hy
      exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (hx.symm.trans hy))
    filter_upwards [ae_eq_zero_of_forall_inner h] with x hx
    exact sub_eq_zero.mp hx
  · intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    filter_upwards [hk g, hl g, h] with x hx hy he
    exact hx.trans ((congrArg (fun v => ⟪g, v⟫_ℂ) he).trans hy.symm)

end OMA.Aux_mo_417957

theorem OMA.solution : type_of% @OMA.S_mo_417957.main := by
  intro n
  exact ⟨OMA.Aux_mo_417957.bound_iff, OMA.Aux_mo_417957.represents_unique, OMA.Aux_mo_417957.dual_eq n⟩
