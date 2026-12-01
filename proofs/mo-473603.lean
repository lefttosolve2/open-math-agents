import OMAStatements.S_mo_473603
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Function Set Filter MeasureTheory Bundle Manifold OMA.S_mo_473603
open scoped ENNReal NNReal Topology ContDiff

/-- In dimension zero the chart measure condition forces a nonzero measure, and
all differentials vanish. -/
private theorem zero_dim {M : Type} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Model 0) M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model 0) x)]
    [MeasurableSpace M] (μ : Measure M) (hμ : HasVolumeNullSets (n := 0) μ)
    (f : M → ℝ) : ¬ (∀ᵐ x ∂μ, ‖mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x‖ = 1) := by
  have hn : μ ≠ 0 := by
    intro h
    let x : M := Classical.choice inferInstance
    let c := chartAt (Model 0) x
    have hc : volume.restrict c.target ≪ (0 : Measure (Model 0)) := by
      simpa [h, c] using (hμ x).2
    have hz : (volume.restrict c.target) univ = 0 := hc (by simp)
    rw [Measure.restrict_apply_univ] at hz
    exact (c.open_target.measure_pos volume ⟨c x, c.map_source (mem_chart_source _ _)⟩).ne' hz
  have hn' (x : M) : ‖mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x‖ = 0 := by
    suffices mfderiv 𝓘(ℝ, Model 0) 𝓘(ℝ, ℝ) f x = 0 by rw [this, ContinuousLinearMap.opNorm_zero]
    ext v
    have : Subsingleton (TangentSpace 𝓘(ℝ, Model 0) x) :=
      inferInstanceAs (Subsingleton (Model 0))
    rw [Subsingleton.elim v 0]
    simp
  intro hf
  have he : ∀ᵐ x ∂μ, False := hf.mono fun x hx => zero_ne_one ((hn' x).symm.trans hx)
  exact hn (Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using he))

/-- A Lebesgue-conull meagre set supplies a positive-measure closed nowhere dense
piece inside any nonempty open set. -/
private theorem closed_piece {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ K ⊆ U, IsClosed K ∧ IsNowhereDense K ∧ 0 < volume K := by
  obtain ⟨S, hS, T, hT, hd⟩ := Filter.disjoint_iff.mp Real.disjoint_residual_ae
  obtain ⟨C, hC, hc, hcov⟩ := isMeagre_iff_countable_union_isNowhereDense.mp
    (show IsMeagre Sᶜ by simpa [IsMeagre] using hS)
  have : Countable C := hc
  let K (i : C) := closure i.1
  obtain ⟨a, ha⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hsub : Metric.closedBall a (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hpos := Metric.measure_ball_pos volume a (show 0 < r / 2 by positivity)
  have he : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ⋃ i, K i := by
    filter_upwards [hT] with x hx
    have H : x ∈ Sᶜ := fun hs => Set.disjoint_left.mp hd hs hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp (hcov H)
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, subset_closure hxt⟩
  have hsome : ∃ i : C, 0 < volume (Metric.closedBall a (r / 2) ∩ K i) := by
    by_contra! h
    have hz : volume (⋃ i : C, Metric.closedBall a (r / 2) ∩ K i) = 0 :=
      measure_iUnion_null fun i => le_antisymm (h i) bot_le
    rw [← inter_iUnion] at hz
    have H : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Metric.closedBall a (r / 2) ∩ ⋃ i, K i := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
    have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Metric.closedBall a (r / 2) :=
      (H.and he).mono fun _ ⟨h₁, h₂⟩ h₃ => h₁ ⟨h₃, h₂⟩
    rw [ae_iff] at hn
    simp only [not_not, ofPred_mem_eq] at hn
    exact hpos.ne' (measure_mono_null Metric.ball_subset_closedBall hn)
  obtain ⟨i, hi⟩ := hsome
  exact ⟨_, inter_subset_left.trans hsub, Metric.isClosed_closedBall.inter isClosed_closure,
    (hC i i.2).closure.mono inter_subset_right, hi⟩

private theorem pieces {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hneU : U.Nonempty) (hneV : V.Nonempty) :
    ∃ K ⊆ U, ∃ L ⊆ V, IsClosed K ∧ IsClosed L ∧ IsNowhereDense K ∧
      IsNowhereDense L ∧ 0 < volume K ∧ 0 < volume L := by
  obtain ⟨K, hKU, hcK, hnK, hpK⟩ := closed_piece hU hneU
  obtain ⟨L, hLV, hcL, hnL, hpL⟩ := closed_piece hV hneV
  exact ⟨K, hKU, L, hLV, hcK, hcL, hnK, hnL, hpK, hpL⟩

/-- In each countable basis open set, reserve two pieces disjoint from all earlier
pieces. The union of the first pieces and its complement then both meet every
interval in positive measure. -/
private theorem split_volume :
    ∃ S : Set ℝ, MeasurableSet S ∧ ∀ a b, a < b →
      0 < volume (Ioc a b ∩ S) ∧ 0 < volume (Ioc a b ∩ Sᶜ) := by
  classical
  obtain ⟨B, hcB, hnB, hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  obtain ⟨U, hU⟩ := hcB.exists_eq_range (by
    obtain ⟨V, hV, -⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
    exact ⟨V, hV⟩)
  have hu (i : ℕ) : IsOpen (U i) ∧ (U i).Nonempty := by
    have hi : U i ∈ B := hU ▸ mem_range_self i
    exact ⟨hB.isOpen hi, nonempty_iff_ne_empty.mpr fun h => hnB (h ▸ hi)⟩
  let F := {C : Set ℝ // IsClosed C ∧ Dense Cᶜ}
  have step (i : ℕ) (C : F) :
      ∃ K L : F, K.1 ⊆ U i ∩ C.1ᶜ ∧ L.1 ⊆ U i ∩ C.1ᶜ ∧
        Disjoint K.1 L.1 ∧ 0 < volume K.1 ∧ 0 < volume L.1 := by
    have hv : IsOpen (U i ∩ C.1ᶜ) := (hu i).1.inter C.2.1.isOpen_compl
    obtain ⟨a, ha, hac⟩ := C.2.2.inter_open_nonempty (U i) (hu i).1 (hu i).2
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hv a ⟨ha, hac⟩
    have h₁ : Ioo (a - r) a ⊆ U i ∩ C.1ᶜ := by
      intro x hx
      apply hrsub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₂ : Ioo a (a + r) ⊆ U i ∩ C.1ᶜ := by
      intro x hx
      apply hrsub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨K, hK, L, hL, hcK, hcL, hnK, hnL, hpK, hpL⟩ :=
      pieces (U := Ioo (a - r) a) (V := Ioo a (a + r)) isOpen_Ioo isOpen_Ioo
        (nonempty_Ioo.mpr (by linarith)) (nonempty_Ioo.mpr (by linarith))
    exact ⟨⟨K, hcK,
        (isClosed_isNowhereDense_iff_compl.mp ⟨hcK, hnK⟩).2⟩,
      ⟨L, hcL, (isClosed_isNowhereDense_iff_compl.mp ⟨hcL, hnL⟩).2⟩,
      hK.trans h₁, hL.trans h₂, Set.disjoint_left.mpr fun x hx hy =>
        (hK hx).2.not_ge (hL hy).1.le, hpK, hpL⟩
  choose K L hsK hsL hd hposK hposL using step
  let C : ℕ → F := fun i => Nat.rec ⟨∅, isClosed_empty, by simp⟩
    (fun j D =>
      ⟨D.1 ∪ ((K j D).1 ∪ (L j D).1), D.2.1.union ((K j D).2.1.union (L j D).2.1),
        by
          simp only [compl_union]
          exact D.2.2.inter_of_Gδ D.2.1.isOpen_compl.isGδ
            (((K j D).2.1.isOpen_compl).inter ((L j D).2.1.isOpen_compl)).isGδ
            ((K j D).2.2.inter_of_Gδ (K j D).2.1.isOpen_compl.isGδ
              (L j D).2.1.isOpen_compl.isGδ (L j D).2.2)⟩) i
  have monoC : Monotone fun i => (C i).1 := monotone_nat_of_le_succ fun i =>
    (subset_union_left : (C i).1 ⊆ (C i).1 ∪ _)
  let S := ⋃ i, (K i (C i)).1
  have hdis (i j : ℕ) : Disjoint (K i (C i)).1 (L j (C j)).1 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Set.disjoint_left.mpr fun x hx hy =>
        (hsL j (C j) hy).2 (monoC (Nat.succ_le_of_lt hij)
          (show x ∈ (C (i + 1)).1 from Or.inr (Or.inl hx)))
    · exact hd i (C i)
    · exact Set.disjoint_left.mpr fun x hx hy =>
        (hsK i (C i) hx).2 (monoC (Nat.succ_le_of_lt hij)
          (show x ∈ (C (j + 1)).1 from Or.inr (Or.inr hy)))
  refine ⟨S, MeasurableSet.iUnion fun i => (K i (C i)).2.1.measurableSet, ?_⟩
  intro a b hab
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  obtain ⟨V, hV, -, hsub⟩ := hB.exists_subset_of_mem_open hx isOpen_Ioo
  rw [hU] at hV
  obtain ⟨i, rfl⟩ := hV
  refine ⟨(hposK i (C i)).trans_le (measure_mono fun x hx => ?_),
    (hposL i (C i)).trans_le (measure_mono fun x hx => ?_)⟩
  · exact ⟨Ioo_subset_Ioc_self (hsub (hsK i (C i) hx).1), mem_iUnion.mpr ⟨i, hx⟩⟩
  · exact ⟨Ioo_subset_Ioc_self (hsub (hsL i (C i) hx).1), fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hdis j i) hj hx⟩

/-- Integrate the difference of the two indicator functions. Both signs occur
on positive-measure subsets of each interval, so the absolute increment is
strictly less than the interval length. -/
private theorem scalar_contraction :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      (∀ a b, a ≠ b → |g a - g b| < |a - b|) ∧
      ∀ᵐ a ∂(volume : Measure ℝ), HasDerivAt g (deriv g a) a ∧ |deriv g a| = 1 := by
  obtain ⟨S, hS, hsplit⟩ := split_volume
  let h (s : Set ℝ) : ℝ → ℝ := s.indicator (fun _ => 1)
  have hl (s : Set ℝ) (hs : MeasurableSet s) : LocallyIntegrable (h s) volume :=
    locallyIntegrable_iff.mpr fun k hk =>
      ((locallyIntegrable_const (1 : ℝ)).integrableOn_isCompact hk).indicator hs
  have hi (s : Set ℝ) (hs : MeasurableSet s) (a b : ℝ) :
      IntervalIntegrable (h s) volume a b :=
    intervalIntegrable_iff.mpr
      (((hl s hs).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let F (s : Set ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, h s t
  let g (x : ℝ) := F S x - F Sᶜ x
  have hadd (x : ℝ) : h S x + h Sᶜ x = 1 := by
    by_cases hx : x ∈ S <;> simp [h, hx]
  have hpos (s : Set ℝ) (hs : MeasurableSet s) {a b : ℝ} (hab : a < b)
      (hp : 0 < volume (Ioc a b ∩ s)) : 0 < ∫ t in a..b, h s t := by
    rw [intervalIntegral.integral_of_le hab.le]
    simp only [h, integral_indicator hs, integral_const, measureReal_restrict_apply_univ,
      Measure.restrict_restrict hs, smul_eq_mul, mul_one]
    rw [Measure.real, inter_comm]
    exact ENNReal.toReal_pos hp.ne' (ne_top_of_le_ne_top measure_Ioc_lt_top.ne
      (measure_mono inter_subset_left))
  have hslt (a b : ℝ) (hab : a < b) : |g a - g b| < b - a := by
    have H (s : Set ℝ) (hs : MeasurableSet s) :
        F s b = F s a + ∫ t in a..b, h s t :=
      (intervalIntegral.integral_add_adjacent_intervals (hi s hs 0 a) (hi s hs a b)).symm
    have hsum : (∫ t in a..b, h S t) + (∫ t in a..b, h Sᶜ t) = b - a := by
      rw [← intervalIntegral.integral_add (hi S hS a b) (hi Sᶜ hS.compl a b)]
      simp [hadd]
    have hp := hpos S hS hab (hsplit a b hab).1
    have hq := hpos Sᶜ hS.compl hab (hsplit a b hab).2
    rw [abs_lt]
    dsimp only [g]
    rw [H S hS, H Sᶜ hS.compl]
    constructor <;> linarith
  have hstrict (a b : ℝ) (hne : a ≠ b) : |g a - g b| < |a - b| := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · simpa [abs_of_neg (sub_neg.mpr hab)] using hslt a b hab
    · simpa [abs_sub_comm (g a) (g b), abs_of_pos (sub_pos.mpr hba)] using hslt b a hba
  refine ⟨g, LipschitzWith.of_dist_le_mul fun a b => ?_, hstrict, ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · simp
    · simpa [Real.dist_eq] using (hstrict a b hab).le
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hl S hS),
      LocallyIntegrable.ae_hasDerivAt_integral (hl Sᶜ hS.compl)]
      with x hx hy
    have hd : HasDerivAt g (h S x - h Sᶜ x) x := (hx 0).sub (hy 0)
    rw [hd.deriv]
    exact ⟨hd, by by_cases hs : x ∈ S <;> simp [h, hs]⟩

private noncomputable abbrev modelCorners (n : ℕ) := 𝓘(ℝ, Model n)

private abbrev preferredChart (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (x : M) :=
  chartAt (Model n) x

section Geometry

variable {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Model n) M]
variable [hManifold : IsManifold 𝓘(ℝ, Model n) ∞ M]
  [hBundle : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
  [hSmooth : IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
    (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
  [hR : IsRiemannianManifold 𝓘(ℝ, Model n) M]

local instance : IsContinuousRiemannianBundle (Model n)
    (fun x : M => TangentSpace 𝓘(ℝ, Model n) x) := by
  obtain ⟨g, hg, he⟩ := IsContMDiffRiemannianBundle.exists_contMDiff
    (IB := 𝓘(ℝ, Model n)) (n := ∞) (F := Model n)
    (E := fun x : M => TangentSpace 𝓘(ℝ, Model n) x)
  exact ⟨⟨g, hg.continuous, he⟩⟩

variable (n) in
private noncomputable abbrev chartFrame (x : M) :=
  trivializationAt (Model n) (TangentSpace (modelCorners n)) x

variable (n) in
private noncomputable abbrev chartLinear (x y : M) :=
  Trivialization.continuousLinearMapAt ℝ (chartFrame n x) y

variable (n) in
private noncomputable abbrev chartLinearInv (x y : M) :=
  Trivialization.symmL ℝ (chartFrame n x) y

omit hBundle hSmooth hR in
private lemma chart_base (x : M) : (chartFrame n x).baseSet = (preferredChart n x).source :=
  TangentBundle.trivializationAt_baseSet x

omit hBundle hSmooth hR in
private lemma chart_mdiff (x : M) :
    ContMDiffOn (modelCorners n) (modelCorners n) 1 (preferredChart n x) (preferredChart n x).source := by
  simpa only [extChartAt_source, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
    using (contMDiffOn_extChartAt (I := (modelCorners n)) (n := (1 : ℕ∞ω)) (x := x))

omit hBundle hSmooth hR in
private lemma inv_chart_mdiff (x : M) :
    ContMDiffOn (modelCorners n) (modelCorners n) 1 (preferredChart n x).symm (preferredChart n x).target := by
  simpa only [extChartAt_target, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
    preimage_id, modelWithCornersSelf_coe, range_id, inter_univ] using
    (contMDiffOn_extChartAt_symm (I := modelCorners n) (n := (1 : ℕ∞ω)) x)

omit hBundle hSmooth hR in
private lemma chart_mfderiv {x y : M} (hy : y ∈ (preferredChart n x).source) :
    chartLinear n x y = mfderiv (modelCorners n) (modelCorners n) (preferredChart n x) y :=
  TangentBundle.continuousLinearMapAt_trivializationAt hy

omit hBundle hSmooth hR in
private lemma inv_chart_mfderiv {x : M} {u : (Model n)} (hu : u ∈ (preferredChart n x).target) :
    chartLinearInv n x ((preferredChart n x).symm u) = mfderiv (modelCorners n) (modelCorners n) (preferredChart n x).symm u := by
  have H := TangentBundle.symmL_trivializationAt
    (I := (modelCorners n)) ((preferredChart n x).map_target hu)
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at H
  rw [(preferredChart n x).right_inv hu] at H
  exact H

omit hManifold hSmooth in
private lemma manifold_edist (x y : M) : edist x y = riemannianEDist (modelCorners n) x y :=
  IsRiemannianManifold.out (I := (modelCorners n)) x y

omit hSmooth in
/-- The pullback of a line segment bounds the intrinsic distance from above. -/
private lemma inv_chart_dist {x : M} {U : Set (Model n)} (hUc : Convex ℝ U)
    (hU : U ⊆ (preferredChart n x).target) {r : ℝ≥0}
    (hr : ∀ z ∈ U, ‖(chartLinearInv n x ((preferredChart n x).symm z)) ∘L (chartLinear n x x)‖ ≤ (r : ℝ))
    {u v : (Model n)} (hu : u ∈ U) (hv : v ∈ U) :
    edist ((preferredChart n x).symm u) ((preferredChart n x).symm v) ≤ r * ‖chartLinearInv n x x (v - u)‖ₑ := by
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := (preferredChart n x).symm ∘ η
  have hη : MapsTo η (Icc 0 1) U := by
    change Icc 0 1 ⊆ η ⁻¹' U
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact hUc.segment_subset hu hv
  have hηs : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners n) 1 η (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners n) 1 γ (Icc 0 1) :=
    (inv_chart_mdiff x).comp hηs (fun _ ht => hU (hη ht))
  rw [manifold_edist (n := n)]
  refine (riemannianEDist_le_pathELength hγ ?_ ?_ zero_le_one).trans ?_
  · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) γ (Icc 0 1) t 1‖ₑ ≤ r * ‖chartLinearInv n x x (v - u)‖ₑ := by
    have huq := uniqueDiffOn_Icc zero_lt_one t ht
    have hηd : mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) η (Icc 0 1) t 1 = v - u := by
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv huq η.differentiableAt]
      rw [η.fderiv]
      change (AffineMap.lineMap (k := ℝ) u v).linear (1 : ℝ) = v - u
      simp [AffineMap.lineMap_linear]
    have hD : mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) γ (Icc 0 1) t =
        (mfderiv (modelCorners n) (modelCorners n) (preferredChart n x).symm (η t)) ∘L
          (mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) η (Icc 0 1) t) :=
      mfderiv_comp_mfderivWithin t
        (((inv_chart_mdiff x (η t) (hU (hη ht))).contMDiffAt
          ((preferredChart n x).open_target.mem_nhds (hU (hη ht)))).mdifferentiableAt one_ne_zero)
        (hηs.mdifferentiableOn one_ne_zero t ht)
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr huq)
    rw [hD]
    change ‖(mfderiv (modelCorners n) (modelCorners n) (preferredChart n x).symm (η t))
      (mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) η (Icc 0 1) t 1)‖ₑ ≤ _
    rw [hηd, ← inv_chart_mfderiv (hU (hη ht))]
    have hAx : chartLinear n x x (chartLinearInv n x x (v - u)) = v - u :=
      (chartFrame n x).continuousLinearMapAt_symmL (by simp) _
    conv_lhs => rw [← hAx]
    change ‖((chartLinearInv n x ((preferredChart n x).symm (η t))) ∘L (chartLinear n x x)) (chartLinearInv n x x (v - u))‖ₑ ≤ _
    apply (ContinuousLinearMap.le_opENorm _ _).trans
    gcongr
    exact_mod_cast hr (η t) (hη ht)
  refine (setLIntegral_mono' measurableSet_Icc hpt).trans ?_
  simp

private lemma inv_chart_ball (x : M) {r : ℝ≥0} (hr : 1 < r) :
    ∃ δ > 0, Metric.ball (preferredChart n x x) δ ⊆ (preferredChart n x).target ∧
      ∀ u ∈ Metric.ball (preferredChart n x x) δ, ∀ v ∈ Metric.ball (preferredChart n x x) δ,
        edist ((preferredChart n x).symm u) ((preferredChart n x).symm v) ≤ r * ‖chartLinearInv n x x (v - u)‖ₑ := by
  have h := eventually_norm_symmL_trivializationAt_comp_self_lt (Model n) (TangentSpace (modelCorners n)) x
    (show (1 : ℝ) < r by exact_mod_cast hr)
  have hc : ContinuousAt (preferredChart n x).symm (preferredChart n x x) :=
    (preferredChart n x).continuousAt_symm ((preferredChart n x).map_source (mem_chart_source (Model n) x))
  have he : ∀ᶠ u in 𝓝 (preferredChart n x x), u ∈ (preferredChart n x).target ∧
      ‖(chartLinearInv n x ((preferredChart n x).symm u)) ∘L (chartLinear n x x)‖ < (r : ℝ) := by
    have hc' : Tendsto (preferredChart n x).symm (𝓝 (preferredChart n x x)) (𝓝 x) := by
      simpa only [(preferredChart n x).left_inv (mem_chart_source (Model n) x)] using hc.tendsto
    have ht : ∀ᶠ u in 𝓝 (preferredChart n x x), u ∈ (preferredChart n x).target :=
      (preferredChart n x).open_target.mem_nhds ((preferredChart n x).map_source (mem_chart_source (Model n) x))
    exact ht.and (hc'.eventually h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, fun u hu => (hball hu).1, fun u hu v hv => ?_⟩
  exact inv_chart_dist (convex_ball _ _) (fun z hz => (hball hz).1)
    (fun z hz => (hball hz).2.le) hu hv


omit hSmooth hR in
/-- Expressing a path in coordinates with the norm at the chart center bounds
its endpoint displacement by its length times the distortion bound. -/
private lemma chart_dist_le_length {x : M} {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners n) 1 γ (Icc 0 1))
    (hγc : MapsTo γ (Icc 0 1) (preferredChart n x).source) (r : ℝ≥0)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ‖(chartLinearInv n x x) ∘L (chartLinear n x (γ t))‖ ≤ (r : ℝ)) :
    ‖chartLinearInv n x x (preferredChart n x (γ 1) - preferredChart n x (γ 0))‖ₑ ≤ r * pathELength (modelCorners n) γ 0 1 := by
  let η : ℝ → (Model n) := (preferredChart n x) ∘ γ
  let ζ : ℝ → TangentSpace (modelCorners n) x := chartLinearInv n x x ∘ η
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners n) 1 η (Icc 0 1) :=
    (chart_mdiff x).comp hγ hγc
  have hη' : ContDiffOn ℝ 1 η (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hη
  have hζ : ContDiffOn ℝ 1 ζ (Icc 0 1) :=
    (chartLinearInv n x x).contDiff.comp_contDiffOn hη'
  rw [map_sub]
  change ‖ζ 1 - ζ 0‖ₑ ≤ _
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hζ zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have hD : fderivWithin ℝ η (Icc 0 1) t =
      (chartLinear n x (γ t)) ∘L (mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) γ (Icc 0 1) t) := by
    rw [← mfderivWithin_eq_fderivWithin, chart_mfderiv (hγc ht)]
    apply mfderiv_comp_mfderivWithin
    · exact ((chart_mdiff x (γ t) (hγc ht)).contMDiffAt
        ((preferredChart n x).open_source.mem_nhds (hγc ht))).mdifferentiableAt one_ne_zero
    · exact hγ.mdifferentiableOn one_ne_zero t ht
    · exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu
  have hz : fderivWithin ℝ ζ (Icc 0 1) t = (chartLinearInv n x x) ∘L fderivWithin ℝ η (Icc 0 1) t :=
    ((chartLinearInv n x x).hasFDerivAt.comp_hasFDerivWithinAt t
      ((hη'.differentiableOn one_ne_zero t ht).hasFDerivWithinAt)).fderivWithin hu
  rw [derivWithin, hz, hD]
  change ‖(chartLinearInv n x x ∘L chartLinear n x (γ t))
    (mfderivWithin 𝓘(ℝ, ℝ) (modelCorners n) γ (Icc 0 1) t 1)‖ₑ ≤ _
  refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
  gcongr
  exact_mod_cast hr t ht

omit hManifold hSmooth in
private lemma subpath_edist {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners n) 1 γ (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ pathELength (modelCorners n) γ a b := by
  rw [manifold_edist (n := n)]
  exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc ha hb)) rfl rfl hab

/-- A sufficiently short path starting at the chart center stays in the region
where the coordinate distortion is controlled. -/
private lemma chart_dist_eventually (x : M) {r : ℝ≥0} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ‖chartLinearInv n x x (preferredChart n x y - preferredChart n x x)‖ ≤ r * dist x y := by
  have h := eventually_norm_symmL_trivializationAt_self_comp_lt (Model n) (TangentSpace (modelCorners n)) x
    (show (1 : ℝ) < r by exact_mod_cast hr)
  have hc : ∀ᶠ y in 𝓝 x, y ∈ (preferredChart n x).source :=
    (preferredChart n x).open_source.mem_nhds (mem_chart_source (Model n) x)
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.mp (hc.and h)
  have he : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x δ := Metric.ball_mem_nhds x hδ
  refine he.mono fun y hy => ?_
  have hd : dist x y < δ := by simpa [dist_comm] using hy
  have hbound : ‖chartLinearInv n x x (preferredChart n x y - preferredChart n x x)‖ₑ ≤ r * edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro w hw
    have hrp : (0 : ℝ≥0∞) < r := by exact_mod_cast (zero_lt_one.trans hr)
    have hwd : edist x y < w / r :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hrp.ne') (by simp)).mpr (by simpa [mul_comm] using hw)
    have hds : edist x y < ENNReal.ofReal δ :=
      by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ]
    have hshort : riemannianEDist (modelCorners n) x y < min (ENNReal.ofReal δ) (w / r) := by
      simpa only [← manifold_edist (n := n) x y, lt_min_iff] using And.intro hds hwd
    obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hshort
    have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        γ t ∈ (preferredChart n x).source ∧ ‖(chartLinearInv n x x) ∘L (chartLinear n x (γ t))‖ < (r : ℝ) := by
      apply hgood
      rw [dist_comm]
      have h' := (subpath_edist hγ le_rfl ht.2 ht.1).trans
        (pathELength_mono (I := (modelCorners n)) (γ := γ) le_rfl ht.2)
      rw [h0] at h'
      have hlt : edist x (γ t) < ENNReal.ofReal δ := h'.trans_lt (hlen.trans_le (min_le_left _ _))
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
    have h' := chart_dist_le_length hγ (fun t ht => (hg t ht).1) r (fun t ht => (hg t ht).2.le)
    rw [h0, h1] at h'
    refine h'.trans ?_
    have hw' : pathELength (modelCorners n) γ 0 1 < w / r := hlen.trans_le (min_le_right _ _)
    have hprod : pathELength (modelCorners n) γ 0 1 * r < w :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hrp.ne') (by simp)).mp hw'
    simpa [mul_comm] using hprod.le
  have H := ENNReal.toReal_mono (by finiteness) hbound
  simpa only [edist_dist, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm,
    ENNReal.toReal_ofReal dist_nonneg] using H

omit hManifold hSmooth in
include hR in
/-- A nearly minimizing path toward the base point has an intermediate point on
any sufficiently small sphere, yielding a distance decrement arbitrarily close
to the sphere radius. -/
private lemma distance_near_slope (p x : M) (hx : x ≠ p) {k : ℝ} (hk : k < 1) :
    ¬ (∀ᶠ y in 𝓝 x, |dist y p - dist x p| ≤ k * dist x y) := by
  intro H
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp H
  have hxp : 0 < dist x p := dist_pos.mpr hx
  let s := min (δ / 2) (dist x p / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsxp : s < dist x p := (min_le_right _ _).trans_lt (by linarith)
  have he : edist x p < ENNReal.ofReal (dist x p + (1 - k) * s) := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith [mul_pos (sub_pos.mpr hk) hs]
  rw [manifold_edist (n := n)] at he
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt he
  have hcont : ContinuousOn (fun t => dist x (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.dist continuous_id).continuousOn.comp hγ.continuousOn (mapsTo_univ _ _)
  have hi : s ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [h0, h1, dist_self]
    exact ⟨hs.le, hsxp.le⟩
  obtain ⟨t, ht, ht'⟩ := (intermediate_value_Icc zero_le_one hcont) hi
  have hdist : dist x (γ t) = s := ht'
  have hB := hsmall (y := γ t) (by rwa [dist_comm, hdist])
  have h₀ := subpath_edist hγ le_rfl ht.2 ht.1
  have h₁ := subpath_edist hγ ht.1 le_rfl ht.2
  rw [h0, edist_dist, hdist] at h₀
  rw [h1, edist_dist] at h₁
  have htogether := add_le_add h₀ h₁
  rw [pathELength_add ht.1 ht.2, ← ENNReal.ofReal_add hs.le dist_nonneg] at htogether
  have hlt := htogether.trans_lt hlen
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  rw [hdist, abs_le] at hB
  linarith [hB.1]


omit hSmooth hR in
/-- The derivative of the inverse chart, normalized by the tangent frame at
the center, is the identity there. -/
private lemma normalized_derivative {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) f x) :
    HasFDerivAt (fun w : TangentSpace (modelCorners n) x => f ((preferredChart n x).symm (chartLinear n x x w)))
      (mfderiv (modelCorners n) 𝓘(ℝ, ℝ) f x) (chartLinearInv n x x (preferredChart n x x)) := by
  let ψ : TangentSpace (modelCorners n) x → M := (preferredChart n x).symm ∘ chartLinear n x x
  let w₀ : TangentSpace (modelCorners n) x := chartLinearInv n x x (preferredChart n x x)
  have hx : x ∈ (preferredChart n x).source := mem_chart_source (Model n) x
  have hb : x ∈ (chartFrame n x).baseSet := by rwa [chart_base]
  have hw : chartLinear n x x w₀ = preferredChart n x x := (chartFrame n x).continuousLinearMapAt_symmL hb _
  have he : ψ w₀ = x := by simp only [ψ, comp_apply, hw, (preferredChart n x).left_inv hx]
  have hc : chartLinear n x x w₀ ∈ (preferredChart n x).target := hw ▸ (preferredChart n x).map_source hx
  have hci : MDifferentiableAt (modelCorners n) (modelCorners n) (preferredChart n x).symm (chartLinear n x x w₀) :=
    ((inv_chart_mdiff x _ hc).contMDiffAt ((preferredChart n x).open_target.mem_nhds hc)).mdifferentiableAt
      one_ne_zero
  have hA : MDifferentiableAt 𝓘(ℝ, TangentSpace (modelCorners n) x) (modelCorners n) (chartLinear n x x) w₀ :=
    (chartLinear n x x).differentiableAt.mdifferentiableAt
  have hψ : MDifferentiableAt 𝓘(ℝ, TangentSpace (modelCorners n) x) (modelCorners n) ψ w₀ := hci.comp w₀ hA
  have hdψ : mfderiv 𝓘(ℝ, TangentSpace (modelCorners n) x) (modelCorners n) ψ w₀ =
      ContinuousLinearMap.id ℝ (TangentSpace (modelCorners n) x) := by
    change mfderiv 𝓘(ℝ, TangentSpace (modelCorners n) x) (modelCorners n) ((preferredChart n x).symm ∘ chartLinear n x x) w₀ = _
    rw [mfderiv_comp w₀ hci hA, ← inv_chart_mfderiv hc]
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    ext v
    change chartLinearInv n x (ψ w₀) (chartLinear n x x v) = v
    rw [he]
    exact (chartFrame n x).symmL_continuousLinearMapAt (R := ℝ) hb v
  have H := (hf.comp_of_eq w₀ hψ he).hasMFDerivAt.hasFDerivAt
  have hD : (mfderiv 𝓘(ℝ, TangentSpace (modelCorners n) x) 𝓘(ℝ, ℝ) (f ∘ ψ) w₀ : TangentSpace (modelCorners n) x →L[ℝ] ℝ) =
      mfderiv (modelCorners n) 𝓘(ℝ, ℝ) f x := by
    ext v
    have H := mfderiv_comp_apply_of_eq w₀ (y := x) hf hψ he v
    have Hv := congrArg (fun L : TangentSpace (modelCorners n) x →L[ℝ] TangentSpace (modelCorners n) x => L v) hdψ
    change mfderiv 𝓘(ℝ, TangentSpace (modelCorners n) x) (modelCorners n) ψ w₀ v = v at Hv
    rw [Hv] at H
    exact H
  rw [hD] at H
  exact H

omit hManifold hSmooth hR in
private lemma real_operator_norm {x : M} {z : ℝ}
    (D : TangentSpace (modelCorners n) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) z) :
    ‖D‖ = ‖(show TangentSpace (modelCorners n) x →L[ℝ] ℝ from D)‖ := by
  let L : TangentSpace (modelCorners n) x →L[ℝ] ℝ := D
  change ‖D‖ = ‖L‖
  refine le_antisymm (D.opNorm_le_bound (norm_nonneg L) ?_) (L.opNorm_le_bound (norm_nonneg D) ?_)
  · intro v
    rw [norm_tangentSpace_vectorSpace]
    exact L.le_opNorm v
  · intro v
    have H := D.le_opNorm v
    rw [norm_tangentSpace_vectorSpace] at H
    exact H

private lemma norm_distance_mfderiv (p x : M) (hx : x ≠ p)
    (hf : MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) (fun y => dist y p) x) :
    ‖mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (fun y => dist y p) x‖ = 1 := by
  let L : TangentSpace (modelCorners n) x →L[ℝ] ℝ := mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (fun y => dist y p) x
  let w₀ := chartLinearInv n x x (preferredChart n x x)
  let ψ : TangentSpace (modelCorners n) x → M := (preferredChart n x).symm ∘ chartLinear n x x
  have hxS : x ∈ (preferredChart n x).source := mem_chart_source (Model n) x
  have hbase : x ∈ (chartFrame n x).baseSet := by rwa [chart_base]
  have hw : chartLinear n x x w₀ = preferredChart n x x := (chartFrame n x).continuousLinearMapAt_symmL hbase _
  have he : ψ w₀ = x := by simp only [ψ, comp_apply, hw, (preferredChart n x).left_inv hxS]
  have hd : HasFDerivAt (fun w : TangentSpace (modelCorners n) x => dist (ψ w) p) L w₀ := normalized_derivative hf
  have h_upper : ‖L‖ ≤ 1 := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro q hq
    lift q to ℝ≥0 using (zero_le_one.trans hq.le)
    have hq' : (1 : ℝ≥0) < q := by exact_mod_cast hq
    obtain ⟨δ, hδ, -, hdist⟩ := inv_chart_ball (n := n) x hq'
    refine hd.le_of_lip' q.coe_nonneg ?_
    have hnear : ∀ᶠ w in 𝓝 w₀, chartLinear n x x w ∈ Metric.ball (preferredChart n x x) δ := by
      exact (chartLinear n x x).continuous.continuousAt.preimage_mem_nhds (by rw [hw]; exact Metric.ball_mem_nhds _ hδ)
    filter_upwards [hnear] with w h
    have H := hdist (preferredChart n x x) (Metric.mem_ball_self hδ) (chartLinear n x x w) h
    have hcalc : chartLinearInv n x x (chartLinear n x x w - preferredChart n x x) = w - w₀ := by
      rw [map_sub, (chartFrame n x).symmL_continuousLinearMapAt hbase]
    rw [hcalc, (preferredChart n x).left_inv hxS] at H
    have H' := ENNReal.toReal_mono (by finiteness) H
    simp only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.coe_toReal, toReal_enorm] at H'
    simpa [he, Real.norm_eq_abs, dist_comm x (ψ w)] using
      (abs_dist_sub_le (ψ w) x p).trans (by simpa [ψ, dist_comm x] using H')
  have h_lower : 1 ≤ ‖L‖ := by
    by_contra! h
    let l := (‖L‖ + 1) / 2
    have hl : ‖L‖ < l := by dsimp [l]; linarith
    have hl1 : l < 1 := by dsimp [l]; linarith
    have hl0 : 0 < l := norm_nonneg L |>.trans_lt hl
    let r : ℝ≥0 := ⟨(1 + 1 / l) / 2, by positivity⟩
    have hr : 1 < r := by
      change 1 < (1 + 1 / l) / 2
      have := (lt_div_iff₀ hl0).mpr (show 1 * l < 1 by simpa using hl1)
      linarith
    have hk : l * r < 1 := by
      change l * ((1 + 1 / l) / 2) < 1
      rw [← mul_div_assoc, mul_add, mul_one, mul_one_div_cancel hl0.ne']
      linarith
    apply distance_near_slope (n := n) p x hx hk
    have hrem := hd.isLittleO.bound (sub_pos.mpr hl)
    have hlim : Tendsto (fun y => chartLinearInv n x x (preferredChart n x y)) (𝓝 x) (𝓝 w₀) :=
      (chartLinearInv n x x).continuous.continuousAt.comp ((preferredChart n x).continuousAt hxS)
    have hchart : ∀ᶠ y in 𝓝 x, y ∈ (preferredChart n x).source := (preferredChart n x).open_source.mem_nhds hxS
    filter_upwards [hlim.eventually hrem, chart_dist_eventually (n := n) x hr, hchart] with y hy hy' hyS
    let w := chartLinearInv n x x (preferredChart n x y)
    have he' : ψ w = y := by
      change (preferredChart n x).symm (chartLinear n x x (chartLinearInv n x x (preferredChart n x y))) = y
      rw [(chartFrame n x).continuousLinearMapAt_symmL hbase, (preferredChart n x).left_inv hyS]
    change ‖dist (ψ w) p - dist (ψ w₀) p - L (w - w₀)‖ ≤
      (l - ‖L‖) * ‖w - w₀‖ at hy
    rw [he', he] at hy
    have hs : ‖w - w₀‖ ≤ r * dist x y := by
      change ‖chartLinearInv n x x (preferredChart n x y) - chartLinearInv n x x (preferredChart n x x)‖ ≤ _
      rw [← map_sub (chartLinearInv n x x)]
      exact hy'
    calc
      |dist y p - dist x p| ≤ ‖dist y p - dist x p - L (w - w₀)‖ + ‖L (w - w₀)‖ := by
        rw [← Real.norm_eq_abs]
        have H := norm_add_le (dist y p - dist x p - L (w - w₀)) (L (w - w₀))
        rwa [sub_add_cancel] at H
      _ ≤ (l - ‖L‖) * ‖w - w₀‖ + ‖L‖ * ‖w - w₀‖ :=
        add_le_add hy (L.le_opNorm _)
      _ = l * ‖w - w₀‖ := by ring
      _ ≤ (l * r) * dist x y := by rw [mul_assoc]; gcongr
  exact (real_operator_norm _).trans (le_antisymm h_upper h_lower)

variable [hSecond : SecondCountableTopology M] [hMeas : MeasurableSpace M] [hBorel : BorelSpace M]

omit hManifold hBundle hSmooth hR hSecond in
private lemma chart_transfer {x : M} {U : Set (Model n)} (hU : IsOpen U)
    {μ : Measure M} (hμ : HasVolumeNullSets (n := n) μ) {P : M → Prop}
    (h : ∀ᵐ u ∂(volume : Measure (Model n)).restrict U, P ((preferredChart n x).symm u)) :
    ∀ᵐ y ∂μ.restrict ((preferredChart n x).source ∩ (preferredChart n x) ⁻¹' U), P y := by
  have hc : AEMeasurable (preferredChart n x) (μ.restrict (preferredChart n x).source) :=
    (preferredChart n x).continuousOn.aemeasurable (preferredChart n x).open_source.measurableSet
  have hac := (hμ x).1.trans Measure.restrict_le_self.absolutelyContinuous
  have H := ae_of_ae_map hc (((ae_restrict_iff' hU.measurableSet).mp h).filter_mono hac.ae_le)
  have he := (ae_restrict_iff' (preferredChart n x).open_source.measurableSet).mp H
  refine (ae_restrict_iff' ((preferredChart n x).isOpen_inter_preimage hU).measurableSet).mpr ?_
  filter_upwards [he] with y hy hy'
  simpa only [(preferredChart n x).left_inv hy'.1] using hy hy'.1 hy'.2

omit hMeas hBorel in
omit hMeas hBorel in
private lemma chart_ball_cover :
    ∃ (δ : M → ℝ) (s : Set M), s.Countable ∧
      (⋃ x ∈ s, (preferredChart n x).source ∩ (preferredChart n x) ⁻¹' Metric.ball (preferredChart n x x) (δ x)) = univ ∧
      (∀ x, Metric.ball (preferredChart n x x) (δ x) ⊆ (preferredChart n x).target ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (preferredChart n x).symm (Metric.ball (preferredChart n x x) (δ x))) := by
  have h (x : M) := inv_chart_ball (n := n) x (r := 2) (by norm_num)
  choose δ hp ht hdist using h
  have hn (x : M) : (preferredChart n x).source ∩ (preferredChart n x) ⁻¹' Metric.ball (preferredChart n x x) (δ x) ∈ 𝓝 x :=
    ((preferredChart n x).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source (Model n) x, Metric.mem_ball_self (hp x)⟩
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds hn
  refine ⟨δ, s, hs, hcov, fun x => ⟨ht x, 2 * ‖chartLinearInv n x x‖₊, ?_⟩⟩
  intro u hu v hv
  refine (hdist x u hu v hv).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  simp only [edist_comm u v, edist_eq_enorm_sub]
  gcongr
  exact (chartLinearInv n x x).le_opENorm (v - u)

/-- Translation invariance and Fubini give a common shift avoiding the null set
for almost every input. -/
private lemma ae_shift {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {d : X → ℝ} (hd : Measurable d) {P : ℝ → Prop}
    (hp : ∀ᵐ a ∂(volume : Measure ℝ), P a) :
    ∀ᵐ a ∂(volume : Measure ℝ), ∀ᵐ x ∂ν, P (d x + a) := by
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
  have hb : ∀ᵐ x ∂ν, ∀ᵐ a ∂(volume : Measure ℝ), d x + a ∉ N :=
    ae_of_all _ fun x => (measurePreserving_add_left volume (d x)).quasiMeasurePreserving.ae hgood
  have hmeas : MeasurableSet {q : X × ℝ | d q.1 + q.2 ∉ N} :=
    ((hd.comp measurable_fst).add measurable_snd) hm.compl
  refine ((Measure.ae_ae_comm hmeas).mp hb).mono fun a ha => ha.mono fun x hx => ?_
  by_contra hbad
  exact hx (hN hbad)

omit hBundle hSmooth hR hSecond hMeas hBorel in
private lemma in_chart_differentiable {x : M} {u : (Model n)} (hu : u ∈ (preferredChart n x).target)
    {f : M → ℝ} (hf : DifferentiableAt ℝ (f ∘ (preferredChart n x).symm) u) :
    MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) f ((preferredChart n x).symm u) := by
  have hx := (preferredChart n x).map_target hu
  have hc := ((chart_mdiff x ((preferredChart n x).symm u) hx).contMDiffAt
    ((preferredChart n x).open_source.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have H := hf.mdifferentiableAt.comp_of_eq _ hc ((preferredChart n x).right_inv hu)
  have hn : ∀ᶠ y in 𝓝 ((preferredChart n x).symm u), y ∈ (preferredChart n x).source :=
    (preferredChart n x).open_source.mem_nhds hx
  exact H.congr_of_eventuallyEq (hn.mono fun y hy => by simp only [Function.comp_apply, (preferredChart n x).left_inv hy])

omit hSecond hMeas hBorel in
private lemma compose_distance (p x : M) (hx : x ≠ p) {g : ℝ → ℝ} {a b : ℝ}
    (hd : MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) (fun y => dist y p) x)
    (hg : HasDerivAt g b (dist x p + a)) (hb : |b| = 1) :
    MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) (fun y => g (dist y p + a)) x ∧
      ‖mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (fun y => g (dist y p + a)) x‖ = 1 := by
  let d : M → ℝ := fun y => dist y p
  let G : ℝ → ℝ := fun r => g (r + a)
  have hG : HasDerivAt G b (d x) := by
    simpa [G, Function.comp_def] using hg.comp (d x) ((hasDerivAt_id (d x)).add_const a)
  have hGm := hG.differentiableAt.mdifferentiableAt
  refine ⟨hGm.comp x hd, ?_⟩
  change ‖mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (G ∘ d) x‖ = 1
  have hD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G (d x) ∘L mfderiv (modelCorners n) 𝓘(ℝ, ℝ) d x =
      b • mfderiv (modelCorners n) 𝓘(ℝ, ℝ) d x := by
    rw [mfderiv_eq_fderiv, hG.hasFDerivAt.fderiv]
    ext v
    let w : ℝ := mfderiv (modelCorners n) 𝓘(ℝ, ℝ) d x v
    change w * b = b * w
    exact mul_comm _ _
  let D := mfderiv (modelCorners n) 𝓘(ℝ, ℝ) d x
  let L : TangentSpace (modelCorners n) x →L[ℝ] ℝ := D
  have hn : ‖L‖ = 1 := (real_operator_norm D).symm.trans (norm_distance_mfderiv p x hx hd)
  have hcomp : (mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (G ∘ d) x :
      TangentSpace (modelCorners n) x →L[ℝ] ℝ) = b • L :=
    (mfderiv_comp x hGm hd).trans hD
  rw [real_operator_norm (x := x) (mfderiv (modelCorners n) 𝓘(ℝ, ℝ) (G ∘ d) x), hcomp]
  by_cases h : 0 ≤ b
  · rw [abs_of_nonneg h] at hb
    rw [hb, one_smul, hn]
  · rw [abs_of_neg (lt_of_not_ge h)] at hb
    have h' : b = -1 := by linarith
    rw [h']
    change ‖(-1 : ℝ) • L‖ = 1
    have hneg : (-1 : ℝ) • L = -L := by
      ext v
      change (-1 : ℝ) * L v = -(L v)
      ring
    exact (congrArg norm hneg).trans ((ContinuousLinearMap.opNorm_neg L).trans hn)

private theorem positive_dim [Nonempty M] (hn : 0 < n) (μ : Measure M)
    (hμ : HasVolumeNullSets (n := n) μ) :
    ∃ f : M → ℝ, LipschitzWith 1 f ∧
      (∀ x y, x ≠ y → |f x - f y| < dist x y) ∧
      ∀ᵐ x ∂μ, MDifferentiableAt (modelCorners n) 𝓘(ℝ, ℝ) f x ∧ ‖mfderiv (modelCorners n) 𝓘(ℝ, ℝ) f x‖ = 1 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : M := Classical.choice inferInstance
  let d : M → ℝ := fun y => dist y p
  have hld : LipschitzWith 1 d :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq, d] using abs_dist_sub_le x y p
  obtain ⟨g, hlg, hstrict, hg⟩ := scalar_contraction
  obtain ⟨δ, s, hs, hcover, hchart⟩ := chart_ball_cover (n := n) (M := M)
  let U (x : M) := Metric.ball (preferredChart n x x) (δ x)
  have hlocal (x : M) : ∀ᵐ a ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure (Model n)).restrict (U x),
      HasDerivAt g (deriv g (d ((preferredChart n x).symm u) + a)) (d ((preferredChart n x).symm u) + a) ∧
        |deriv g (d ((preferredChart n x).symm u) + a)| = 1 := by
    let D : (Model n) → ℝ := d ∘ (preferredChart n x).symm
    have hcont : ContinuousOn D (U x) :=
      hld.continuous.comp_continuousOn ((preferredChart n x).continuousOn_symm.mono (hchart x).1)
    have hmeas : Measurable ((U x).piecewise D (fun _ => 0)) :=
      hcont.measurable_piecewise continuousOn_const Metric.isOpen_ball.measurableSet
    refine (ae_shift (ν := (volume : Measure (Model n)).restrict (U x)) hmeas hg).mono fun a ha => ?_
    filter_upwards [ha, ae_restrict_mem (μ := (volume : Measure (Model n))) Metric.isOpen_ball.measurableSet]
      with u hu huU
    simpa only [Set.piecewise_eq_of_mem (U x) D (fun _ => 0) huU, D, comp_apply] using hu
  have : Countable s := hs
  obtain ⟨a, ha⟩ := (ae_all_iff.mpr (fun x : s => hlocal x)).exists
  let G : ℝ → ℝ := g ∘ (fun t => t + a)
  have htrans : LipschitzWith 1 (fun t : ℝ => t + a) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp [Real.dist_eq]
  have hG : LipschitzWith 1 G := by simpa only [mul_one] using hlg.comp htrans
  let f : M → ℝ := G ∘ d
  refine ⟨f, by simpa using hG.comp hld, ?_, ?_⟩
  · intro x y hxy
    by_cases h : d x = d y
    · simpa [f, h] using dist_pos.mpr hxy
    · have h' : d x + a ≠ d y + a := fun e => h (add_right_cancel e)
      refine (hstrict _ _ h').trans_le ?_
      simpa only [add_sub_add_right_eq_sub] using abs_dist_sub_le x y p
  · rw [← Measure.restrict_univ (μ := μ), ← hcover, ae_restrict_biUnion_iff _ hs _]
    intro x hxs
    apply chart_transfer (n := n) (x := x) (U := U x) Metric.isOpen_ball hμ
    obtain ⟨K, hK⟩ := (hchart x).2
    have hl := hld.comp_lipschitzOnWith hK
    have hrad := hl.ae_differentiableWithinAt (μ := (volume : Measure (Model n))) Metric.isOpen_ball.measurableSet
    have hne' : ∀ᵐ u ∂(volume : Measure (Model n)), u ≠ preferredChart n x p := by
      rw [ae_iff]
      simp
    have hne : ∀ᵐ u ∂(volume : Measure (Model n)).restrict (U x),
        u ≠ preferredChart n x p :=
      hne'.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [ha ⟨x, hxs⟩, hrad, hne,
      ae_restrict_mem (μ := (volume : Measure (Model n))) Metric.isOpen_ball.measurableSet]
      with u hu hdu hne huU
    have htarget := (hchart x).1 huU
    have hdiff := (hdu.differentiableAt (Metric.isOpen_ball.mem_nhds huU))
    have hneq : (preferredChart n x).symm u ≠ p := fun e => hne (by rw [← e, (preferredChart n x).right_inv htarget])
    exact compose_distance p ((preferredChart n x).symm u) hneq
      (in_chart_differentiable htarget hdiff) hu.1 hu.2

end Geometry

theorem OMA.solution : type_of% @OMA.S_mo_473603.main := by
  intro n M _ _ _ _ _ _ _ _ _ _ _ μ hμ
  constructor
  · intro hn
    exact positive_dim hn μ hμ
  · rintro ⟨f, _, _, hf⟩
    by_contra! h
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    exact zero_dim μ hμ f (hf.mono fun _ hx => hx.2)
