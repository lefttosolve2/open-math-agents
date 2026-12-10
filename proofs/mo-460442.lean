import OMAStatements.S_mo_460442

open OMA.S_mo_460442
open Manifold Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace OMA.P_mo_460442

/-! ### Part 1: Differentiation and smoothness under interval integrals -/

section ParametricIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma continuousAt_intervalIntegral_of_contDiffOn {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc (0 : ℝ) 1 ⊆ V)
    {F : E → ℝ → G} (hF : ContDiffOn ℝ 0 (fun p : E × ℝ => F p.1 p.2) (U ×ˢ V))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ContinuousAt (fun x => ∫ t in (0 : ℝ)..1, F x t) x₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hcomp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
  have hcont : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    hF.continuousOn.mono (Set.prod_mono hcb_sub hI)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  have h_nhds : Metric.closedBall x₀ (r / 2) ∈ 𝓝 x₀ :=
    Metric.closedBall_mem_nhds x₀ (half_pos hr_pos)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [h_nhds] with x hx
    have hcx : ContinuousOn (F x) (Icc (0 : ℝ) 1) :=
      hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx, ht⟩)
    exact (hcx.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [h_nhds] with x hx
    refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hC (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩
  · refine ae_of_all _ fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hcont_t : ContinuousOn (fun x => F x t) U :=
      hF.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx, hI (Ioc_subset_Icc_self ht)⟩)
    exact hcont_t.continuousAt (hU.mem_nhds hx₀)

lemma hasFDerivAt_intervalIntegral_of_contDiffOn {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc (0 : ℝ) 1 ⊆ V)
    {F : E → ℝ → G} (hF : ContDiffOn ℝ 1 (fun p : E × ℝ => F p.1 p.2) (U ×ˢ V))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F x t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x => F x t) x₀) x₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let s := Metric.ball x₀ (r / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hr_pos)
  have hs_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have hF'_eq : ∀ x ∈ U, ∀ t ∈ V,
      fderiv ℝ (fun y => F y t) x =
        (fderiv ℝ (fun p : E × ℝ => F p.1 p.2) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    intro x hx t ht
    have hd : DifferentiableAt ℝ (fun p : E × ℝ => F p.1 p.2) (x, t) :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hUV.mem_nhds ⟨hx, ht⟩)
    have h1 : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hd.hasFDerivAt.comp x h1).fderiv
  have hF'_cont : ContinuousOn (fun p : E × ℝ => fderiv ℝ (fun y => F y p.2) p.1) (U ×ˢ V) := by
    have h1 : ContinuousOn (fun p : E × ℝ =>
        (fderiv ℝ (fun q : E × ℝ => F q.1 q.2) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ V) := by
      have hfd := (hF.fderiv_of_isOpen hUV (m := 0) (by simp)).continuousOn
      exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip (ContinuousLinearMap.inl ℝ E ℝ)
        |>.continuous.comp_continuousOn hfd
    exact h1.congr fun p hp => hF'_eq p.1 hp.1 p.2 hp.2
  have hcomp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hs_sub hI))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (H := E) (E := G)
    (F := F) (F' := fun x t => fderiv ℝ (fun y => F y t) x) (a := 0) (b := 1)
    (bound := fun _ => C) hs_nhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
  · filter_upwards [hs_nhds] with x hx
    have hcx : ContinuousOn (F x) (Icc (0 : ℝ) 1) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨hs_sub (Metric.ball_subset_closedBall hx), hI ht⟩)
    exact (hcx.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · have hcx : ContinuousOn (F x₀) (Icc (0 : ℝ) 1) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨hx₀, hI ht⟩)
    exact hcx.intervalIntegrable_of_Icc zero_le_one
  · have hcx : ContinuousOn (fun t => fderiv ℝ (fun y => F y t) x₀) (Icc (0 : ℝ) 1) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx₀, hI ht⟩)
    exact (hcx.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · refine ae_of_all _ fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩
  · refine ae_of_all _ fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hxt : (x, t) ∈ U ×ˢ V :=
      ⟨hs_sub (Metric.ball_subset_closedBall hx), hI (Ioc_subset_Icc_self ht)⟩
    have hd : DifferentiableAt ℝ (fun p : E × ℝ => F p.1 p.2) (x, t) :=
      (hF.differentiableOn one_ne_zero).differentiableAt (hUV.mem_nhds hxt)
    have h1 : HasFDerivAt (fun y : E => (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact (hd.hasFDerivAt.comp x h1).differentiableAt.hasFDerivAt

lemma contDiffOn_intervalIntegral_nat {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc (0 : ℝ) 1 ⊆ V) :
    ∀ (k : ℕ) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (F : E → ℝ → H),
      ContDiffOn ℝ k (fun p : E × ℝ => F p.1 p.2) (U ×ˢ V) →
      ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, F x t) U
  | 0, H, _, _, _, F, hF => by
    simp only [Nat.cast_zero] at hF ⊢
    rw [contDiffOn_zero]
    exact fun x hx => (continuousAt_intervalIntegral_of_contDiffOn hU hV hI hF hx).continuousWithinAt
  | k + 1, H, _, _, _, F, hF => by
    have hUV : IsOpen (U ×ˢ V) := hU.prod hV
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    have hF1 : ContDiffOn ℝ 1 (fun p : E × ℝ => F p.1 p.2) (U ×ˢ V) :=
      hF.of_le (by norm_cast; omega)
    have hderiv : ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x) x :=
      fun x hx => hasFDerivAt_intervalIntegral_of_contDiffOn hU hV hI hF1 hx
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h; simp at h
    · have hF'_eq : ∀ p ∈ U ×ˢ V,
          fderiv ℝ (fun y => F y p.2) p.1 =
            (fderiv ℝ (fun q : E × ℝ => F q.1 q.2) p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
        intro p hp
        have hd : DifferentiableAt ℝ (fun q : E × ℝ => F q.1 q.2) p :=
          (hF1.differentiableOn one_ne_zero).differentiableAt (hUV.mem_nhds hp)
        have h1 : HasFDerivAt (fun y : E => (y, p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 :=
          (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
        exact (hd.hasFDerivAt.comp p.1 h1).fderiv
      have hF'_smooth : ContDiffOn ℝ k (fun p : E × ℝ => fderiv ℝ (fun y => F y p.2) p.1) (U ×ˢ V) := by
        have hfd : ContDiffOn ℝ k (fderiv ℝ (fun q : E × ℝ => F q.1 q.2)) (U ×ˢ V) :=
          hF.fderiv_of_isOpen hUV (by simp)
        have hclm : ContDiff ℝ k
            ((ContinuousLinearMap.compL ℝ E (E × ℝ) H).flip (ContinuousLinearMap.inl ℝ E ℝ)) :=
          ContinuousLinearMap.contDiff _
        exact (hclm.comp_contDiffOn hfd).congr hF'_eq
      have ih := contDiffOn_intervalIntegral_nat hU hV hI k
        (fun x t => fderiv ℝ (fun y => F y t) x) hF'_smooth
      exact ih.congr fun x hx => (hderiv x hx).fderiv

lemma contDiffOn_intervalIntegral {U : Set E} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc (0 : ℝ) 1 ⊆ V)
    {F : E → ℝ → G} (hF : ContDiffOn ℝ ∞ (fun p : E × ℝ => F p.1 p.2) (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F x t) U := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_intervalIntegral_nat hU hV hI k F (hF.of_le (WithTop.coe_le_coe.mpr le_top))

end ParametricIntegral

/-! ### Part 4: Disjoint union of open balls as a smooth manifold -/

section DisjointBalls

open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BallFamily (E : Type) [NormedAddCommGroup E] (ι : Type*) where
  center : ι → E
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i

abbrev DisjointBalls {ι : Type*} (B : BallFamily E ι) :=
  Σ i : ι, { y : E // y ∈ Metric.ball (B.center i) (B.radius i) }

noncomputable def ballChart {ι : Type*} [DecidableEq ι] (B : BallFamily E ι) (i : ι) :
    OpenPartialHomeomorph (DisjointBalls B) E where
  toFun w := if h : w.1 = i then (h ▸ w.2).1 else B.center i
  invFun y :=
    if hy : y ∈ Metric.ball (B.center i) (B.radius i) then ⟨i, ⟨y, hy⟩⟩
    else ⟨i, ⟨B.center i, Metric.mem_ball_self (B.radius_pos i)⟩⟩
  source := Sigma.mk i '' Set.univ
  target := Metric.ball (B.center i) (B.radius i)
  map_source' := by
    rintro _ ⟨y, -, rfl⟩
    simp [y.2]
  map_target' := by
    intro y hy
    simp [hy]
  left_inv' := by
    rintro _ ⟨⟨y, hy⟩, -, rfl⟩
    simp [hy]
  right_inv' := by
    intro y hy
    rw [dif_pos hy]
    simp
  open_source := by
    rw [isOpen_sigma_iff]
    intro j
    by_cases h : j = i
    · subst h
      convert isOpen_univ
      ext y; simp
    · convert isOpen_empty
      ext y; simp [h]
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    rw [continuous_sigma_iff]
    intro j
    by_cases h : j = i
    · subst h
      simpa using continuous_subtype_val
    · simpa [h] using continuous_const
  continuousOn_invFun := by
    rw [continuousOn_iff]
    intro y hy t ht hyt
    simp only [hy, dite_true] at hyt
    have ht_open : IsOpen (Sigma.mk i ⁻¹' t) := (isOpen_sigma_iff.mp ht) i
    rw [isOpen_induced_iff] at ht_open
    obtain ⟨u, hu_open, hu_eq⟩ := ht_open
    refine ⟨u ∩ Metric.ball (B.center i) (B.radius i), hu_open.inter Metric.isOpen_ball, ?_, ?_⟩
    · refine ⟨?_, hy⟩
      have hmem : (⟨y, hy⟩ : { z : E // z ∈ Metric.ball (B.center i) (B.radius i) }) ∈
          Subtype.val ⁻¹' u := by
        rw [hu_eq]; exact hyt
      exact hmem
    · rintro z ⟨⟨hzu, hzb⟩, -⟩
      simp only [mem_preimage, hzb, dite_true]
      have : (⟨z, hzb⟩ : { z : E // z ∈ Metric.ball (B.center i) (B.radius i) }) ∈
          Sigma.mk i ⁻¹' t := by
        rw [← hu_eq]; exact hzu
      exact this

noncomputable def disjointBallsChartedSpace {ι : Type*} [DecidableEq ι] (B : BallFamily E ι) :
    ChartedSpace E (DisjointBalls B) where
  atlas := Set.range (ballChart B)
  chartAt w := ballChart B w.1
  mem_chart_source w := ⟨w.2, Set.mem_univ _, rfl⟩
  chart_mem_atlas w := ⟨w.1, rfl⟩

lemma disjointBallsHasGroupoid {ι : Type*} [DecidableEq ι] (B : BallFamily E ι) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    HasGroupoid (DisjointBalls B) (contDiffGroupoid ∞ 𝓘(ℝ, E)) := by
  letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  refine ⟨fun {e₁ e₂} he₁ he₂ => ?_⟩
  rcases he₁ with ⟨i, rfl⟩
  rcases he₂ with ⟨j, rfl⟩
  constructor
  · by_cases hij : i = j
    · subst hij
      refine contDiffOn_id.congr fun y hy => ?_
      exact (ballChart B i).right_inv hy.1.1
    · have hempty : ((ballChart B i).symm.trans (ballChart B j)).source = ∅ := by
        ext y
        simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hyb hyj
        rcases (ballChart B i).map_target hyb with ⟨w₁, -, hw₁⟩
        rcases hyj with ⟨w₂, -, hw₂⟩
        exact hij (congrArg Sigma.fst (hw₁.trans hw₂.symm))
      change ContDiffOn ℝ ∞ _ (𝓘(ℝ, E).symm ⁻¹' ((ballChart B i).symm.trans (ballChart B j)).source ∩ Set.range (𝓘(ℝ, E)))
      rw [hempty]
      simp [contDiffOn_empty]
  · by_cases hij : i = j
    · subst hij
      refine contDiffOn_id.congr fun y hy => ?_
      exact (ballChart B i).right_inv hy.1.1
    · have hempty : ((ballChart B i).symm.trans (ballChart B j)).target = ∅ := by
        ext y
        simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro hyb hyj
        rcases (ballChart B j).map_target hyb with ⟨w₁, -, hw₁⟩
        rcases hyj with ⟨w₂, -, hw₂⟩
        exact hij (congrArg Sigma.fst (hw₂.trans hw₁.symm))
      change ContDiffOn ℝ ∞ _ (𝓘(ℝ, E).symm ⁻¹' ((ballChart B i).symm.trans (ballChart B j)).target ∩ Set.range (𝓘(ℝ, E)))
      rw [hempty]
      simp [contDiffOn_empty]

lemma extChartAt_ball_target {ι : Type*} [DecidableEq ι] (B : BallFamily E ι)
    (w : DisjointBalls B) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    (extChartAt 𝓘(ℝ, E) w).target = Metric.ball (B.center w.1) (B.radius w.1) := by
  let : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  simp
  rfl

lemma extChartAt_ball_apply {ι : Type*} [DecidableEq ι] (B : BallFamily E ι)
    (w : DisjointBalls B) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    extChartAt 𝓘(ℝ, E) w w = w.2.1 := by
  let : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  change (ballChart B w.1) w = w.2.1
  simp [ballChart]

lemma extChartAt_ball_symm_apply {ι : Type*} [DecidableEq ι] (B : BallFamily E ι)
    (w : DisjointBalls B) {u : E} (hu : u ∈ Metric.ball (B.center w.1) (B.radius w.1)) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    (extChartAt 𝓘(ℝ, E) w).symm u = ⟨w.1, ⟨u, hu⟩⟩ := by
  let : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  change (ballChart B w.1).invFun u = ⟨w.1, ⟨u, hu⟩⟩
  unfold ballChart
  simp only [hu, dite_true]

lemma mfderivWithin_ballChart_symm {ι : Type*} [DecidableEq ι] (B : BallFamily E ι)
    (w : DisjointBalls B) {u : E} (hu : u ∈ Metric.ball (B.center w.1) (B.radius w.1)) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
      (extChartAt 𝓘(ℝ, E) w).target u = ContinuousLinearMap.id ℝ E := by
  let : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  have : HasGroupoid (DisjointBalls B) (contDiffGroupoid ∞ 𝓘(ℝ, E)) :=
    disjointBallsHasGroupoid B
  have : IsManifold 𝓘(ℝ, E) ∞ (DisjointBalls B) := ⟨⟩
  have hu' : u ∈ (extChartAt 𝓘(ℝ, E) w).target := by
    rw [extChartAt_ball_target]; exact hu
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
      (extChartAt 𝓘(ℝ, E) w).target u :=
    mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := w) u hu'
  have heq : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) u (extChartAt 𝓘(ℝ, E) w).symm =ᶠ[𝓝 u] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
    rw [extChartAt_ball_symm_apply B w hz, extChartAt_ball_symm_apply B w hu]
    change (ballChart B w.1) ⟨w.1, ⟨z, hz⟩⟩ = z
    simp [ballChart]
  have hdom : (extChartAt 𝓘(ℝ, E) u).symm ⁻¹' (extChartAt 𝓘(ℝ, E) w).target ∩
      Set.range (𝓘(ℝ, E)) = Metric.ball (B.center w.1) (B.radius w.1) := by
    rw [extChartAt_model_space_eq_id, extChartAt_ball_target]
    simp
  have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) u (extChartAt 𝓘(ℝ, E) w).symm)
      (ContinuousLinearMap.id ℝ E)
      ((extChartAt 𝓘(ℝ, E) u).symm ⁻¹' (extChartAt 𝓘(ℝ, E) w).target ∩ Set.range (𝓘(ℝ, E)))
      (extChartAt 𝓘(ℝ, E) u u) := by
    rw [hdom]
    exact ((hasFDerivAt_id u).congr_of_eventuallyEq heq).hasFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
      (extChartAt 𝓘(ℝ, E) w).target u (ContinuousLinearMap.id ℝ E) :=
    ⟨hmd.continuousWithinAt, h1⟩
  exact h2.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
    ((isOpen_extChartAt_target w).uniqueDiffWithinAt hu'))

lemma mfderiv_ballChart {ι : Type*} [DecidableEq ι] (B : BallFamily E ι)
    (w : DisjointBalls B) :
    letI : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w = ContinuousLinearMap.id ℝ E := by
  let : ChartedSpace E (DisjointBalls B) := disjointBallsChartedSpace B
  have : HasGroupoid (DisjointBalls B) (contDiffGroupoid ∞ 𝓘(ℝ, E)) :=
    disjointBallsHasGroupoid B
  have : IsManifold 𝓘(ℝ, E) ∞ (DisjointBalls B) := ⟨⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w :=
    (mdifferentiableOn_extChartAt (I := 𝓘(ℝ, E)) (x := w)).mdifferentiableAt
      ((chartAt E w).open_source.mem_nhds (mem_chart_source E w))
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := w)).mdifferentiableAt
      ((isOpen_extChartAt_target w).mem_nhds (mem_extChartAt_target w))
  have hleft : (extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w) = w :=
    (extChartAt 𝓘(ℝ, E) w).left_inv (mem_extChartAt_source w)
  have h1' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w)
      ((extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w)) := by rwa [hleft]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
    (extChartAt 𝓘(ℝ, E) w w) h1' h2
  rw [hleft] at hcomp
  have hfeq : (extChartAt 𝓘(ℝ, E) w) ∘ (extChartAt 𝓘(ℝ, E) w).symm =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) w w)] id := by
    filter_upwards [(isOpen_extChartAt_target w).mem_nhds (mem_extChartAt_target w)] with z hz
    exact (extChartAt 𝓘(ℝ, E) w).right_inv hz
  have hsymm_id : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
      (extChartAt 𝓘(ℝ, E) w w) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderivWithin_eq_mfderiv
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
        ((isOpen_extChartAt_target w).uniqueDiffWithinAt (mem_extChartAt_target w))) h2]
    exact mfderivWithin_ballChart_symm B w (by rw [extChartAt_ball_apply]; exact w.2.2)
  rw [hfeq.mfderiv_eq, mfderiv_id] at hcomp
  ext u
  have hu := congrArg (fun L => L u) hcomp
  change u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w) u) at hu
  have hsu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm (extChartAt 𝓘(ℝ, E) w w) u = u := by
    rw [hsymm_id]; rfl
  rw [hsu] at hu
  exact hu.symm

def prodUnitCLE (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E ≃L[ℝ] (E × PUnit) where
  toFun x := (x, PUnit.unit)
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

end DisjointBalls

/-! ### Part 2: Poincare lemma on an open ball in a finite-dimensional real normed space -/

section PoincareBall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instCompleteSpaceAlt {k : ℕ} : CompleteSpace (E [⋀^Fin k]→L[ℝ] ℝ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let ι := ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := ℝ) (ι := Fin k)
  have hu' : CauchySeq (fun n => ι (u n)) := ι.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu'
  have halt : ∀ (v : Fin k → E) (i j : Fin k), v i = v j → i ≠ j → g v = 0 := by
    intro v i j hv hij
    have hev : Tendsto (fun n => (ι (u n)) v) atTop (𝓝 (g v)) :=
      ((continuous_eval_const v).tendsto g).comp hg
    have hzero : (fun n => (ι (u n)) v) = fun _ => (0 : ℝ) := by
      ext n
      exact (u n).map_eq_zero_of_eq v hv hij
    rw [hzero] at hev
    exact tendsto_nhds_unique hev tendsto_const_nhds
  let f : E [⋀^Fin k]→L[ℝ] ℝ :=
    { toContinuousMultilinearMap := g
      map_eq_zero_of_eq' := fun v i j hv hij => halt v i j hv hij }
  refine ⟨f, ?_⟩
  have hfg : ι f = g := rfl
  rw [← hfg] at hg
  exact Metric.tendsto_nhds.mpr fun ε hε => by
    simpa [ι.isometry.dist_eq] using Metric.tendsto_nhds.mp hg ε hε

noncomputable def evalAltCLM {k : ℕ} (w : Fin k → E) :
    (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖w i‖)
    (fun f => by simpa [mul_comm] using f.le_opNorm w)

@[simp]
lemma evalAltCLM_apply {k : ℕ} (w : Fin k → E) (f : E [⋀^Fin k]→L[ℝ] ℝ) :
    evalAltCLM w f = f w := rfl

lemma isBoundedBilinearMap_curryLeft {p : ℕ} :
    IsBoundedBilinearMap ℝ (fun q : (E [⋀^Fin (p + 1)]→L[ℝ] ℝ) × E => q.1.curryLeft q.2) where
  add_left _ _ _ := rfl
  smul_left _ _ _ := rfl
  add_right f x₁ x₂ := map_add f.curryLeft x₁ x₂
  smul_right c f x := map_smul f.curryLeft c x
  bound := ⟨1, zero_lt_one, fun f x => by
    have h := f.curryLeft.le_opNorm x
    simpa [one_mul, ContinuousAlternatingMap.norm_curryLeft] using h⟩

noncomputable def poincareHomotopy {p : ℕ} (c : E)
    (α : E → E [⋀^Fin (p + 1)]→L[ℝ] ℝ) (y : E) : E [⋀^Fin p]→L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ p • (α (c + t • (y - c))).curryLeft (y - c)

lemma ball_homotopy_nhds {c : E} {r : ℝ} {y₀ : E} (hy₀ : y₀ ∈ Metric.ball c r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ ε : ℝ, 0 < ε ∧
      Metric.ball y₀ δ ⊆ Metric.ball c r ∧
      ∀ y ∈ Metric.ball y₀ δ, ∀ t : ℝ, t ∈ Ioo (-ε) (1 + ε) →
        c + t • (y - c) ∈ Metric.ball c r := by
  have hdist : ‖y₀ - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy₀
  have hgap : 0 < r - ‖y₀ - c‖ := sub_pos.mpr hdist
  let δ := (r - ‖y₀ - c‖) / 2
  have hδ : 0 < δ := half_pos hgap
  have hbound : ‖y₀ - c‖ + δ < r := by dsimp [δ]; linarith
  have hden : 0 < ‖y₀ - c‖ + δ + 1 := by positivity
  let ε := (r - (‖y₀ - c‖ + δ)) / (‖y₀ - c‖ + δ + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbound) hden
  refine ⟨δ, hδ, ε, hε, ?_, ?_⟩
  · intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have : ‖y - c‖ ≤ ‖y - y₀‖ + ‖y₀ - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - y₀) (y₀ - c)
    linarith
  · intro y hy t ht
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hyc : ‖y - c‖ < ‖y₀ - c‖ + δ := by
      have : ‖y - c‖ ≤ ‖y - y₀‖ + ‖y₀ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - y₀) (y₀ - c)
      linarith
    have htabs : |t| < 1 + ε := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], ht.2⟩
    have hmul : |t| * ‖y - c‖ ≤ (1 + ε) * (‖y₀ - c‖ + δ) :=
      mul_le_mul htabs.le hyc.le (norm_nonneg _) (by linarith)
    have hε_eq : ε * (‖y₀ - c‖ + δ) < r - (‖y₀ - c‖ + δ) := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith

lemma contDiffOn_poincareHomotopy [FiniteDimensional ℝ E] {p : ℕ} {c : E} {r : ℝ}
    {α : E → E [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ ∞ α (Metric.ball c r)) :
    ContDiffOn ℝ ∞ (poincareHomotopy c α) (Metric.ball c r) := by
  intro y₀ hy₀
  obtain ⟨δ, hδ, ε, hε, _, hmap⟩ := ball_homotopy_nhds hy₀
  let U := Metric.ball y₀ δ
  let V := Ioo (-ε) (1 + ε)
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := isOpen_Ioo
  have hI : Icc (0 : ℝ) 1 ⊆ V := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF : ContDiffOn ℝ ∞ (fun q : E × ℝ => q.2 ^ p • (α (c + q.2 • (q.1 - c))).curryLeft (q.1 - c))
      (U ×ˢ V) := by
    have hsub : ContDiffOn ℝ ∞ (fun q : E × ℝ => q.1 - c) (U ×ˢ V) :=
      (contDiff_fst.sub contDiff_const).contDiffOn
    have hseg : ContDiffOn ℝ ∞ (fun q : E × ℝ => c + q.2 • (q.1 - c)) (U ×ˢ V) :=
      contDiffOn_const.add (contDiff_snd.contDiffOn.smul hsub)
    have hω_comp : ContDiffOn ℝ ∞ (fun q : E × ℝ => α (c + q.2 • (q.1 - c))) (U ×ˢ V) :=
      hω.comp hseg fun q hq => hmap q.1 hq.1 q.2 hq.2
    have happ : ContDiffOn ℝ ∞
        (fun q : E × ℝ => (α (c + q.2 • (q.1 - c))).curryLeft (q.1 - c)) (U ×ˢ V) :=
      (isBoundedBilinearMap_curryLeft (E := E) (p := p)).contDiff.comp_contDiffOn (hω_comp.prodMk hsub)
    exact (contDiff_snd.pow p).contDiffOn.smul happ
  have hsmooth := contDiffOn_intervalIntegral
    (F := fun x t => t ^ p • (α (c + t • (x - c))).curryLeft (x - c)) hU hV hI hF
  exact (hsmooth.contDiffAt (hU.mem_nhds (Metric.mem_ball_self hδ))).contDiffWithinAt

lemma poincareHomotopy_apply {p : ℕ} {c : E} {r : ℝ}
    {α : E → E [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ ∞ α (Metric.ball c r))
    {y : E} (hy : y ∈ Metric.ball c r) (w : Fin p → E) :
    poincareHomotopy c α y w =
      ∫ t in (0 : ℝ)..1, t ^ p * α (c + t • (y - c)) (Matrix.vecCons (y - c) w) := by
  have hint : IntervalIntegrable
      (fun t : ℝ => t ^ p • (α (c + t • (y - c))).curryLeft (y - c)) volume 0 1 := by
    obtain ⟨δ, hδ, ε, hε, _, hmap⟩ := ball_homotopy_nhds hy
    have hcont : ContinuousOn
        (fun t : ℝ => t ^ p • (α (c + t • (y - c))).curryLeft (y - c)) (Icc 0 1) := by
      have hseg : ContinuousOn (fun t : ℝ => c + t • (y - c)) (Icc 0 1) :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have hωc : ContinuousOn (fun t : ℝ => α (c + t • (y - c))) (Icc 0 1) :=
        hω.continuousOn.comp hseg fun t ht =>
          hmap y (Metric.mem_ball_self hδ) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcurry : ContinuousOn (fun t : ℝ => (α (c + t • (y - c))).curryLeft) (Icc 0 1) :=
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := p)).continuous.comp_continuousOn hωc
      exact ((continuous_pow p).continuousOn).smul (hcurry.clm_apply continuousOn_const)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hcomm := (evalAltCLM w).intervalIntegral_comp_comm hint
  simpa [poincareHomotopy, smul_eq_mul] using hcomm.symm

lemma sum_alternating_cons_removeNth {p : ℕ} (α : E [⋀^Fin (p + 1)]→L[ℝ] ℝ)
    (v : Fin (p + 1) → E) :
    ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val * α (Matrix.vecCons (v i) (i.removeNth v)) =
      ((p + 1 : ℕ) : ℝ) * α v := by
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft α
  have hv := congrFun (congrArg DFunLike.coe h) v
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.smul_apply, nsmul_eq_mul, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hv
  simpa [smul_eq_mul] using hv

lemma extDeriv_poincareHomotopy [FiniteDimensional ℝ E] {p : ℕ} {c : E} {r : ℝ}
    {α : E → E [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hω : ContDiffOn ℝ ∞ α (Metric.ball c r))
    (hclosed : ∀ y ∈ Metric.ball c r, extDeriv α y = 0)
    {y : E} (hy : y ∈ Metric.ball c r) :
    extDeriv (poincareHomotopy c α) y = α y := by
  have hη_smooth : ContDiffOn ℝ ∞ (poincareHomotopy c α) (Metric.ball c r) :=
    contDiffOn_poincareHomotopy hω
  have hη_diff : DifferentiableAt ℝ (poincareHomotopy c α) y :=
    (hη_smooth.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  obtain ⟨δ, hδ, ε, hε, hδ_sub, hmap⟩ := ball_homotopy_nhds hy
  let U := Metric.ball y δ
  let V := Ioo (-ε) (1 + ε)
  have hU : IsOpen U := Metric.isOpen_ball
  have hV : IsOpen V := isOpen_Ioo
  have hI : Icc (0 : ℝ) 1 ⊆ V := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  ext v
  rw [extDeriv_apply hη_diff v]
  have hterm : ∀ (w : Fin p → E) (u : E),
      fderiv ℝ (fun x => poincareHomotopy c α x w) y u =
        ∫ t in (0 : ℝ)..1,
          (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) u (Matrix.vecCons (y - c) w) +
           t ^ p * α (c + t • (y - c)) (Matrix.vecCons u w)) := by
    intro w u
    let G : E → ℝ → ℝ := fun x t => t ^ p * α (c + t • (x - c)) (Matrix.vecCons (x - c) w)
    have hG_eq : (fun x => poincareHomotopy c α x w) =ᶠ[𝓝 y]
        (fun x => ∫ t in (0 : ℝ)..1, G x t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
      exact poincareHomotopy_apply hω hx w
    rw [hG_eq.fderiv_eq]
    have hG_smooth : ContDiffOn ℝ 1 (fun q : E × ℝ => G q.1 q.2) (U ×ˢ V) := by
      have hsub : ContDiffOn ℝ 1 (fun q : E × ℝ => q.1 - c) (U ×ˢ V) :=
        (contDiff_fst.sub contDiff_const).contDiffOn
      have hseg : ContDiffOn ℝ 1 (fun q : E × ℝ => c + q.2 • (q.1 - c)) (U ×ˢ V) :=
        contDiffOn_const.add (contDiff_snd.contDiffOn.smul hsub)
      have hω_comp : ContDiffOn ℝ 1 (fun q : E × ℝ => α (c + q.2 • (q.1 - c))) (U ×ˢ V) :=
        (hω.of_le (by simp)).comp hseg fun q hq => hmap q.1 hq.1 q.2 hq.2
      have happ : ContDiffOn ℝ 1
          (fun q : E × ℝ => (α (c + q.2 • (q.1 - c))).curryLeft (q.1 - c)) (U ×ˢ V) :=
        (isBoundedBilinearMap_curryLeft (E := E) (p := p)).contDiff.comp_contDiffOn (hω_comp.prodMk hsub)
      have heval : ContDiffOn ℝ 1
          (fun q : E × ℝ => α (c + q.2 • (q.1 - c)) (Matrix.vecCons (q.1 - c) w)) (U ×ˢ V) :=
        (evalAltCLM w).contDiff.comp_contDiffOn happ
      exact (contDiff_snd.pow p).contDiffOn.mul heval
    have hfd := hasFDerivAt_intervalIntegral_of_contDiffOn hU hV hI hG_smooth
      (Metric.mem_ball_self hδ)
    rw [hfd.fderiv]
    have hint_fd : IntervalIntegrable (fun t => fderiv ℝ (fun x => G x t) y) volume 0 1 := by
      have hUV : IsOpen (U ×ˢ V) := hU.prod hV
      have hcont_fd : ContinuousOn (fun t : ℝ => fderiv ℝ (fun x => G x t) y) (Icc 0 1) := by
        have h1 : ContinuousOn (fun q : E × ℝ =>
            (fderiv ℝ (fun p : E × ℝ => G p.1 p.2) q).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ V) := by
          have hfd' := (hG_smooth.fderiv_of_isOpen hUV (m := 0) (by norm_num)).continuousOn
          exact (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
            |>.continuous.comp_continuousOn hfd'
        refine (h1.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Metric.mem_ball_self hδ, hI ht⟩)).congr fun t ht => ?_
        have hd : DifferentiableAt ℝ (fun p : E × ℝ => G p.1 p.2) (y, t) :=
          (hG_smooth.differentiableOn one_ne_zero).differentiableAt
            (hUV.mem_nhds ⟨Metric.mem_ball_self hδ, hI ht⟩)
        have h1' : HasFDerivAt (fun x : E => (x, t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
        exact (hd.hasFDerivAt.comp y h1').fderiv
      exact hcont_fd.intervalIntegrable_of_Icc zero_le_one
    have hev := (ContinuousLinearMap.apply ℝ ℝ u).intervalIntegral_comp_comm hint_fd
    simp only [ContinuousLinearMap.apply_apply] at hev
    rw [← hev]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hz : c + t • (y - c) ∈ Metric.ball c r :=
      hmap y (Metric.mem_ball_self hδ) t (hI ht)
    have hω_diff : DifferentiableAt ℝ α (c + t • (y - c)) :=
      (hω.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hseg_fd : HasFDerivAt (fun x : E => c + t • (x - c))
        (t • ContinuousLinearMap.id ℝ E) y := by
      have h1 : HasFDerivAt (fun x : E => x - c) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const c
      simpa using (h1.const_smul t).const_add c
    have hbilin := isBoundedBilinearMap_curryLeft (E := E) (p := p)
    have h1 : HasFDerivAt (fun x : E => α (c + t • (x - c)))
        ((fderiv ℝ α (c + t • (y - c))).comp (t • ContinuousLinearMap.id ℝ E)) y :=
      hω_diff.hasFDerivAt.comp y hseg_fd
    have hsub_fd : HasFDerivAt (fun x : E => x - c) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const c
    have happ_fd := (hbilin.hasFDerivAt (α (c + t • (y - c)), y - c)).comp y (h1.prodMk hsub_fd)
    have heval_fd := (evalAltCLM w).hasFDerivAt.comp y happ_fd
    have hG_fd : HasFDerivAt (fun x => G x t)
        (t ^ p • (evalAltCLM w).comp
          ((hbilin.deriv (α (c + t • (y - c)), y - c)).comp
            (((fderiv ℝ α (c + t • (y - c))).comp (t • ContinuousLinearMap.id ℝ E)).prod
              (ContinuousLinearMap.id ℝ E)))) y :=
      heval_fd.const_mul (t ^ p)
    rw [hG_fd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, evalAltCLM_apply,
      IsBoundedBilinearMap.deriv_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply,
      ContinuousLinearMap.map_smul, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  simp_rw [hterm, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hint_term : ∀ i : Fin (p + 1), IntervalIntegrable (fun t : ℝ =>
      (-1 : ℝ) ^ i.val *
        (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
         t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v)))) volume 0 1 := by
    intro i
    have hseg : ContinuousOn (fun t : ℝ => c + t • (y - c)) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_id.smul continuousOn_const)
    have hωc : ContinuousOn (fun t : ℝ => α (c + t • (y - c))) (Icc 0 1) :=
      hω.continuousOn.comp hseg fun t ht => hmap y (Metric.mem_ball_self hδ) t (hI ht)
    have hfdωc : ContinuousOn (fun t : ℝ => fderiv ℝ α (c + t • (y - c))) (Icc 0 1) :=
      (hω.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn.comp hseg
        fun t ht => hmap y (Metric.mem_ball_self hδ) t (hI ht)
    have h1 : ContinuousOn (fun t : ℝ =>
        fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v))) (Icc 0 1) :=
      ((evalAltCLM (Matrix.vecCons (y - c) (i.removeNth v))).continuous.comp
        (ContinuousLinearMap.apply ℝ _ (v i)).continuous).comp_continuousOn hfdωc
    have h2 : ContinuousOn (fun t : ℝ =>
        α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v))) (Icc 0 1) :=
      (evalAltCLM (Matrix.vecCons (v i) (i.removeNth v))).continuous.comp_continuousOn hωc
    have hcont : ContinuousOn (fun t : ℝ =>
        (-1 : ℝ) ^ i.val *
          (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
           t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v)))) (Icc 0 1) :=
      continuousOn_const.mul
        (((continuous_pow (p + 1)).continuousOn.mul h1).add ((continuous_pow p).continuousOn.mul h2))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_term i)]
  have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (p + 1) * α (c + s • (y - c)) v)
        (∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
          (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
           t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v)))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hz : c + t • (y - c) ∈ Metric.ball c r :=
      hmap y (Metric.mem_ball_self hδ) t (hI ht)
    have hω_diff : DifferentiableAt ℝ α (c + t • (y - c)) :=
      (hω.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hcl_z : extDeriv α (c + t • (y - c)) (Matrix.vecCons (y - c) v) = 0 := by
      rw [hclosed _ hz]; rfl
    rw [extDeriv_apply hω_diff (Matrix.vecCons (y - c) v), Fin.sum_univ_succ] at hcl_z
    have h0_rem : (0 : Fin (p + 2)).removeNth (Matrix.vecCons (y - c) v) = v := by
      ext j; simp [Fin.removeNth]
    have hsucc_rem : ∀ i : Fin (p + 1),
        i.succ.removeNth (Matrix.vecCons (y - c) v) = Matrix.vecCons (y - c) (i.removeNth v) := by
      intro i
      ext j
      cases j using Fin.cases with
      | zero => simp [Fin.removeNth]
      | succ j =>
        simp only [Fin.removeNth, Matrix.cons_val_succ]
        have hsa : i.succ.succAbove j.succ = (i.succAbove j).succ := by
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; exact h2 (Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_succ] using h1))
          · exfalso; exact h1 (by simpa [Fin.castSucc_succ] using Fin.castSucc_lt_castSucc_iff.mpr h2)
          · rfl
        rw [hsa]
        simp [Matrix.cons_val_succ]
    simp only [Fin.val_zero, pow_zero, Matrix.cons_val_zero, h0_rem,
      Fin.val_succ, Matrix.cons_val_succ, hsucc_rem, zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one] at hcl_z
    have hfd_eval : ∀ (w : Fin (p + 1) → E) (u : E),
        fderiv ℝ (fun x => α x w) (c + t • (y - c)) u =
          fderiv ℝ α (c + t • (y - c)) u w := by
      intro w u
      have hcomp := (evalAltCLM w).hasFDerivAt.comp
        (c + t • (y - c)) hω_diff.hasFDerivAt
      change fderiv ℝ (⇑(evalAltCLM w) ∘ α) (c + t • (y - c)) u = _
      rw [hcomp.fderiv]
      rfl
    simp_rw [hfd_eval] at hcl_z
    have hsum1 : ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
        fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) =
        fderiv ℝ α (c + t • (y - c)) (y - c) v := by
      have hneg : ∀ i : Fin (p + 1), (-1 : ℝ) ^ (i.val + 1) = -((-1 : ℝ) ^ i.val) := by
        intro i; rw [pow_succ]; ring
      simp_rw [hneg, neg_mul, Finset.sum_neg_distrib] at hcl_z
      linarith
    have hsum2 := sum_alternating_cons_removeNth (α (c + t • (y - c))) v
    have hsum_eq :
        ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
          (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
           t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v))) =
        ((p + 1 : ℕ) : ℝ) * t ^ p * α (c + t • (y - c)) v +
          t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (y - c) v := by
      have hsplit : ∀ i : Fin (p + 1),
          (-1 : ℝ) ^ i.val *
            (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
             t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v))) =
          t ^ (p + 1) * ((-1 : ℝ) ^ i.val *
            fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v))) +
          t ^ p * ((-1 : ℝ) ^ i.val *
            α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v))) := by
        intro i; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1, hsum2]
      ring
    rw [hsum_eq]
    have hd1 : HasDerivAt (fun s : ℝ => s ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * t ^ p) t := by
      simpa using hasDerivAt_pow (p + 1) t
    have hd_seg : HasDerivAt (fun s : ℝ => c + s • (y - c)) (y - c) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - c)).const_add c
    have hd2 : HasDerivAt (fun s : ℝ => α (c + s • (y - c)) v)
        (fderiv ℝ α (c + t • (y - c)) (y - c) v) t := by
      have h1 : HasFDerivAt (fun x => α x v)
          ((evalAltCLM v).comp (fderiv ℝ α (c + t • (y - c)))) (c + t • (y - c)) :=
        (evalAltCLM v).hasFDerivAt.comp (c + t • (y - c)) hω_diff.hasFDerivAt
      exact h1.comp_hasDerivAt t hd_seg
    exact hd1.mul hd2
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
        (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
         t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v)))) volume 0 1 := by
    have hfun : (fun t : ℝ => ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
        (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
         t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v)))) =
      ∑ i : Fin (p + 1), fun t : ℝ => (-1 : ℝ) ^ i.val *
        (t ^ (p + 1) * fderiv ℝ α (c + t • (y - c)) (v i) (Matrix.vecCons (y - c) (i.removeNth v)) +
         t ^ p * α (c + t • (y - c)) (Matrix.vecCons (v i) (i.removeNth v))) := by
      ext t; simp [Finset.sum_apply]
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun i _ => hint_term i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_sum]
  simp

end PoincareBall

/-! ### Part 3: Chart independence of closedness on M -/

section ChartIndependence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

lemma compCLM_id_eq {k : ℕ} (α : ContinuousAlternatingMap ℝ E ℝ (Fin k)) :
    α.compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = α := by
  ext v; rfl

lemma extDeriv_formInChart_eq_zero {k : ℕ} {form : Form (E := E) (M := M) k}
    (hform : SmoothForm form) (hclosed : ∀ q : M, exteriorDerivative form q = 0)
    (x : M) {u : E} (hu : u ∈ (extChartAt 𝓘(ℝ, E) x).target) :
    extDeriv (formInChart form x) u = 0 := by
  let e_x := extChartAt 𝓘(ℝ, E) x
  let q : M := e_x.symm u
  let e_q := extChartAt 𝓘(ℝ, E) q
  let φ : E → E := e_q ∘ e_x.symm
  let U : Set E := e_x.symm ⁻¹' e_q.source ∩ e_x.target
  have hU_open : IsOpen U := by
    have h1 := (chartAt E x).symm.continuousOn_toFun
    have h2 : U = (chartAt E x).symm.source ∩ (chartAt E x).symm ⁻¹' (chartAt E q).source := by
      ext y
      simp only [U, e_x, e_q, extChartAt_source, extChartAt_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, mem_inter_iff, mem_preimage, mem_univ, and_true,
        OpenPartialHomeomorph.symm_source]
      change (chartAt E x).symm y ∈ (chartAt E q).source ∧ y ∈ (chartAt E x).target ↔
        y ∈ (chartAt E x).target ∧ (chartAt E x).symm y ∈ (chartAt E q).source
      exact and_comm
    rw [h2]
    exact h1.isOpen_inter_preimage (chartAt E x).open_target (chartAt E q).open_source
  have huU : u ∈ U := ⟨mem_extChartAt_source q, hu⟩
  have hφ_smooth : ContDiffOn ℝ ∞ φ U := by
    have hcompat := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℝ, E))
      (chart_mem_atlas E x) (chart_mem_atlas E q)
    refine hcompat.1.mono ?_
    intro y hy
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      range_id, mem_univ, and_true, id_eq]
    exact ⟨by simpa [e_x, extChartAt_target] using hy.2,
      by simpa [e_x, e_q, extChartAt_source] using hy.1⟩
  have hφ_diff : ContDiffAt ℝ ∞ φ u := hφ_smooth.contDiffAt (hU_open.mem_nhds huU)
  have hpull : formInChart form x =ᶠ[𝓝 u]
      fun y => (formInChart form q (φ y)).compContinuousLinearMap (fderiv ℝ φ y) := by
    filter_upwards [hU_open.mem_nhds huU] with y hy
    have hy_tgt : y ∈ e_x.target := hy.2
    have hqy_src : e_x.symm y ∈ e_q.source := hy.1
    have hφy_tgt : φ y ∈ e_q.target := e_q.map_source hqy_src
    have hsymm_eq : e_q.symm (φ y) = e_x.symm y := e_q.left_inv hqy_src
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm (φ y) :=
      (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := q)).mdifferentiableAt
        ((isOpen_extChartAt_target q).mem_nhds hφy_tgt)
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ y :=
      ((hφ_smooth.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy)).mdifferentiableAt
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y h1 h2
    have hfeq : e_x.symm =ᶠ[𝓝 y] e_q.symm ∘ φ := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact (e_q.left_inv hz.1).symm
    have hmd_x : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e_x.symm y :=
      (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := x)).mdifferentiableAt
        ((isOpen_extChartAt_target x).mem_nhds hy_tgt)
    have hmd_eq : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_x.symm e_x.target y =
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm e_q.target (φ y)).comp (fderiv ℝ φ y) := by
      rw [mfderivWithin_eq_mfderiv
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
            ((isOpen_extChartAt_target x).uniqueDiffWithinAt hy_tgt)) hmd_x,
        hfeq.mfderiv_eq, hcomp,
        mfderivWithin_eq_mfderiv
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
            ((isOpen_extChartAt_target q).uniqueDiffWithinAt hφy_tgt)) h1,
        mfderiv_eq_fderiv]
      rfl
    refine ContinuousAlternatingMap.ext fun v => ?_
    change form (e_x.symm y) (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_x.symm e_x.target y (v i)) =
      form (e_q.symm (φ y)) (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm e_q.target (φ y) (fderiv ℝ φ y (v i)))
    have harg : (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_x.symm e_x.target y (v i)) =
        (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm e_q.target (φ y) (fderiv ℝ φ y (v i))) := by
      funext i
      exact congrArg (fun L => L (v i)) hmd_eq
    rw [harg, hsymm_eq]
  rw [hpull.extDeriv_eq]
  have hα_diff : DifferentiableAt ℝ (formInChart form q) (φ u) :=
    ((hform q).differentiableOn (by simp)).differentiableAt
      ((isOpen_extChartAt_target q).mem_nhds (e_q.map_source (mem_extChartAt_source q)))
  rw [extDeriv_pullback hα_diff hφ_diff (by simp; exact WithTop.coe_le_coe.mpr le_top)]
  have hcl_q := hclosed q
  simp only [exteriorDerivative] at hcl_q
  have hφu : φ u = e_q q := by simp [φ, q]
  rw [hφu]
  have hext_eq : extDeriv (formInChart form q) (e_q q) =
      extDerivWithin (formInChart form q) e_q.target (e_q q) := by
    simp only [extDeriv, extDerivWithin, e_q,
      fderivWithin_of_isOpen (isOpen_extChartAt_target q) (mem_extChartAt_target q)]
  rw [hext_eq]
  have hzero : extDerivWithin (formInChart form q) e_q.target (e_q q) = 0 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h := congrArg (fun α => α (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm (e_q q) (v i))) hcl_q
    change extDerivWithin (formInChart form q) e_q.target (e_q q)
        (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e_q q
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm (e_q q) (v i))) = 0 at h
    have harg : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e_q q
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm (e_q q) (v i))) = v := by
      funext i
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e_q q :=
        (mdifferentiableOn_extChartAt (I := 𝓘(ℝ, E)) (x := q)).mdifferentiableAt
          ((chartAt E q).open_source.mem_nhds (mem_chart_source E q))
      have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e_q.symm (e_q q) :=
        (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := q)).mdifferentiableAt
          ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q))
      have hleft : e_q.symm (e_q q) = q := e_q.left_inv (mem_extChartAt_source q)
      have h1' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e_q (e_q.symm (e_q q)) := by rwa [hleft]
      have h3 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (e_q q) h1' h2
      have h4 : e_q ∘ e_q.symm =ᶠ[𝓝 (e_q q)] id := by
        filter_upwards [(isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)] with z hz
        exact e_q.right_inv hz
      rw [hleft, h4.mfderiv_eq, mfderiv_id] at h3
      have hv := congrArg (fun L => L (v i)) h3
      exact hv.symm
    rw [harg] at h
    exact h
  rw [hzero]
  ext v
  rfl

end ChartIndependence

end OMA.P_mo_460442

open OMA.P_mo_460442 in
theorem OMA.solution : type_of% @OMA.S_mo_460442.main := by
  intro m p M _ _ _ _ _ form hform hclosed
  let E := EuclideanSpace ℝ (Fin m)
  have hball : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target := by
    intro x
    exact Metric.isOpen_iff.mp (isOpen_extChartAt_target x) _ (mem_extChartAt_target x)
  choose rad hrad_pos hrad_sub using hball
  let V : M → Set M := fun x =>
    (extChartAt 𝓘(ℝ, E) x).symm '' Metric.ball (extChartAt 𝓘(ℝ, E) x x) (rad x)
  have hV_open : ∀ x : M, IsOpen (V x) := by
    intro x
    have h1 : V x = (chartAt E x).source ∩ (chartAt E x) ⁻¹'
        Metric.ball (extChartAt 𝓘(ℝ, E) x x) (rad x) := by
      ext q
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · have h := (extChartAt 𝓘(ℝ, E) x).map_target (hrad_sub x hy)
          rwa [extChartAt_source] at h
        · change extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm y) ∈
            Metric.ball (extChartAt 𝓘(ℝ, E) x x) (rad x)
          rwa [(extChartAt 𝓘(ℝ, E) x).right_inv (hrad_sub x hy)]
      · rintro ⟨hq_src, hq_ball⟩
        have hq_src' : q ∈ (extChartAt 𝓘(ℝ, E) x).source := by
          rwa [extChartAt_source]
        refine ⟨extChartAt 𝓘(ℝ, E) x q, hq_ball, (extChartAt 𝓘(ℝ, E) x).left_inv hq_src'⟩
    rw [h1]
    exact (chartAt E x).continuousOn_toFun.isOpen_inter_preimage
      (chartAt E x).open_source Metric.isOpen_ball
  have hV_cover : (Set.univ : Set M) ⊆ ⋃ x : M, V x := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, extChartAt 𝓘(ℝ, E) x x, Metric.mem_ball_self (hrad_pos x),
      (extChartAt 𝓘(ℝ, E) x).left_inv (mem_extChartAt_source x)⟩
  obtain ⟨S, hS_count, hS_cover⟩ := TopologicalSpace.isOpen_iUnion_countable V hV_open
  classical
  let B : BallFamily E S :=
    { center := fun i => extChartAt 𝓘(ℝ, E) i.1 i.1
      radius := fun i => rad i.1
      radius_pos := fun i => hrad_pos i.1 }
  let N := DisjointBalls B
  have : Countable S := hS_count.to_subtype
  let : ChartedSpace E N := disjointBallsChartedSpace B
  have : HasGroupoid N (contDiffGroupoid ∞ 𝓘(ℝ, E)) := disjointBallsHasGroupoid B
  have : IsManifold 𝓘(ℝ, E) ∞ N := ⟨⟩
  let f : N → M := fun w => (extChartAt 𝓘(ℝ, E) w.1.1).symm w.2.1
  refine ⟨m, N, inferInstance, inferInstance, inferInstance,
    disjointBallsChartedSpace B, inferInstance, f, ?_, ?_, ?_⟩
  · intro q
    have hq : q ∈ ⋃ x ∈ S, V x := by
      rw [hS_cover]
      exact hV_cover (Set.mem_univ q)
    rcases Set.mem_iUnion₂.mp hq with ⟨x, hxS, y, hy, rfl⟩
    exact ⟨⟨⟨x, hxS⟩, ⟨y, hy⟩⟩, rfl⟩
  · refine ⟨PUnit, inferInstance, inferInstance, fun w => ?_⟩
    refine IsSubmersionAtOfComplement.mk_of_charts (prodUnitCLE E)
      (chartAt E w) (chartAt E w.1.1)
      (mem_chart_source E w)
      (by
        have h := (extChartAt 𝓘(ℝ, E) w.1.1).map_target (hrad_sub w.1.1 w.2.2)
        rwa [extChartAt_source] at h)
      (IsManifold.chart_mem_maximalAtlas w) (IsManifold.chart_mem_maximalAtlas w.1.1) ?_ ?_
    · rintro z ⟨⟨y, hy⟩, -, rfl⟩
      have h := (extChartAt 𝓘(ℝ, E) w.1.1).map_target (hrad_sub w.1.1 hy)
      rwa [extChartAt_source] at h
    · intro u hu
      have hub : u ∈ Metric.ball (B.center w.1) (B.radius w.1) := by
        rwa [← extChartAt_ball_target B w]
      simp only [Function.comp_apply, prodUnitCLE,
        ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hdom : ((chartAt E w).extend 𝓘(ℝ, E)).symm u = ⟨w.1, ⟨u, hub⟩⟩ :=
        extChartAt_ball_symm_apply B w hub
      change (extChartAt 𝓘(ℝ, E) w.1.1) (f (((chartAt E w).extend 𝓘(ℝ, E)).symm u)) = u
      rw [hdom]
      exact (extChartAt 𝓘(ℝ, E) w.1.1).right_inv (hrad_sub w.1.1 hub)
  · let η : Form (E := E) (M := N) p := fun w =>
      poincareHomotopy (B.center w.1) (formInChart form w.1.1) w.2.1
    have hformInChart_η : ∀ (w : N) {u : E},
        u ∈ Metric.ball (B.center w.1) (B.radius w.1) →
        formInChart η w u = poincareHomotopy (B.center w.1) (formInChart form w.1.1) u := by
      intro w u hu
      refine ContinuousAlternatingMap.ext fun v => ?_
      change η ((extChartAt 𝓘(ℝ, E) w).symm u)
          (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
            (extChartAt 𝓘(ℝ, E) w).target u (v i)) =
        poincareHomotopy (B.center w.1) (formInChart form w.1.1) u v
      have hmd := mfderivWithin_ballChart_symm B w hu
      have hsymm := extChartAt_ball_symm_apply B w hu
      have harg : (fun i => mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm
          (extChartAt 𝓘(ℝ, E) w).target u (v i)) = v := by
        funext i
        rw [hmd]; rfl
      rw [harg, hsymm]
      rfl
    refine ⟨η, ?_, ?_⟩
    · intro w
      rw [extChartAt_ball_target B w]
      have hω_smooth : ContDiffOn ℝ ∞ (formInChart form w.1.1)
          (Metric.ball (B.center w.1) (B.radius w.1)) :=
        (hform w.1.1).mono (hrad_sub w.1.1)
      exact (contDiffOn_poincareHomotopy hω_smooth).congr fun u hu => hformInChart_η w hu
    · ext w v
      have hex_η : exteriorDerivative η w =
          formInChart form w.1.1 w.2.1 := by
        have hchart : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w =
            ContinuousLinearMap.id ℝ E := mfderiv_ballChart B w
        have hstep : exteriorDerivative η w =
            extDerivWithin (formInChart η w) (extChartAt 𝓘(ℝ, E) w).target (extChartAt 𝓘(ℝ, E) w w) := by
          refine ContinuousAlternatingMap.ext fun u => ?_
          change extDerivWithin (formInChart η w) (extChartAt 𝓘(ℝ, E) w).target (extChartAt 𝓘(ℝ, E) w w)
              (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w (u i)) =
            extDerivWithin (formInChart η w) (extChartAt 𝓘(ℝ, E) w).target (extChartAt 𝓘(ℝ, E) w w) u
          congr 1
          funext i
          rw [hchart]; rfl
        rw [hstep, extChartAt_ball_target B w, extChartAt_ball_apply B w]
        have heq_nhds : formInChart η w =ᶠ[𝓝 w.2.1]
            poincareHomotopy (B.center w.1) (formInChart form w.1.1) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds w.2.2] with u hu
          exact hformInChart_η w hu
        have hext_eq : extDerivWithin (formInChart η w)
            (Metric.ball (B.center w.1) (B.radius w.1)) w.2.1 =
            extDeriv (poincareHomotopy (B.center w.1) (formInChart form w.1.1)) w.2.1 := by
          rw [heq_nhds.extDerivWithin_eq_nhds]
          simp only [extDerivWithin, extDeriv,
            fderivWithin_of_isOpen Metric.isOpen_ball w.2.2]
        rw [hext_eq]
        exact extDeriv_poincareHomotopy ((hform w.1.1).mono (hrad_sub w.1.1))
          (fun u hu => extDeriv_formInChart_eq_zero hform hclosed w.1.1 (hrad_sub w.1.1 hu))
          w.2.2
      have hpull_f : pullback f form w = formInChart form w.1.1 w.2.1 := by
        simp only [pullback, formInChart]
        have hfeq : f =ᶠ[𝓝 w] (extChartAt 𝓘(ℝ, E) w.1.1).symm ∘ extChartAt 𝓘(ℝ, E) w := by
          filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) w).mem_nhds
            (mem_extChartAt_source (I := 𝓘(ℝ, E)) w)] with z hz
          rw [extChartAt_source] at hz
          change z ∈ (ballChart B w.1).source at hz
          rcases hz with ⟨⟨y, hy⟩, -, rfl⟩
          change f ⟨w.1, ⟨y, hy⟩⟩ = (extChartAt 𝓘(ℝ, E) w.1.1).symm ((ballChart B w.1) ⟨w.1, ⟨y, hy⟩⟩)
          simp [f, ballChart]
        have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w.1.1).symm w.2.1 :=
          (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℝ, E)) (x := w.1.1)).mdifferentiableAt
            ((isOpen_extChartAt_target w.1.1).mem_nhds (hrad_sub w.1.1 w.2.2))
        have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w :=
          (mdifferentiableOn_extChartAt (I := 𝓘(ℝ, E)) (x := w)).mdifferentiableAt
            ((chartAt E w).open_source.mem_nhds (mem_chart_source E w))
        have hw_eq : extChartAt 𝓘(ℝ, E) w w = w.2.1 := extChartAt_ball_apply B w
        have hmd_f : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f w =
            mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w.1.1).symm
              (extChartAt 𝓘(ℝ, E) w.1.1).target w.2.1 := by
          have hmd1' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w.1.1).symm
              (extChartAt 𝓘(ℝ, E) w w) := hw_eq.symm ▸ hmd1
          have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) w hmd1' hmd2
          have hchart := mfderiv_ballChart B w
          rw [hfeq.mfderiv_eq, hcomp]
          ext u
          simp only [ContinuousLinearMap.comp_apply]
          have hchart_u : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w) w u = u := by
            rw [hchart]; rfl
          rw [hchart_u, hw_eq,
            mfderivWithin_eq_mfderiv
              (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
                ((isOpen_extChartAt_target w.1.1).uniqueDiffWithinAt (hrad_sub w.1.1 w.2.2))) hmd1]
          rfl
        rw [hmd_f]
        rfl
      rw [hpull_f, hex_η]
