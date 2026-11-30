import OMAStatements.S_mo_352704
import Mathlib

namespace OMA.P352704
open OMA.S_mo_352704 Filter Topology

variable {X : Type*} [TopologicalSpace X]

lemma eval_le_norm (g : Functions X) (x : X) : |g x| ≤ ‖g‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact g.toBCF.norm_coe_le_norm x

lemma norm_le_of (g : Functions X) (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, |g x| ≤ c) : ‖g‖ ≤ c := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hc]
  exact h

lemma jointly : Continuous (fun p : X × Functions X => p.2 p.1) := by
  have h1 : Continuous (fun p : X × Functions X => (p.2.toBCF, p.1)) :=
    (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_snd).prodMk continuous_fst
  exact (continuous_eval (F := BoundedContinuousFunction X ℝ)).comp h1

lemma dominate (K : Set (Functions X)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hKδ : ∀ g ∈ K, ‖g‖ ≤ δ) :
    ∃ h : Functions X, ‖h‖ ≤ δ ∧ ∀ g ∈ K, ∀ x, |g x| ≤ h x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let Φ0 : X → C(K, ℝ) := fun x => ⟨fun g => g.1 x,
    jointly.comp ((continuous_const (y := x)).prodMk continuous_subtype_val)⟩
  have hΦ : Continuous Φ0 := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact jointly.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hle : ∀ x (g : Functions X), g ∈ K → |g x| ≤ ‖Φ0 x‖ :=
    fun x g hg => (Φ0 x).norm_coe_le_norm ⟨g, hg⟩
  have hup : ∀ x c, 0 ≤ c → (∀ g ∈ K, |g x| ≤ c) → ‖Φ0 x‖ ≤ c := by
    intro x c hc h
    rw [ContinuousMap.norm_le _ hc]
    rintro ⟨g, hg⟩
    exact h g hg
  have hzero : Tendsto (fun x => ‖Φ0 x‖) (cocompact X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t, htK, htfin, hcov⟩ := hK.finite_cover_balls (e := ε / 3) (by positivity)
    have hev : ∀ᶠ x in cocompact X, ∀ g ∈ t, |g x| < ε / 3 := by
      rw [Filter.eventually_all_finite htfin]
      intro g _
      have h1 : Tendsto (fun x => g x) (cocompact X) (𝓝 0) := g.zero_at_infty'
      have h2 := (Metric.tendsto_nhds.1 h1) (ε / 3) (by positivity)
      filter_upwards [h2] with x hx
      rwa [Real.dist_eq, sub_zero] at hx
    filter_upwards [hev] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h5 : ‖Φ0 x‖ ≤ 2 * (ε / 3) := by
      apply hup x _ (by positivity)
      intro g hg
      obtain ⟨gi, hgi, hball⟩ := Set.mem_iUnion₂.1 (hcov hg)
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have h1 := eval_le_norm (g - gi) x
      rw [ZeroAtInftyContinuousMap.sub_apply] at h1
      have h2 := hx gi hgi
      have h3 := abs_sub_abs_le_abs_sub (g x) (gi x)
      linarith
    linarith
  refine ⟨⟨⟨fun x => ‖Φ0 x‖, continuous_norm.comp hΦ⟩, hzero⟩, ?_, ?_⟩
  · apply norm_le_of _ δ hδ
    intro x
    change |‖Φ0 x‖| ≤ δ
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hup x δ hδ (fun g hg => (eval_le_norm g x).trans (hKδ g hg))
  · intro g hg x
    exact hle x g hg

lemma pos_bound (ν : PositiveDual X) (d h : Functions X) (hd : ∀ x, |d x| ≤ h x) :
    |ν.val d| ≤ ν.val h := by
  have h1 := ν.2 (h - d) (fun x => by
    rw [ZeroAtInftyContinuousMap.sub_apply]
    have := hd x
    have := le_abs_self (d x)
    linarith)
  have h2 := ν.2 (h + d) (fun x => by
    rw [ZeroAtInftyContinuousMap.add_apply]
    have := hd x
    have := neg_abs_le (d x)
    linarith)
  rw [map_sub] at h1
  rw [map_add] at h2
  rw [abs_le]
  constructor <;> linarith

end OMA.P352704

open OMA.S_mo_352704 OMA.P352704 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_352704.main := by
  intro X _ _ _
  apply le_antisymm
  · apply le_of_nhds_le_nhds
    intro μ
    rw [nhds_induced, nhds_induced, ← Filter.tendsto_iff_comap]
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpt : ∀ (f : Functions X) (η : ℝ), 0 < η →
        ∀ᶠ ν in comap (fun μ : PositiveDual X => fun f : Functions X => μ.val f)
          (𝓝 (fun f : Functions X => μ.val f)), |ν.val f - μ.val f| < η := by
      intro f η hη
      have h1 : Tendsto (fun ν : PositiveDual X => fun f : Functions X => ν.val f)
          (comap (fun μ : PositiveDual X => fun f : Functions X => μ.val f)
          (𝓝 (fun f : Functions X => μ.val f))) (𝓝 (fun f : Functions X => μ.val f)) :=
        tendsto_comap
      have h2 := (tendsto_pi_nhds.1 h1) f
      have h3 := (Metric.tendsto_nhds.1 h2) η hη
      filter_upwards [h3] with ν hν
      rwa [Real.dist_eq] at hν
    have hB : 0 ≤ ‖μ.val‖ := μ.val.opNorm_nonneg
    obtain ⟨δ, hδ, hBδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖μ.val‖ * δ < ε / 4 := by
      refine ⟨ε / (4 * (‖μ.val‖ + 1)), by positivity, ?_⟩
      have e : (‖μ.val‖ + 1) * (ε / (4 * (‖μ.val‖ + 1))) = ε / 4 := by
        field_simp
      have : 0 < ε / (4 * (‖μ.val‖ + 1)) := by positivity
      nlinarith
    have hK' : IsCompact (((fun p : Functions X × Functions X => p.1 - p.2) '' (K ×ˢ K)) ∩
        Metric.closedBall 0 δ) :=
      ((hK.prod hK).image continuous_sub).inter_right Metric.isClosed_closedBall
    obtain ⟨h, hhn, hh⟩ := dominate _ hK' δ hδ.le
      (fun g hg => by simpa using hg.2)
    obtain ⟨t, htK, htfin, hcov⟩ := hK.finite_cover_balls hδ
    have hev1 := hpt h (ε / 4) (by positivity)
    have hev2 := (Filter.eventually_all_finite htfin).2
      (fun g (_ : g ∈ t) => hpt g (ε / 4) (by positivity))
    filter_upwards [hev1, hev2] with ν hν1 hν2
    intro g hg
    obtain ⟨gi, hgi, hball⟩ := Set.mem_iUnion₂.1 (hcov hg)
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have hdK : g - gi ∈ ((fun p : Functions X × Functions X => p.1 - p.2) '' (K ×ˢ K)) ∩
        Metric.closedBall 0 δ :=
      ⟨⟨(g, gi), ⟨hg, htK hgi⟩, rfl⟩, by rw [mem_closedBall_zero_iff]; exact hball.le⟩
    have hdom := hh _ hdK
    have b1 := pos_bound ν (g - gi) h hdom
    have b2 := pos_bound μ (g - gi) h hdom
    have b3 : μ.val h ≤ ‖μ.val‖ * δ := by
      have h6 := μ.val.le_opNorm h
      rw [Real.norm_eq_abs] at h6
      have h7 := le_abs_self (μ.val h)
      have h8 := mul_le_mul_of_nonneg_left hhn hB
      linarith
    have b4 := hν2 gi hgi
    rw [map_sub] at b1 b2
    change dist (μ.val g) (ν.val g) < ε
    rw [Real.dist_eq]
    rw [abs_lt] at hν1 b4 ⊢
    rw [abs_le] at b1 b2
    constructor <;> linarith
  · have hc : Continuous (fun φ : C(Functions X, ℝ) => (φ : Functions X → ℝ)) :=
      continuous_coeFun
    have h1 := induced_mono (g := asMap (X := X)) (continuous_iff_le_induced.1 hc)
    rw [induced_compose] at h1
    exact h1
