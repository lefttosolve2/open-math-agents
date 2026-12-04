import OMAStatements.S_mo_417087
import Mathlib

namespace OMA.MO417087
open OMA.S_mo_417087 Set Metric
open scoped Pointwise

variable {X : Type} [MetricSpace X]

theorem ev_const {K : Set X} (hKc : IsClosed K) {g : X → ℝ}
    (hg : IsLocallyConstant (fun x : (Kᶜ : Set X) => g x)) {y : X} (hy : y ∉ K) :
    ∀ᶠ z in nhds y, g z = g y := by
  have hopen : IsOpen ((fun x : (Kᶜ : Set X) => g x) ⁻¹' {g y}) := IsLocallyConstant.iff_isOpen_fiber.mp hg _
  have hmem : (⟨y, hy⟩ : (Kᶜ : Set X)) ∈ (fun x : (Kᶜ : Set X) => g x) ⁻¹' {g y} := rfl
  have h1 := hopen.mem_nhds hmem
  rw [mem_nhds_subtype] at h1
  obtain ⟨u, hu, hsub⟩ := h1
  filter_upwards [hu, hKc.compl_mem_nhds hy] with z hzu hzK
  have : (⟨z, hzK⟩ : (Kᶜ : Set X)) ∈ (fun x : (Kᶜ : Set X) => g x) ⁻¹' {g y} := hsub hzu
  exact this

theorem const_on_path {K : Set X} {g : X → ℝ} (hg : IsLocallyConstant (fun x : (Kᶜ : Set X) => g x))
    (γ : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hK : ∀ t ∈ Icc a b, γ t ∉ K) : g (γ a) = g (γ b) := by
  let φ : Icc a b → (Kᶜ : Set X) := fun t => ⟨γ t, hK t t.2⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact hγ.domRestrict
  have h := hg.comp_continuous hφ
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact h.apply_eq_of_preconnectedSpace ⟨a, left_mem_Icc.mpr hab⟩ ⟨b, right_mem_Icc.mpr hab⟩

theorem geo_cont {γ : ℝ → X} {d : ℝ}
    (h : ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, dist (γ s) (γ t) = |s - t|) :
    ContinuousOn γ (Icc 0 d) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [h a ha b hb, ← Real.dist_eq]
  exact hab

theorem bf_sub [ProperSpace X] (hX : IsGeodesic X) (g : X → ℝ) (hg : g ∈ Bf X) :
    g ∈ Cf X + Bc X := by
  obtain ⟨K, hK, hgl⟩ := hg
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x0⟩⟩
  · refine Set.mem_add.mpr ⟨g, ⟨?_, ∅, isCompact_empty, ?_⟩, 0, ⟨∅, isCompact_empty, fun x _ => rfl⟩,
      add_zero g⟩
    · exact continuous_def.mpr (fun s _ => by rw [Set.eq_empty_of_isEmpty (g ⁻¹' s)]; exact isOpen_empty)
    · exact (Set.finite_empty).subset (by rintro _ ⟨x, _, _⟩; exact isEmptyElim x)
  obtain ⟨R0, hR0⟩ : ∃ R0, K ⊆ closedBall x0 R0 := hK.isBounded.subset_closedBall x0
  set R := max R0 0 with hRdef
  have hR0le : R0 ≤ R := le_max_left R0 0
  have hRnn : 0 ≤ R := le_max_right R0 0
  have hKR : ∀ y, R < dist y x0 → y ∉ K := by
    intro y hy hyK
    have := hR0 hyK
    rw [mem_closedBall] at this
    linarith
  set F := {y : X | R + 1 ≤ dist y x0} with hFdef
  have hFc : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  obtain ⟨t, htS, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere x0 (R + 1/2)) (by norm_num : (0:ℝ) < 1/4)
  have key : ∀ y ∈ F, ∃ s ∈ t, g y = g s := by
    intro y hy
    obtain ⟨γ, hγ0, hγ1, hγd⟩ := hX x0 y
    have hd : R + 1 ≤ dist x0 y := by rw [dist_comm]; exact hy
    have hdist0 : ∀ a ∈ Icc 0 (dist x0 y), dist (γ a) x0 = a := by
      intro a ha
      have := hγd a ha 0 ⟨le_refl 0, dist_nonneg⟩
      rw [hγ0] at this
      rw [this, sub_zero, abs_of_nonneg ha.1]
    have hzmem : R + 1/2 ∈ Icc 0 (dist x0 y) := ⟨by linarith, by linarith⟩
    have hz : γ (R + 1/2) ∈ sphere x0 (R + 1/2) := by
      rw [mem_sphere]; exact hdist0 _ hzmem
    have hzy : g (γ (R + 1/2)) = g y := by
      have := const_on_path hgl γ (by linarith : R + 1/2 ≤ dist x0 y)
        ((geo_cont hγd).mono (Icc_subset_Icc hzmem.1 le_rfl)) ?_
      · rw [hγ1] at this; exact this
      · intro a ha
        apply hKR
        rw [hdist0 a ⟨by linarith [ha.1], ha.2⟩]
        linarith [ha.1]
    have hcz := hcov hz
    rw [mem_iUnion₂] at hcz
    obtain ⟨s, hs, hzs⟩ := hcz
    obtain ⟨σ, hσ0, hσ1, hσd⟩ := hX (γ (R + 1/2)) s
    have he : dist (γ (R + 1/2)) s < 1/4 := hzs
    have hzsg : g (γ (R + 1/2)) = g s := by
      have := const_on_path hgl σ dist_nonneg (geo_cont hσd) ?_
      · rw [hσ0, hσ1] at this; exact this
      · intro a ha
        apply hKR
        have h1 : dist (γ (R + 1/2)) (σ a) = a := by
          have := hσd 0 ⟨le_refl 0, dist_nonneg⟩ a ha
          rw [hσ0] at this
          rw [this, zero_sub, abs_neg, abs_of_nonneg ha.1]
        have h2 : dist (γ (R + 1/2)) x0 = R + 1/2 := hz
        have := dist_triangle (γ (R + 1/2)) (σ a) x0
        linarith [ha.2]
    exact ⟨s, hs, hzy.symm.trans hzsg⟩
  have hgF : ContinuousOn g F := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have hy' : R + 1 ≤ dist y x0 := hy
    have hyK : y ∉ K := hKR y (by linarith)
    have hev := ev_const hK.isClosed hgl hyK
    exact continuousAt_const.congr (hev.mono fun z hz => hz.symm)
  obtain ⟨h, hh⟩ := ContinuousMap.exists_restrict_eq hFc ⟨F.domRestrict g, hgF.domRestrict⟩
  have hhF : ∀ y ∈ F, h y = g y := by
    intro y hy
    have := congrArg (fun φ : C(F, ℝ) => φ ⟨y, hy⟩) hh
    exact this
  have hLF : ∀ y, y ∉ closedBall x0 (R + 1) → y ∈ F := by
    intro y hy
    rw [mem_closedBall, not_le] at hy
    exact hy.le
  refine Set.mem_add.mpr ⟨h, ⟨h.continuous, closedBall x0 (R + 1), isCompact_closedBall x0 (R + 1), ?_⟩,
    g - h, ⟨closedBall x0 (R + 1), isCompact_closedBall x0 (R + 1), ?_⟩, ?_⟩
  · apply (htf.image g).subset
    rintro _ ⟨y, hy, rfl⟩
    have hyF := hLF y hy
    obtain ⟨s, hs, hgs⟩ := key y hyF
    exact ⟨s, hs, by rw [hhF y hyF, hgs]⟩
  · intro y hy
    have hyF := hLF y hy
    simp [hhF y hyF]
  · funext x; simp

theorem add_sub_bf (f : X → ℝ) (hf : f ∈ Cf X + Bc X) : f ∈ Bf X := by
  obtain ⟨h, ⟨hc, K1, hK1, hfin⟩, b, ⟨K2, hK2, hb⟩, rfl⟩ := Set.mem_add.mp hf
  refine ⟨K1 ∪ K2, hK1.union hK2, ?_⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro v
  have hS : IsClosed ((h '' K1ᶜ) \ {v}) := (hfin.subset sdiff_subset).isClosed
  have heq : (fun x : ((K1 ∪ K2)ᶜ : Set X) => (h + b) x) ⁻¹' {v} =
      ((fun x : ((K1 ∪ K2)ᶜ : Set X) => h x) ⁻¹' ((h '' K1ᶜ) \ {v}))ᶜ := by
    ext ⟨x, hx⟩
    have hxK1 : x ∉ K1 := fun h' => hx (Or.inl h')
    have hxK2 : x ∉ K2 := fun h' => hx (Or.inr h')
    simp only [mem_preimage, Pi.add_apply, mem_singleton_iff, mem_compl_iff,
      mem_sdiff, mem_image]
    rw [hb x hxK2, add_zero]
    constructor
    · rintro rfl ⟨_, h2⟩; exact h2 rfl
    · intro H; by_contra hne; exact H ⟨⟨x, hxK1, rfl⟩, hne⟩
  rw [heq]
  exact (hS.preimage (hc.comp continuous_subtype_val)).isOpen_compl

end OMA.MO417087

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := by
  intro X _ _ hX
  refine ⟨?_, ?_, ?_⟩
  · ext f
    exact ⟨OMA.MO417087.bf_sub hX f, OMA.MO417087.add_sub_bf f⟩
  · ext f
    constructor
    · rintro ⟨hc, K, hK, hz⟩
      refine ⟨⟨K, hK, hz⟩, hc, K, hK, (Set.finite_singleton (0:ℝ)).subset ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hz x hx
    · rintro ⟨⟨K, hK, hz⟩, hc, _⟩
      exact ⟨hc, K, hK, hz⟩
  · ext f
    constructor
    · rintro ⟨hc, K, hK, hz⟩
      exact ⟨⟨K, hK, hz⟩, hc⟩
    · rintro ⟨⟨K, hK, hz⟩, hc⟩
      exact ⟨hc, K, hK, hz⟩
