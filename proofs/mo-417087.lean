import OMAStatements.S_mo_417087
import Mathlib


theorem key417 {X : Type} [MetricSpace X] (K : Set X) (f : X → ℝ)
    (hlc : IsLocallyConstant (fun x : (Kᶜ : Set X) => f x)) (γ : ℝ → X) (L : ℝ) (hL : 0 ≤ L)
    (hiso : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, dist (γ s) (γ t) = |s - t|)
    (hout : ∀ s ∈ Set.Icc 0 L, γ s ∉ K) : f (γ 0) = f (γ L) := by
  have hI : Isometry (fun s : Set.Icc (0:ℝ) L => γ s) :=
    Isometry.of_dist_eq fun s t => by rw [hiso s s.2 t t.2, Subtype.dist_eq, Real.dist_eq]
  let φ : Set.Icc (0:ℝ) L → (Kᶜ : Set X) := fun s => ⟨γ s, hout s s.2⟩
  have hφ : Continuous φ := hI.continuous.subtype_mk _
  haveI : PreconnectedSpace (Set.Icc (0:ℝ) L) := Subtype.preconnectedSpace isPreconnected_Icc
  have := (hlc.comp_continuous hφ).apply_eq_of_preconnectedSpace ⟨0, le_rfl, hL⟩ ⟨L, hL, le_rfl⟩
  simpa [φ] using this

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := by
  intro X _ _ hgeo
  refine ⟨?_, ?_, ?_⟩
  · ext f
    constructor
    · rintro ⟨K, hK, hlc⟩
      rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
      · refine Set.mem_add.mpr ⟨f, ⟨continuous_of_discreteTopology, ∅, isCompact_empty, ?_⟩, 0,
          ⟨∅, isCompact_empty, fun x _ => rfl⟩, add_zero f⟩
        exact Set.toFinite _
      obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall x0
      obtain ⟨R, hRnn, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall x0 R :=
        ⟨max R0 0, le_max_right _ _, hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
      set C : Set X := {x | R + 1 ≤ dist x x0} with hCdef
      have hCcl : IsClosed C := isClosed_le continuous_const (continuous_id.dist continuous_const)
      have hCK : C ⊆ Kᶜ := by
        intro x hx hxK
        have := hR hxK
        rw [Metric.mem_closedBall] at this
        simp only [hCdef, Set.mem_ofPred_eq] at hx
        linarith
      have hfc : ContinuousOn f Kᶜ := by
        rw [continuousOn_iff_continuous_restrict]; exact hlc.continuous
      let fC : C(C, ℝ) := ⟨C.restrict f, (hfc.mono hCK).restrict⟩
      obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hCcl fC
      have hgf : ∀ x ∈ C, g x = f x := by
        intro x hx
        have := congrArg (fun F : C(C, ℝ) => F ⟨x, hx⟩) hg
        exact this
      -- values on the far region
      have hgeo' : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
          ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := hgeo
      obtain ⟨T, hTS, hTfin, hTcov⟩ := finite_cover_balls_of_compact
        (isCompact_sphere x0 (R + 1)) (show (0:ℝ) < 1 / 4 by norm_num)
      have hfar : ∀ y, R + 1 < dist y x0 → f y ∈ f '' T := by
        intro y hy
        obtain ⟨γ, hγ0, hγ1, hγi⟩ := hgeo' x0 y
        set D := dist x0 y with hD
        have hD' : R + 1 < D := by rw [hD, dist_comm]; exact hy
        set z := γ (R + 1) with hz
        have hzx : dist z x0 = R + 1 := by
          rw [dist_comm, ← hγ0, hz, hγi 0 ⟨le_rfl, by linarith⟩ (R + 1) ⟨by linarith, by linarith⟩]
          rw [abs_of_nonpos (by linarith)]; ring
        have hzy : f z = f y := by
          have := key417 K f hlc (fun s => γ (R + 1 + s)) (D - (R + 1)) (by linarith)
            (fun s hs t ht => by
              rw [hγi _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
              congr 1; ring)
            (fun s hs => by
              apply hCK
              simp only [hCdef, Set.mem_ofPred_eq]
              rw [dist_comm, ← hγ0, hγi 0 ⟨le_rfl, by linarith⟩ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
              rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.1])
          simp only [add_zero] at this
          rw [this, show R + 1 + (D - (R + 1)) = D by ring, hγ1]
        have hzS : z ∈ Metric.sphere x0 (R + 1) := by rw [Metric.mem_sphere]; exact hzx
        obtain ⟨c, hcT, hzc⟩ := Set.mem_iUnion₂.mp (hTcov hzS)
        rw [Metric.mem_ball] at hzc
        have hcS := hTS hcT
        rw [Metric.mem_sphere] at hcS
        obtain ⟨δ, hδ0, hδ1, hδi⟩ := hgeo' z c
        have hzc' : f z = f c := by
          have := key417 K f hlc δ (dist z c) dist_nonneg hδi (fun s hs => by
            intro hsK
            have h3 := hR hsK
            rw [Metric.mem_closedBall] at h3
            have h1 : dist (δ s) z = s := by
              rw [← hδ0, hδi s hs 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, abs_of_nonneg hs.1]
            have h2 := dist_triangle z (δ s) x0
            rw [dist_comm z (δ s), h1] at h2
            linarith [hs.2])
          rwa [hδ0, hδ1] at this
        exact ⟨c, hcT, by rw [← hzc', hzy]⟩
      refine Set.mem_add.mpr ⟨g, ⟨g.continuous, Metric.closedBall x0 (R + 1),
        isCompact_closedBall _ _, ?_⟩, f - g, ⟨Metric.closedBall x0 (R + 1),
        isCompact_closedBall _ _, ?_⟩, by simp⟩
      · apply (hTfin.image f).subset
        rintro _ ⟨y, hy, rfl⟩
        rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        rw [hgf y (by simp only [hCdef, Set.mem_ofPred_eq]; linarith)]
        exact hfar y hy
      · intro x hx
        rw [Metric.mem_closedBall, not_le] at hx
        simp only [Pi.sub_apply]
        rw [hgf x (by simp only [hCdef, Set.mem_ofPred_eq]; linarith), sub_self]
    · intro hf
      obtain ⟨g, ⟨hgc, K1, hK1, hfin⟩, h, ⟨K2, hK2, h0⟩, rfl⟩ := Set.mem_add.mp hf
      refine ⟨K1 ∪ K2, hK1.union hK2, ?_⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hxK1 : (x : X) ∉ K1 := fun h => x.2 (Or.inl h)
      have hxK2 : (x : X) ∉ K2 := fun h => x.2 (Or.inr h)
      have hopen : IsOpen ((g '' K1ᶜ \ {g x})ᶜ) := ((hfin.diff).isClosed).isOpen_compl
      have hxin : g x ∈ (g '' K1ᶜ \ {g x})ᶜ := by simp
      have hcont : Continuous (fun y : ((K1 ∪ K2)ᶜ : Set X) => g y) := hgc.comp continuous_subtype_val
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hxin)] with y hy
      have hyK1 : (y : X) ∉ K1 := fun h => y.2 (Or.inl h)
      have hyK2 : (y : X) ∉ K2 := fun h => y.2 (Or.inr h)
      simp only [Pi.add_apply, h0 _ hyK2, h0 _ hxK2, add_zero]
      by_contra hne
      exact hy ⟨⟨y, hyK1, rfl⟩, hne⟩
  · ext f
    constructor
    · rintro ⟨hc, K, hK, h0⟩
      refine ⟨⟨K, hK, h0⟩, hc, K, hK, (Set.finite_singleton (0:ℝ)).subset ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact h0 x hx
    · rintro ⟨⟨K, hK, h0⟩, hc, -⟩
      exact ⟨hc, K, hK, h0⟩
  · ext f
    constructor
    · rintro ⟨hc, K, hK, h0⟩
      exact ⟨⟨K, hK, h0⟩, hc⟩
    · rintro ⟨⟨K, hK, h0⟩, hc⟩
      exact ⟨hc, K, hK, h0⟩
