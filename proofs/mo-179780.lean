import OMAStatements.S_mo_179780
import Mathlib

open scoped OnePoint
open Filter Topology Set

theorem S179780_fwd (slice : ℕ → Type) [∀ n, TopologicalSpace (slice n)]
    [∀ n, DiscreteTopology (slice n)] (f : (Σ n, slice n) → ℂ) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B)
    (htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : slice n, ‖f ⟨n, x⟩‖ < ε) :
    ∃ F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ), F ∞ = 0 ∧ ∀ n (x : slice n),
      F ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) = f ⟨n, x⟩ := by
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) B) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 B)
  let g : ∀ n, slice n → Metric.closedBall (0 : ℂ) B :=
    fun n x => ⟨f ⟨n, x⟩, mem_closedBall_zero_iff.mpr (hB _)⟩
  have hg : ∀ n, Continuous (g n) := fun n => continuous_of_discreteTopology
  let G : (Σ n, StoneCech (slice n)) → ℂ := fun p => ((stoneCechExtend (hg p.1) p.2 : Metric.closedBall (0 : ℂ) B) : ℂ)
  have hGc : Continuous G :=
    continuous_sigma fun n => continuous_subtype_val.comp (continuous_stoneCechExtend (hg n))
  have hGu : ∀ n (x : slice n), G ⟨n, stoneCechUnit x⟩ = f ⟨n, x⟩ := fun n x => by
    show ((stoneCechExtend (hg n) (stoneCechUnit x) : Metric.closedBall (0 : ℂ) B) : ℂ) = f ⟨n, x⟩
    rw [stoneCechExtend_stoneCechUnit]
  have hGb : ∀ n (r : ℝ), (∀ x : slice n, ‖f ⟨n, x⟩‖ ≤ r) →
      ∀ y : StoneCech (slice n), ‖G ⟨n, y⟩‖ ≤ r := by
    intro n r hr y
    refine denseRange_stoneCechUnit.induction_on y ?_ ?_
    · exact isClosed_le (continuous_norm.comp (hGc.comp continuous_sigmaMk)) continuous_const
    · intro x
      rw [hGu]
      exact hr x
  have htend : Tendsto G (coclosedCompact (Σ n, StoneCech (slice n))) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
    rw [Filter.Eventually, hasBasis_coclosedCompact.mem_iff]
    refine ⟨⋃ n ∈ Set.Iio N, range (Sigma.mk n), ⟨?_, ?_⟩, ?_⟩
    · exact (Set.finite_Iio N).isClosed_biUnion fun n _ => isClosed_range_sigmaMk
    · exact (Set.finite_Iio N).isCompact_biUnion fun n _ => isCompact_range continuous_sigmaMk
    · rintro ⟨n, y⟩ hny
      have hn : N ≤ n := by
        by_contra h
        exact hny (Set.mem_biUnion (show n ∈ Set.Iio N from not_le.mp h) ⟨y, rfl⟩)
      show dist (G ⟨n, y⟩) 0 < ε
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hGb n (ε / 2) (fun x => (hN n hn x).le) y) (half_lt_self hε)
  exact ⟨OnePoint.continuousMapMk ⟨G, hGc⟩ 0 htend, rfl, fun n x => hGu n x⟩

theorem S179780_uniq (slice : ℕ → Type) [∀ n, TopologicalSpace (slice n)]
    [∀ n, DiscreteTopology (slice n)] (f : (Σ n, slice n) → ℂ)
    (F₁ F₂ : C(OnePoint (Σ n, StoneCech (slice n)), ℂ))
    (h1 : F₁ ∞ = 0 ∧ ∀ n (x : slice n),
      F₁ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) = f ⟨n, x⟩)
    (h2 : F₂ ∞ = 0 ∧ ∀ n (x : slice n),
      F₂ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) = f ⟨n, x⟩) : F₁ = F₂ := by
  ext z
  induction z using OnePoint.rec with
  | infty => rw [h1.1, h2.1]
  | coe p =>
    obtain ⟨n, y⟩ := p
    have hc1 : Continuous fun y : StoneCech (slice n) =>
        F₁ ↑(⟨n, y⟩ : Σ n, StoneCech (slice n)) :=
      F₁.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk)
    have hc2 : Continuous fun y : StoneCech (slice n) =>
        F₂ ↑(⟨n, y⟩ : Σ n, StoneCech (slice n)) :=
      F₂.continuous.comp (OnePoint.continuous_coe.comp continuous_sigmaMk)
    have h := stoneCech_hom_ext hc1 hc2 (funext fun x => by
      show F₁ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n))
        = F₂ ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n))
      rw [h1.2, h2.2])
    exact congrFun h y

theorem S179780_bwd (slice : ℕ → Type) [∀ n, TopologicalSpace (slice n)]
    [∀ n, DiscreteTopology (slice n)] (f : (Σ n, slice n) → ℂ)
    (F : C(OnePoint (Σ n, StoneCech (slice n)), ℂ)) (hF0 : F ∞ = 0)
    (hFu : ∀ n (x : slice n),
      F ↑(⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) = f ⟨n, x⟩) :
    (∃ B ≥ 0, ∀ x, ‖f x‖ ≤ B) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : slice n, ‖f ⟨n, x⟩‖ < ε := by
  constructor
  · obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun ⟨n, x⟩ => ?_⟩
    rw [← hFu n x]
    exact (hB _ (mem_univ _)).trans (le_max_left _ _)
  · intro ε hε
    have hopen : IsOpen {z : OnePoint (Σ n, StoneCech (slice n)) | ‖F z‖ < ε} :=
      isOpen_lt (continuous_norm.comp F.continuous) continuous_const
    have hmem : ∞ ∈ {z : OnePoint (Σ n, StoneCech (slice n)) | ‖F z‖ < ε} := by
      show ‖F ∞‖ < ε
      rw [hF0, norm_zero]
      exact hε
    have hK := ((OnePoint.isOpen_iff_of_mem hmem).mp hopen).2
    have hcov : ∀ p : (Σ n, StoneCech (slice n)), p ∈ ⋃ n : ℕ,
        range (@Sigma.mk ℕ (fun n => StoneCech (slice n)) n) := by
      rintro ⟨n, y⟩
      exact mem_iUnion.mpr ⟨n, mem_range_self y⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun n : ℕ => range (@Sigma.mk ℕ (fun n => StoneCech (slice n)) n))
      (fun n => isOpen_range_sigmaMk) (fun p _ => hcov p)
    refine ⟨t.sup id + 1, fun n hn x => ?_⟩
    by_contra hcon
    have hin : (⟨n, stoneCechUnit x⟩ : Σ n, StoneCech (slice n)) ∈
        ((↑) ⁻¹' {z : OnePoint (Σ n, StoneCech (slice n)) | ‖F z‖ < ε})ᶜ := by
      intro h
      apply hcon
      rw [← hFu n x]
      exact h
    obtain ⟨m, hm⟩ := mem_iUnion.mp (ht hin)
    obtain ⟨hmt, y, hy⟩ := mem_iUnion.mp hm
    have hmn : m = n := congrArg Sigma.fst hy
    have hle := Finset.le_sup (f := id) hmt
    simp only [id] at hle
    omega

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  intro slice _ _ f
  constructor
  · rintro ⟨⟨B, _, hB⟩, htail⟩
    obtain ⟨F, hF⟩ := S179780_fwd slice f B hB htail
    exact ⟨F, hF, fun F' hF' => S179780_uniq slice f F' F hF' hF⟩
  · rintro ⟨F, ⟨hF0, hFu⟩, -⟩
    exact S179780_bwd slice f F hF0 hFu
