import OMAStatements.S_mo_393042

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.X_mo_393042

theorem forward {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧ (∫⁻ p, edist p.1 p.2 ∂π) < ε) :
    ∃ S : Set X, IsClosed S ∧ TopologicalSpace.IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S) := by
  choose F π hπ hF hc using fun k : ℕ => h ((k : ℝ≥0∞) + 1)⁻¹ (by simp)
  set S := closure (⋃ k, ((F k : Finset X) : Set X)) with hS
  refine ⟨S, isClosed_closure, ?_, ?_⟩
  · exact (Set.countable_iUnion fun k => (F k).countable_toSet).isSeparable.closure
  have hmeas : Measurable fun x => Metric.infEDist x S := Metric.continuous_infEDist.measurable
  have hle : ∀ k : ℕ, ∫⁻ x, Metric.infEDist x S ∂μ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    rw [← hπ k, lintegral_map hmeas measurable_fst]
    refine le_trans (lintegral_mono_ae ?_) (hc k).le
    filter_upwards [hF k] with p hp
    exact Metric.infEDist_le_edist_of_mem (subset_closure (Set.mem_iUnion.mpr ⟨k, hp⟩))
  have hzero : ∫⁻ x, Metric.infEDist x S ∂μ = 0 := by
    have ht : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact le_antisymm (ge_of_tendsto' ht hle) (zero_le)
  rw [lintegral_eq_zero_iff hmeas] at hzero
  filter_upwards [hzero] with x hx
  have : Metric.infEDist x S = 0 := hx
  rw [← Metric.mem_closure_iff_infEDist_zero, closure_closure] at this
  exact this

section back

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def U (u : ℕ → X) (δ : ℝ) (J : ℕ) : Set X := {x | ∃ j < J, dist x (u j) < δ}

theorem U_open (u : ℕ → X) (δ : ℝ) (J : ℕ) : IsOpen (U u δ J) := by
  have : U u δ J = ⋃ j ∈ Finset.range J, Metric.ball (u j) δ := by
    ext x; simp [U, Metric.mem_ball]
  rw [this]; exact isOpen_biUnion fun j _ => Metric.isOpen_ball

open Classical in
noncomputable def T (u : ℕ → X) (δ : ℝ) (x₀ : X) : ℕ → X → X
  | 0 => fun _ => x₀
  | J + 1 => fun x => if x ∈ U u δ J then T u δ x₀ J x else if dist x (u J) < δ then u J else x₀

open Classical in
theorem T_props (u : ℕ → X) (δ : ℝ) (x₀ : X) (J : ℕ) :
    Measurable (T u δ x₀ J) ∧ (∀ x, T u δ x₀ J x ∈ insert x₀ ((Finset.range J).image u)) ∧
    (∀ x ∈ U u δ J, dist x (T u δ x₀ J x) < δ) ∧ (∀ x ∉ U u δ J, T u δ x₀ J x = x₀) := by
  induction J with
  | zero =>
    refine ⟨measurable_const, fun x => by simp [T], fun x hx => ?_, fun x _ => rfl⟩
    simp [U] at hx
  | succ J ih =>
    obtain ⟨hm, hr, hin, hout⟩ := ih
    refine ⟨?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · refine Measurable.ite (U_open u δ J).measurableSet hm ?_
      have hb : MeasurableSet {x : X | dist x (u J) < δ} := Metric.isOpen_ball.measurableSet
      exact Measurable.ite hb measurable_const measurable_const
    · simp only [T]
      split_ifs
      · have := hr x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at this ⊢
        rcases this with h | ⟨a, ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, by omega, h⟩
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨J, by omega, rfl⟩
      · simp
    · simp only [T]
      split_ifs with h1 h2
      · exact hin x h1
      · exact h2
      · exfalso
        obtain ⟨j, hj, hd⟩ := hx
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h1 ⟨j, h, hd⟩
        · subst h; exact h2 hd
    · simp only [T]
      have h1 : x ∉ U u δ J := fun h => hx (by obtain ⟨j, hj, hd⟩ := h; exact ⟨j, by omega, hd⟩)
      have h2 : ¬ dist x (u J) < δ := fun h => hx ⟨J, by omega, h⟩
      simp [h1, h2]

theorem backward (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hfin : (∫⁻ x, edist x x₀ ∂μ) < ∞) (S : Set X) (hsep : TopologicalSpace.IsSeparable S)
    (hS : ∀ᵐ x ∂μ, x ∈ S) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧ (∫⁻ p, edist p.1 p.2 ∂π) < ε := by
  classical
  intro ε hε
  obtain ⟨c, hcc, hSc⟩ := hsep
  obtain ⟨u, hu⟩ := (hcc.insert x₀).exists_eq_range ⟨x₀, Set.mem_insert _ _⟩
  have hdense : ∀ x ∈ S, ∀ δ > 0, ∃ j, dist x (u j) < δ := by
    intro x hx δ hδ
    have : x ∈ closure (Set.range u) := by
      rw [← hu]; exact closure_mono (Set.subset_insert _ _) (hSc hx)
    obtain ⟨b, ⟨j, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp this δ hδ
    exact ⟨j, hb⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ0, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε2
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδpos
  set G : ℕ → X → ℝ≥0∞ := fun J => (U u δ J)ᶜ.indicator fun x => edist x x₀ with hG
  have hedm : Measurable fun x : X => edist x x₀ := (continuous_id.edist continuous_const).measurable
  have htail : Tendsto (fun J => ∫⁻ x, G J x ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := G) (f := fun _ => 0)
      (fun x => edist x x₀)
      (fun J => hedm.indicator (U_open u δ J).measurableSet.compl)
      (fun J => ae_of_all _ fun x => Set.indicator_le_self _ _ x) hfin.ne ?_
    · simpa using this
    filter_upwards [hS] with x hx
    obtain ⟨j, hj⟩ := hdense x hx δ hδ
    refine tendsto_atTop_of_eventually_const (i₀ := j + 1) fun J hJ => ?_
    have : x ∈ U u δ J := ⟨j, by omega, hj⟩
    simp [hG, this]
  obtain ⟨J, hJ⟩ := (htail.eventually (gt_mem_nhds hε2)).exists
  obtain ⟨hTm, hTr, hTin, hTout⟩ := T_props u δ x₀ J
  set g : X → X × X := fun x => (x, T u δ x₀ J x) with hg
  have hgm : Measurable g := measurable_id.prodMk hTm
  refine ⟨insert x₀ ((Finset.range J).image u), μ.map g, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hgm]
    exact Measure.map_id
  · have hms : MeasurableSet {p : X × X | p.2 ∈ insert x₀ ((Finset.range J).image u)} :=
      measurable_snd (Finset.finite_toSet _).measurableSet
    exact (ae_map_iff hgm.aemeasurable hms).mpr (ae_of_all _ fun x => hTr x)
  · refine lt_of_le_of_lt (lintegral_map_le _ g) ?_
    have hpt : ∀ x, edist x (T u δ x₀ J x) ≤ ENNReal.ofReal δ + G J x := by
      intro x
      by_cases hx : x ∈ U u δ J
      · exact le_add_right (edist_lt_ofReal.mpr (hTin x hx)).le
      · rw [hTout x hx]
        simp [hG, hx]
    calc ∫⁻ x, edist (g x).1 (g x).2 ∂μ ≤ ∫⁻ x, (ENNReal.ofReal δ + G J x) ∂μ :=
          lintegral_mono fun x => hpt x
      _ = ENNReal.ofReal δ + ∫⁻ x, G J x ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hδε hJ
      _ = ε := ENNReal.add_halves ε

end back

end OMA.X_mo_393042

open OMA.X_mo_393042 in
theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hfin
  constructor
  · exact forward μ
  · rintro ⟨S, -, hsep, hS⟩
    exact backward x₀ μ hfin S hsep hS
