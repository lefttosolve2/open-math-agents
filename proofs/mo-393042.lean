import OMAStatements.S_mo_393042

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

namespace OMA.P_mo_393042

open OMA.S_mo_393042

open Classical in
private noncomputable def approxMap {X : Type*} [MetricSpace X] (x₀ : X) (s : ℕ → X) (δ : ℝ) :
    ℕ → X → X
  | 0, _ => x₀
  | n + 1, x => if x ∈ Metric.ball (s n) δ then s n else approxMap x₀ s δ n x

private lemma measurable_approxMap {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (s : ℕ → X) (δ : ℝ) (N : ℕ) :
    Measurable (approxMap x₀ s δ N) := by
  classical
  induction N with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.ite Metric.isOpen_ball.measurableSet measurable_const ih

private lemma approxMap_mem_finset {X : Type*} [MetricSpace X] [DecidableEq X]
    (x₀ : X) (s : ℕ → X) (δ : ℝ) (N : ℕ) (x : X) :
    approxMap x₀ s δ N x ∈ insert x₀ ((Finset.range N).image s) := by
  induction N with
  | zero => simp [approxMap]
  | succ n ih =>
    unfold approxMap
    split_ifs
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
    · rcases Finset.mem_insert.mp ih with heq | hmem
      · rw [heq]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
        exact Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), heq⟩

private lemma approxMap_edist_of_mem {X : Type*} [MetricSpace X]
    (x₀ : X) (s : ℕ → X) (δ : ℝ) (N : ℕ) (x : X)
    (hx : x ∈ ⋃ k < N, Metric.ball (s k) δ) :
    edist x (approxMap x₀ s δ N x) ≤ ENNReal.ofReal δ := by
  induction N with
  | zero => simp at hx
  | succ n ih =>
    unfold approxMap
    split_ifs with h
    · rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp h).le
    · apply ih
      simp only [mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨k, hk, hxk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact ⟨k, hlt, hxk⟩
      · exact (h hxk).elim

private lemma approxMap_eq_of_notMem {X : Type*} [MetricSpace X]
    (x₀ : X) (s : ℕ → X) (δ : ℝ) (N : ℕ) (x : X)
    (hx : x ∉ ⋃ k < N, Metric.ball (s k) δ) :
    approxMap x₀ s δ N x = x₀ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold approxMap
    have hnotn : x ∉ Metric.ball (s n) δ := fun h =>
      hx (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Nat.lt_succ_self n, h⟩⟩)
    rw [if_neg hnotn]
    apply ih
    intro hmem
    apply hx
    simp only [mem_iUnion, exists_prop] at hmem ⊢
    rcases hmem with ⟨k, hk, hxk⟩
    exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩

theorem solution :
    ∀ (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ],
      ((∫⁻ x, edist x x₀ ∂μ) < ∞) →
      ((∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
          (∫⁻ p, edist p.1 p.2 ∂π) < ε) ↔
      ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S)) := by
  intro X _ _ _ x₀ μ _ hmom
  classical
  constructor
  · intro happrox
    have hex : ∀ k : ℕ, ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
          (∫⁻ p, edist p.1 p.2 ∂π) < (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) := fun k =>
      happrox (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1)))
    choose F π hπ_fst hπ_supp hπ_cost using hex
    let D : Set X := ⋃ k : ℕ, (F k : Set X)
    let S : Set X := closure D
    have hD_count : D.Countable := Set.countable_iUnion fun k => (F k).countable_toSet
    have hS_sep : IsSeparable S := hD_count.isSeparable.closure
    refine ⟨S, isClosed_closure, hS_sep, ?_⟩
    rw [ae_iff]
    let E : ℕ → Set X := fun m => {x : X | ∀ y ∈ D, (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ edist x y}
    have hcompl_sub : {x : X | x ∉ S} ⊆ ⋃ m : ℕ, E m := by
      intro x hx
      have hopen : IsOpen Sᶜ := isClosed_closure.isOpen_compl
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
      refine mem_iUnion.mpr ⟨m, fun y hy => ?_⟩
      have hnotball : y ∉ Metric.ball x r := fun hby =>
        hr_sub hby (subset_closure hy)
      have hdist_ge : r ≤ dist y x := not_lt.mp (by simpa [Metric.mem_ball] using hnotball)
      rw [dist_comm] at hdist_ge
      rw [edist_dist]
      have h1 : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1
        norm_cast
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (le_trans hm.le hdist_ge)
    have hE_closed : ∀ m : ℕ, IsClosed (E m) := by
      intro m
      have heq : E m = ⋂ y ∈ D, {x : X | (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ edist x y} := by
        ext x; simp [E]
      rw [heq]
      refine isClosed_biInter fun y _ => ?_
      exact isClosed_le continuous_const (continuous_edist.comp (continuous_id.prodMk continuous_const))
    have hE_zero : ∀ m : ℕ, μ (E m) = 0 := by
      intro m
      have hle_all : ∀ k : ℕ, (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m) ≤ (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
        intro k
        have hEm_meas : MeasurableSet (E m) := (hE_closed m).measurableSet
        have hμ_eq : μ (E m) = π k (Prod.fst ⁻¹' E m) := by
          rw [← hπ_fst k, Measure.map_apply measurable_fst hEm_meas]
        have hae_le : ∀ᵐ p ∂(π k),
            (Prod.fst ⁻¹' E m).indicator (fun _ => (((m + 1 : ℕ) : ℝ≥0∞)⁻¹)) p ≤ edist p.1 p.2 := by
          filter_upwards [hπ_supp k] with p hp
          by_cases hmem : p ∈ Prod.fst ⁻¹' E m
          · rw [indicator_of_mem hmem]
            have hpD : p.2 ∈ D := mem_iUnion.mpr ⟨k, hp⟩
            exact hmem p.2 hpD
          · rw [indicator_of_notMem hmem]
            exact zero_le
        have hlint_ind : ∫⁻ p, (Prod.fst ⁻¹' E m).indicator (fun _ => (((m + 1 : ℕ) : ℝ≥0∞)⁻¹)) p ∂(π k) =
            (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * π k (Prod.fst ⁻¹' E m) := by
          rw [lintegral_indicator (measurable_fst hEm_meas), setLIntegral_const]
        calc
          (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m)
              = ∫⁻ p, (Prod.fst ⁻¹' E m).indicator (fun _ => (((m + 1 : ℕ) : ℝ≥0∞)⁻¹)) p ∂(π k) := by
                rw [hμ_eq, hlint_ind]
          _ ≤ ∫⁻ p, edist p.1 p.2 ∂(π k) := lintegral_mono_ae hae_le
          _ ≤ (((k + 1 : ℕ) : ℝ≥0∞)⁻¹) := (hπ_cost k).le
      have hprod_zero : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m) = 0 := by
        by_contra hne
        have hpos : 0 < (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m) := pos_iff_ne_zero.mpr hne
        have hne_top : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m) ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) (measure_ne_top μ _)
        have hr_pos : 0 < ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m)).toReal :=
          ENNReal.toReal_pos hne hne_top
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
        have hle := hle_all k
        have hle_real : ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹) * μ (E m)).toReal ≤ 1 / ((k : ℝ) + 1) := by
          have h1 : (((k + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / ((k : ℝ) + 1) := by
            rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
            push_cast
            rfl
          rw [← h1]
          exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by simp)) hle
        linarith
      have hinv_ne : (((m + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 :=
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (m + 1))).ne'
      exact (mul_eq_zero.mp hprod_zero).resolve_left hinv_ne
    have hzero : μ (⋃ m : ℕ, E m) = 0 := measure_iUnion_null hE_zero
    exact measure_mono_null hcompl_sub hzero
  · rintro ⟨S, _, hS_sep, hμS⟩ ε hε
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hμS
      have h0 : μ Set.univ = 0 := by
        rw [ae_iff] at hμS
        have heq : {a : X | a ∉ (∅ : Set X)} = Set.univ := by ext x; simp
        rwa [heq] at hμS
      rw [measure_univ] at h0
      exact one_ne_zero h0
    rcases hS_sep with ⟨c, hc_count, hc_sub⟩
    have hc_ne : c.Nonempty := by
      rcases hS_ne with ⟨x, hx⟩
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hxcl := hc_sub hx
      rw [hempty, closure_empty] at hxcl
      exact hxcl
    obtain ⟨s, hs_range⟩ := hc_count.exists_eq_range hc_ne
    have hs_dense : S ⊆ closure (range s) := by rwa [← hs_range]
    let ε₀ : ℝ≥0∞ := min ε 1
    have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
    have hε₀_ne_top : ε₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
    have hε₀_le : ε₀ ≤ ε := min_le_left _ _
    let δ : ℝ := ε₀.toReal / 3
    have hδ_pos : 0 < δ := div_pos (ENNReal.toReal_pos hε₀_pos.ne' hε₀_ne_top) (by norm_num)
    have hδ_lt : ENNReal.ofReal δ < ε₀ / 2 := by
      have h1 : ENNReal.ofReal δ = ENNReal.ofReal (ε₀.toReal / 3) := rfl
      have h2 : ε₀ / 2 = ENNReal.ofReal (ε₀.toReal / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hε₀_ne_top]
        norm_num
      rw [h1, h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (ENNReal.toReal_pos hε₀_pos.ne' hε₀_ne_top) (by norm_num))).mpr
        (by linarith [ENNReal.toReal_pos hε₀_pos.ne' hε₀_ne_top])
    let U : ℕ → Set X := fun N => ⋃ k < N, Metric.ball (s k) δ
    have hU_meas : ∀ N, MeasurableSet (U N) := fun N =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet
    have hS_sub_U : S ⊆ ⋃ N : ℕ, U N := by
      intro x hx
      obtain ⟨y, ⟨k, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hs_dense hx) δ hδ_pos
      refine mem_iUnion.mpr ⟨k + 1, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨Nat.lt_succ_self k, ?_⟩⟩⟩
      simpa [Metric.mem_ball, dist_comm] using hy
    let g : ℕ → X → ℝ≥0∞ := fun N x => (U N)ᶜ.indicator (fun y => edist y x₀) x
    have hg_meas : ∀ N, Measurable (g N) := fun N =>
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.indicator
        (hU_meas N).compl
    have hg_le : ∀ N x, g N x ≤ edist x x₀ := fun N x =>
      indicator_le_self _ _ x
    have hg_tend : ∀ᵐ x ∂μ, Tendsto (fun N => g N x) atTop (𝓝 0) := by
      filter_upwards [hμS] with x hx
      obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp (hS_sub_U hx)
      have hev : ∀ᶠ N in atTop, g N x = 0 := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hxN : x ∈ U N := by
          simp only [U, mem_iUnion, exists_prop] at hN₀ ⊢
          rcases hN₀ with ⟨k, hk, hxk⟩
          exact ⟨k, lt_of_lt_of_le hk hN, hxk⟩
        exact indicator_of_notMem (by simp [hxN]) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have htail_tend : Tendsto (fun N => ∫⁻ x, g N x ∂μ) atTop (𝓝 0) := by
      have hdom := tendsto_lintegral_of_dominated_convergence
        (fun x => edist x x₀) hg_meas (fun N => Filter.Eventually.of_forall (hg_le N))
        hmom.ne hg_tend
      simpa only [lintegral_zero] using hdom
    have hev_small : ∀ᶠ N in atTop, ∫⁻ x, g N x ∂μ < ε₀ / 2 :=
      htail_tend.eventually (gt_mem_nhds (ENNReal.half_pos hε₀_pos.ne'))
    obtain ⟨N, hN_small⟩ := hev_small.exists
    let F : Finset X := insert x₀ ((Finset.range N).image s)
    let φ : X → X × X := fun x => (x, approxMap x₀ s δ N x)
    have hφ_meas : Measurable φ := measurable_id.prodMk (measurable_approxMap x₀ s δ N)
    let π : Measure (X × X) := μ.map φ
    refine ⟨F, π, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hφ_meas]
      exact Measure.map_id
    · change ∀ᵐ p ∂(μ.map φ), p.2 ∈ (F : Set X)
      rw [ae_map_iff hφ_meas.aemeasurable (F.measurableSet.preimage measurable_snd)]
      exact Filter.Eventually.of_forall fun x => approxMap_mem_finset x₀ s δ N x
    · let H : X × X → ℝ≥0∞ := fun p => ∑ y ∈ F, if p.2 = y then edist p.1 y else 0
      have hH_meas : Measurable H := by
        refine Finset.measurable_sum F fun y _ => ?_
        have hset : MeasurableSet {p : X × X | p.2 = y} :=
          (measurableSet_singleton y).preimage measurable_snd
        exact Measurable.ite hset
          ((continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.comp
            measurable_fst)
          measurable_const
      have hH_eq : ∀ p : X × X, p.2 ∈ F → edist p.1 p.2 = H p := by
        intro p hp
        dsimp only [H]
        rw [Finset.sum_eq_single p.2]
        · rw [if_pos rfl]
        · intro y _ hy
          rw [if_neg hy.symm]
        · intro hnot
          exact (hnot hp).elim
      have hae_H : ∀ᵐ p ∂π, edist p.1 p.2 = H p := by
        have hsupp : ∀ᵐ p ∂π, p.2 ∈ F := by
          change ∀ᵐ p ∂(μ.map φ), p.2 ∈ (F : Set X)
          rw [ae_map_iff hφ_meas.aemeasurable (F.measurableSet.preimage measurable_snd)]
          exact Filter.Eventually.of_forall fun x => approxMap_mem_finset x₀ s δ N x
        filter_upwards [hsupp] with p hp
        exact hH_eq p hp
      rw [lintegral_congr_ae hae_H, lintegral_map hH_meas hφ_meas]
      have hH_comp : ∀ x : X, H (φ x) = edist x (approxMap x₀ s δ N x) := fun x =>
        (hH_eq (φ x) (approxMap_mem_finset x₀ s δ N x)).symm
      simp_rw [hH_comp]
      have hpw : ∀ x : X, edist x (approxMap x₀ s δ N x) ≤ ENNReal.ofReal δ + g N x := by
        intro x
        by_cases hx : x ∈ U N
        · exact (approxMap_edist_of_mem x₀ s δ N x hx).trans le_self_add
        · have heq : approxMap x₀ s δ N x = x₀ := approxMap_eq_of_notMem x₀ s δ N x hx
          rw [heq]
          have hg_eq : g N x = edist x x₀ := indicator_of_mem hx _
          rw [hg_eq]
          exact le_add_self
      calc
        ∫⁻ x, edist x (approxMap x₀ s δ N x) ∂μ
            ≤ ∫⁻ x, (ENNReal.ofReal δ + g N x) ∂μ := lintegral_mono hpw
        _ = (∫⁻ _ : X, ENNReal.ofReal δ ∂μ) + ∫⁻ x, g N x ∂μ :=
            lintegral_add_left measurable_const _
        _ = ENNReal.ofReal δ + ∫⁻ x, g N x ∂μ := by simp
        _ < ε₀ / 2 + ε₀ / 2 := ENNReal.add_lt_add hδ_lt hN_small
        _ = ε₀ := ENNReal.add_halves ε₀
        _ ≤ ε := hε₀_le

end OMA.P_mo_393042

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := OMA.P_mo_393042.solution
