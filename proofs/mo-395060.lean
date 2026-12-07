import OMAStatements.S_mo_395060

namespace OMA_mo_395060

open MeasureTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal

/-! ### Part 1: Completeness and Baire property of `SchwartzMap E ℂ` -/

private lemma schwartz_isCountablyGenerated_uniformity (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (uniformity (SchwartzMap E ℂ)).IsCountablyGenerated := by
  have hws : WithSeminorms (schwartzSeminormFamily ℝ E ℂ) := schwartz_withSeminorms ℝ E ℂ
  have hnhds : (𝓝 (0 : SchwartzMap E ℂ)).IsCountablyGenerated := by
    have hb := hws.hasBasis_zero_ball
    have hb' : (𝓝 (0 : SchwartzMap E ℂ)).HasCountableBasis
        (fun p : Finset (ℕ × ℕ) × ℕ => True)
        (fun p => (p.1.sup (schwartzSeminormFamily ℝ E ℂ)).ball 0 (1 / ((p.2 : ℝ) + 1))) := by
      refine ⟨⟨fun s => ?_⟩, Set.to_countable _⟩
      rw [hb.mem_iff]
      constructor
      · rintro ⟨⟨I, r⟩, hr, hsub⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
        refine ⟨(I, n), trivial, subset_trans ?_ hsub⟩
        intro x hx
        simp only [Seminorm.mem_ball_zero] at hx ⊢
        exact lt_trans hx hn
      · rintro ⟨⟨I, n⟩, _, hsub⟩
        exact ⟨(I, 1 / ((n : ℝ) + 1)), by positivity, hsub⟩
    exact hb'.isCountablyGenerated
  rw [uniformity_eq_comap_nhds_zero]
  exact Filter.comap.isCountablyGenerated (𝓝 0) _

private lemma schwartz_completeSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (SchwartzMap E ℂ) := by
  have : (uniformity (SchwartzMap E ℂ)).IsCountablyGenerated :=
    schwartz_isCountablyGenerated_uniformity E
  refine UniformSpace.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hws : WithSeminorms (schwartzSeminormFamily ℝ E ℂ) := schwartz_withSeminorms ℝ E ℂ
  -- For every (m, k), the sequence `u` is Cauchy in seminorm (m, k)
  have hcauchy_sem : ∀ (m k : ℕ) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, SchwartzMap.seminorm ℝ m k (u p - u q) < ε := by
    intro m k ε hε
    have hmem : {p : SchwartzMap E ℂ × SchwartzMap E ℂ |
        SchwartzMap.seminorm ℝ m k (p.2 - p.1) < ε} ∈ uniformity (SchwartzMap E ℂ) := by
      have h0 : {x : SchwartzMap E ℂ | SchwartzMap.seminorm ℝ m k x < ε} ∈ 𝓝 (0 : SchwartzMap E ℂ) :=
        (hws.mem_nhds_iff (0 : SchwartzMap E ℂ) _).mpr
          ⟨{(m, k)}, ε, hε, fun x hx => by
            simpa [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply] using hx⟩
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.preimage_mem_comap h0
    rw [cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu _ hmem
    exact ⟨N, fun p hp q hq => hN q hq p hp⟩
  -- For each k, `iteratedFDeriv ℝ k (u p)` is uniformly Cauchy on E, so it converges uniformly to `g k`
  have hconv_k : ∀ k : ℕ, ∃ g : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ,
      TendstoUniformly (fun p x => iteratedFDeriv ℝ k (u p) x) g atTop := by
    intro k
    have huc : UniformCauchySeqOn (fun p x => iteratedFDeriv ℝ k (u p) x) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_sem 0 k ε hε
      refine ⟨N, fun p hp q hq x _ => ?_⟩
      rw [dist_eq_norm]
      have hsub : iteratedFDeriv ℝ k (u p) x - iteratedFDeriv ℝ k (u q) x =
          iteratedFDeriv ℝ k (u p - u q) x := by
        have h1 := iteratedFDeriv_sub (i := k) ((u p).smooth k) ((u q).smooth k)
        exact (congr_fun h1 x).symm
      rw [hsub]
      have hle := SchwartzMap.le_seminorm ℝ 0 k (u p - u q) x
      simpa using lt_of_le_of_lt hle (hN p hp q hq)
    have hpt : ∀ x : E, CauchySeq (fun p => iteratedFDeriv ℝ k (u p) x) :=
      fun x => huc.cauchySeq (Set.mem_univ x)
    choose g' hg' using fun x => CompleteSpace.complete (hpt x)
    refine ⟨g', ?_⟩
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp huc (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun p hp x => ?_⟩
    have hlim : Tendsto (fun q => dist (g' x) (iteratedFDeriv ℝ k (u q) x)) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp (hg' x)).congr (fun q => dist_comm _ _)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
    let q := max N M
    have h1 : dist (g' x) (iteratedFDeriv ℝ k (u q) x) < ε / 2 := by
      simpa using hM q (le_max_right N M)
    have h2 : dist (iteratedFDeriv ℝ k (u q) x) (iteratedFDeriv ℝ k (u p) x) < ε / 2 :=
      hN q (le_max_left N M) p hp x (Set.mem_univ x)
    linarith [dist_triangle (g' x) (iteratedFDeriv ℝ k (u q) x) (iteratedFDeriv ℝ k (u p) x)]
  choose g hg using hconv_k
  let f_lim : E → ℂ := fun x => g 0 x ![]
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k =>
    (hg k).continuous (Eventually.of_forall (fun p =>
      ((u p).smooth k).continuous_iteratedFDeriv le_rfl)).frequently
  have hg_fderiv : ∀ k : ℕ, ∀ x : E,
      HasFDerivAt (g k) ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ)
        (g (k + 1) x)) x := by
    intro k x
    have hderiv_p : ∀ p : ℕ, ∀ y : E,
        HasFDerivAt (fun z => iteratedFDeriv ℝ k (u p) z)
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ)
            (iteratedFDeriv ℝ (k + 1) (u p) y)) y := by
      intro p y
      have hcd : ContDiff ℝ (k + 1) (u p) := (u p).smooth (k + 1)
      have hdiff := (hcd.differentiable_iteratedFDeriv (m := k)
        (by exact_mod_cast Nat.lt_succ_self k) y).hasFDerivAt
      have heq : fderiv ℝ (iteratedFDeriv ℝ k (u p)) y =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ)
            (iteratedFDeriv ℝ (k + 1) (u p) y) := by
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp
      rwa [heq] at hdiff
    have hunif_deriv : TendstoUniformly
        (fun p y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ)
          (iteratedFDeriv ℝ (k + 1) (u p) y))
        (fun y => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ)
          (g (k + 1) y)) atTop :=
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).isometry.uniformContinuous).comp_tendstoUniformly (hg (k + 1))
    exact hasFDerivAt_of_tendstoUniformly hunif_deriv hderiv_p (fun y => (hg k).tendsto_at y) x
  have hg_iter : ∀ k : ℕ, iteratedFDeriv ℝ k f_lim = g k := by
    intro k
    induction k with
    | zero =>
      ext x v
      have hv : v = ![] := by ext i; exact Fin.elim0 i
      subst hv
      simp [f_lim, iteratedFDeriv_zero_apply]
    | succ k ih =>
      ext x v
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
      have hf := (hg_fderiv k x).fderiv
      rw [hf]
      simp
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_lim :=
    contDiff_of_differentiable_iteratedFDeriv (fun m _ => by
      rw [hg_iter m]
      exact fun x => (hg_fderiv m x).differentiableAt)
  have hf_decay : ∀ m k : ℕ, ∃ C : ℝ, ∀ x : E, ‖x‖ ^ m * ‖iteratedFDeriv ℝ k f_lim x‖ ≤ C := by
    intro m k
    obtain ⟨N, hN⟩ := hcauchy_sem m k 1 zero_lt_one
    refine ⟨SchwartzMap.seminorm ℝ m k (u N) + 1, fun x => ?_⟩
    rw [hg_iter k]
    have hlim : Tendsto (fun p => ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (u p) x‖) atTop
        (𝓝 (‖x‖ ^ m * ‖g k x‖)) :=
      tendsto_const_nhds.mul (((hg k).tendsto_at x).norm)
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun p hp => ?_⟩
    have hsub : ‖iteratedFDeriv ℝ k (u p) x‖ ≤
        ‖iteratedFDeriv ℝ k (u N) x‖ + ‖iteratedFDeriv ℝ k (u p - u N) x‖ := by
      have h1 : iteratedFDeriv ℝ k (u p) x =
          iteratedFDeriv ℝ k (u N) x + iteratedFDeriv ℝ k (u p - u N) x := by
        have hadd := iteratedFDeriv_add (i := k) ((u N).smooth k) ((u p - u N).smooth k)
        have hsum : (u N : E → ℂ) + (u p - u N : E → ℂ) = (u p : E → ℂ) := by
          ext y; simp
        rw [← hsum]
        exact congr_fun hadd x
      rw [h1]
      exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left hsub (pow_nonneg (norm_nonneg x) m)
    rw [mul_add] at hmul
    have h1 := SchwartzMap.le_seminorm ℝ m k (u N) x
    have h2 := le_trans (SchwartzMap.le_seminorm ℝ m k (u p - u N) x) (hN p hp N le_rfl).le
    linarith
  let φ_lim : SchwartzMap E ℂ := ⟨f_lim, hf_smooth, hf_decay⟩
  refine ⟨φ_lim, ?_⟩
  rw [hws.tendsto_nhds u φ_lim]
  intro ⟨m, k⟩ ε hε
  obtain ⟨N, hN⟩ := hcauchy_sem m k (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun p hp => ?_⟩
  simp only [SchwartzMap.schwartzSeminormFamily_apply]
  have hle : SchwartzMap.seminorm ℝ m k (u p - φ_lim) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℝ m k (u p - φ_lim) (half_pos hε).le (fun x => ?_)
    have hsub_eq : iteratedFDeriv ℝ k (u p - φ_lim) x =
        iteratedFDeriv ℝ k (u p) x - g k x := by
      have h1 := iteratedFDeriv_sub (i := k) ((u p).smooth k) (φ_lim.smooth k)
      change iteratedFDeriv ℝ k ((u p : E → ℂ) - (φ_lim : E → ℂ)) x = _
      rw [congr_fun h1 x]
      change iteratedFDeriv ℝ k (u p) x - iteratedFDeriv ℝ k f_lim x = _
      rw [hg_iter k]
    rw [hsub_eq]
    have hlim : Tendsto (fun q => ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (u p) x - iteratedFDeriv ℝ k (u q) x‖)
        atTop (𝓝 (‖x‖ ^ m * ‖iteratedFDeriv ℝ k (u p) x - g k x‖)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub ((hg k).tendsto_at x)).norm)
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun q hq => ?_⟩
    have hsub2 : iteratedFDeriv ℝ k (u p) x - iteratedFDeriv ℝ k (u q) x =
        iteratedFDeriv ℝ k (u p - u q) x := by
      have h1 := iteratedFDeriv_sub (i := k) ((u p).smooth k) ((u q).smooth k)
      exact (congr_fun h1 x).symm
    rw [hsub2]
    exact le_trans (SchwartzMap.le_seminorm ℝ m k (u p - u q) x) (hN p hp q hq).le
  linarith

private lemma schwartz_baireSpace (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BaireSpace (SchwartzMap E ℂ) := by
  have : (uniformity (SchwartzMap E ℂ)).IsCountablyGenerated :=
    schwartz_isCountablyGenerated_uniformity E
  have : CompleteSpace (SchwartzMap E ℂ) := schwartz_completeSpace E
  have : TopologicalSpace.PseudoMetrizableSpace (SchwartzMap E ℂ) :=
    UniformSpace.pseudoMetrizableSpace
  exact BaireSpace.of_completelyPseudoMetrizable

/-! ### Part 2: Uniform `L¹` seminorm bound via Baire category + Fatou -/

private lemma uniform_L1_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → (SchwartzMap E ℂ →L[ℂ] ℂ))
    (hf : ∀ φ : SchwartzMap E ℂ, IntegrableOn (fun t => f t φ) (Set.Icc 0 T)) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ φ : SchwartzMap E ℂ,
        ∫ t in Set.Icc 0 T, ‖f t φ‖ ≤ C * (s.sup (schwartzSeminormFamily ℝ E ℂ)) φ := by
  have : BaireSpace (SchwartzMap E ℂ) := schwartz_baireSpace E
  have hws : WithSeminorms (schwartzSeminormFamily ℝ E ℂ) := schwartz_withSeminorms ℝ E ℂ
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let F : ℕ → Set (SchwartzMap E ℂ) := fun M =>
    {φ | ∫⁻ t, ‖f t φ‖ₑ ∂μ ≤ (M : ℝ≥0∞)}
  have hF_closed : ∀ M : ℕ, IsClosed (F M) := by
    intro M
    have : (uniformity (SchwartzMap E ℂ)).IsCountablyGenerated :=
      schwartz_isCountablyGenerated_uniformity E
    have : FirstCountableTopology (SchwartzMap E ℂ) :=
      UniformSpace.firstCountableTopology _
    rw [← isSeqClosed_iff_isClosed]
    intro u φ hu hlim
    change ∫⁻ t, ‖f t φ‖ₑ ∂μ ≤ (M : ℝ≥0∞)
    have hpt : ∀ t : ℝ, Tendsto (fun k => ‖f t (u k)‖ₑ) atTop (𝓝 ‖f t φ‖ₑ) := fun t =>
      ((f t).continuous.tendsto φ |>.comp hlim).enorm
    have hliminf : ∀ t : ℝ, ‖f t φ‖ₑ = liminf (fun k => ‖f t (u k)‖ₑ) atTop := fun t =>
      (hpt t).liminf_eq.symm
    calc ∫⁻ t, ‖f t φ‖ₑ ∂μ
        = ∫⁻ t, liminf (fun k => ‖f t (u k)‖ₑ) atTop ∂μ := by simp_rw [hliminf]
      _ ≤ liminf (fun k => ∫⁻ t, ‖f t (u k)‖ₑ ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hf (u k)).aestronglyMeasurable.enorm)
      _ ≤ (M : ℝ≥0∞) := by
          refine liminf_le_of_frequently_le' (Eventually.of_forall (fun k => hu k)).frequently
  have hF_cover : (⋃ M : ℕ, F M) = Set.univ := by
    ext φ
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hlt : ∫⁻ t, ‖f t φ‖ₑ ∂μ < ⊤ := (hf φ).2
    obtain ⟨M, hM⟩ := exists_nat_gt (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal
    refine ⟨M, ?_⟩
    change ∫⁻ t, ‖f t φ‖ₑ ∂μ ≤ (M : ℝ≥0∞)
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact le_trans (ENNReal.ofReal_le_ofReal hM.le) (by simp)
  -- By Baire category, some F M has nonempty interior
  have hnonempty : ∃ M : ℕ, (interior (F M)).Nonempty := by
    by_contra hall
    push Not at hall
    have hopen : ∀ M : ℕ, IsOpen (F M)ᶜ := fun M => (hF_closed M).isOpen_compl
    have hdense : ∀ M : ℕ, Dense (F M)ᶜ := fun M => by
      rw [dense_iff_closure_eq, closure_compl, hall M, Set.compl_empty]
    have hdense_inter : Dense (⋂ M : ℕ, (F M)ᶜ) := dense_iInter_of_isOpen hopen hdense
    have hemp : (⋂ M : ℕ, (F M)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hF_cover, Set.compl_univ]
    rw [hemp] at hdense_inter
    exact Set.not_nonempty_empty (hdense_inter.nonempty)
  obtain ⟨M, φ₀, hφ₀⟩ := hnonempty
  have hmem_nhds : F M ∈ 𝓝 φ₀ := mem_interior_iff_mem_nhds.mp hφ₀
  obtain ⟨s, r, hr, hball⟩ := (hws.mem_nhds_iff φ₀ (F M)).mp hmem_nhds
  let p : Seminorm ℝ (SchwartzMap E ℂ) := s.sup (schwartzSeminormFamily ℝ E ℂ)
  have h0_bound : ∀ ψ : SchwartzMap E ℂ, p ψ < r →
      ∫⁻ t, ‖f t ψ‖ₑ ∂μ ≤ (2 * M : ℕ) := by
    intro ψ hψ
    have h1 : φ₀ + ψ ∈ F M := by
      apply hball
      simpa [p, add_sub_cancel_left] using hψ
    have h2 : φ₀ ∈ F M := interior_subset hφ₀
    have htri : ∀ t : ℝ, ‖f t ψ‖ₑ ≤ ‖f t (φ₀ + ψ)‖ₑ + ‖f t φ₀‖ₑ := fun t => by
      have heq : f t ψ = f t (φ₀ + ψ) - f t φ₀ := by rw [map_add, add_sub_cancel_left]
      rw [heq]
      exact enorm_sub_le
    calc ∫⁻ t, ‖f t ψ‖ₑ ∂μ
        ≤ ∫⁻ t, (‖f t (φ₀ + ψ)‖ₑ + ‖f t φ₀‖ₑ) ∂μ := lintegral_mono htri
      _ = (∫⁻ t, ‖f t (φ₀ + ψ)‖ₑ ∂μ) + ∫⁻ t, ‖f t φ₀‖ₑ ∂μ :=
          lintegral_add_left' (hf (φ₀ + ψ)).aestronglyMeasurable.enorm _
      _ ≤ (M : ℝ≥0∞) + (M : ℝ≥0∞) := add_le_add h1 h2
      _ = ((2 * M : ℕ) : ℝ≥0∞) := by push_cast; ring
  let C : ℝ := (2 * (2 * M : ℕ) : ℝ) / r
  refine ⟨C, s, by positivity, fun φ => ?_⟩
  have hlt : ∫⁻ t, ‖f t φ‖ₑ ∂μ < ⊤ := (hf φ).2
  have hint_eq : ∫ t in Set.Icc 0 T, ‖f t φ‖ = (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => norm_nonneg _))
      (hf φ).aestronglyMeasurable.norm]
    congr 1
    refine lintegral_congr (fun t => ?_)
    exact ofReal_norm (f t φ)
  rw [hint_eq]
  by_cases hp0 : p φ = 0
  · have hzero : ∫⁻ t, ‖f t φ‖ₑ ∂μ = 0 := by
      by_contra hne
      have hpos : 0 < (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal := ENNReal.toReal_pos hne hlt.ne
      obtain ⟨k, hk⟩ := exists_nat_gt ((2 * M : ℕ) / (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal)
      have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
      have hpk : p ((k : ℝ) • φ) < r := by
        rw [map_smul_eq_mul, hp0, mul_zero]; exact hr
      have hbd := h0_bound ((k : ℝ) • φ) hpk
      have hscale : ∫⁻ t, ‖f t ((k : ℝ) • φ)‖ₑ ∂μ = ENNReal.ofReal (k : ℝ) * ∫⁻ t, ‖f t φ‖ₑ ∂μ := by
        have hpt : ∀ t : ℝ, ‖f t ((k : ℝ) • φ)‖ₑ = ENNReal.ofReal (k : ℝ) * ‖f t φ‖ₑ := fun t => by
          have : f t ((k : ℝ) • φ) = (k : ℝ) • f t φ := (f t).map_smul_of_tower (k : ℝ) φ
          rw [this, enorm_smul, Real.enorm_eq_ofReal hk_pos.le]
        simp_rw [hpt]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [hscale] at hbd
      have hbd_real : (k : ℝ) * (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal ≤ (2 * M : ℕ) := by
        have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hbd
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_pos.le] using this
      have hk_gt : (2 * M : ℕ) < (k : ℝ) * (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal :=
        (div_lt_iff₀ hpos).mp hk
      linarith
    rw [hzero, ENNReal.toReal_zero, hp0, mul_zero]
  · have hp_pos : 0 < p φ := lt_of_le_of_ne (apply_nonneg p φ) (Ne.symm hp0)
    let c : ℝ := r / (2 * p φ)
    have hc_pos : 0 < c := by positivity
    have hpc : p (c • φ) < r := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
      have : c * p φ = r / 2 := by dsimp only [c]; field_simp [hp_pos.ne']
      linarith
    have hbd := h0_bound (c • φ) hpc
    have hscale : ∫⁻ t, ‖f t (c • φ)‖ₑ ∂μ = ENNReal.ofReal c * ∫⁻ t, ‖f t φ‖ₑ ∂μ := by
      have hpt : ∀ t : ℝ, ‖f t (c • φ)‖ₑ = ENNReal.ofReal c * ‖f t φ‖ₑ := fun t => by
        have : f t (c • φ) = c • f t φ := (f t).map_smul_of_tower c φ
        rw [this, enorm_smul, Real.enorm_eq_ofReal hc_pos.le]
      simp_rw [hpt]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hscale] at hbd
    have hbd_real : c * (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal ≤ (2 * M : ℕ) := by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hbd
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] using this
    have hres : (∫⁻ t, ‖f t φ‖ₑ ∂μ).toReal ≤ ((2 * M : ℕ) : ℝ) / c :=
      (le_div_iff₀' hc_pos).mpr hbd_real
    have hdiv : ((2 * M : ℕ) : ℝ) / c = C * p φ := by
      dsimp only [c, C]; field_simp [hr.ne', hp_pos.ne']
    rwa [hdiv] at hres

/-! ### Part 3: Slices, time-derivatives, and 1D FTC in `SchwartzMap E ℂ` -/

private def inrAffine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) (x : E) : ℝ × E :=
  (t, x)

private lemma hasFDerivAt_inrAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (x : E) :
    HasFDerivAt (inrAffine E t) (ContinuousLinearMap.inr ℝ ℝ E) x := by
  exact (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

private lemma iteratedFDeriv_comp_inrAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) (k : ℕ) (x : E)
    (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => Φ (t, y)) x v =
      iteratedFDeriv ℝ k Φ (t, x) (fun i => (0, v i)) := by
  have hcomp : (fun y => Φ (t, y)) = (fun z => Φ (z + (t, 0))) ∘ (ContinuousLinearMap.inr ℝ ℝ E) := by
    ext y; simp
  rw [hcomp]
  have h1 : ContDiff ℝ k (fun z : ℝ × E => Φ (z + (t, 0))) :=
    (Φ.smooth k).comp (contDiff_id.add contDiff_const)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inr ℝ ℝ E)
    h1 x le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inr_apply]
  have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k) (f := (Φ : ℝ × E → ℂ)) (a := (t, (0 : E))) (x := (0, x))
  rw [h2]
  simp

private lemma norm_iteratedFDeriv_slice_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) (m k : ℕ) (x : E) :
    ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (fun y => Φ (t, y)) x‖ ≤
      SchwartzMap.seminorm ℝ m k Φ := by
  have hnorm_le : ‖iteratedFDeriv ℝ k (fun y => Φ (t, y)) x‖ ≤ ‖iteratedFDeriv ℝ k Φ (t, x)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun v => ?_)
    rw [iteratedFDeriv_comp_inrAffine Φ t k x v]
    calc ‖iteratedFDeriv ℝ k Φ (t, x) (fun i => (0, v i))‖
        ≤ ‖iteratedFDeriv ℝ k Φ (t, x)‖ * ∏ i : Fin k, ‖((0 : ℝ), v i)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ k Φ (t, x)‖ * ∏ i : Fin k, ‖v i‖ := by
          congr 1; refine Finset.prod_congr rfl (fun i _ => ?_); simp [Prod.norm_def]
  have hx_le : ‖x‖ ≤ ‖(t, x)‖ := by simp [Prod.norm_def]
  calc ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (fun y => Φ (t, y)) x‖
      ≤ ‖(t, x)‖ ^ m * ‖iteratedFDeriv ℝ k Φ (t, x)‖ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx_le m) hnorm_le (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) m)
    _ ≤ SchwartzMap.seminorm ℝ m k Φ := SchwartzMap.le_seminorm ℝ m k Φ (t, x)

private noncomputable def sliceMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) : SchwartzMap E ℂ :=
  ⟨fun x => Φ (t, x),
   Φ.smooth'.comp (contDiff_const.prodMk contDiff_id),
   fun m k => ⟨SchwartzMap.seminorm ℝ m k Φ, fun x => norm_iteratedFDeriv_slice_le Φ t m k x⟩⟩

private noncomputable def dTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) : SchwartzMap (ℝ × E) ℂ :=
  LineDeriv.lineDerivOp ((1 : ℝ), (0 : E)) Φ

private noncomputable def dsliceMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) : SchwartzMap E ℂ :=
  sliceMap (dTime Φ) t

private lemma hasDerivAt_iteratedFDeriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (k : ℕ) (x : E) (v : Fin k → E) (u : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k Φ (s, x) (fun i => (0, v i)))
      (iteratedFDeriv ℝ (k + 1) Φ (u, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, v i)))) u := by
  have hcd : ContDiff ℝ (k + 1) Φ := Φ.smooth (k + 1)
  have hdiff : HasFDerivAt (iteratedFDeriv ℝ k Φ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × E) ℂ)
        (iteratedFDeriv ℝ (k + 1) Φ (u, x))) (u, x) := by
    have hd := (hcd.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k) (u, x)).hasFDerivAt
    have heq : fderiv ℝ (iteratedFDeriv ℝ k Φ) (u, x) =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × E) ℂ)
          (iteratedFDeriv ℝ (k + 1) Φ (u, x)) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; simp
    rwa [heq] at hd
  have hline : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
  have hcomp := hdiff.comp_hasDerivAt u hline
  have heval : HasDerivAt
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × E) ℂ (fun i => (0, v i))) ∘
        (fun s : ℝ => iteratedFDeriv ℝ k Φ (s, x)))
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × E) ℂ (fun i => (0, v i)))
        (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × E) ℂ)
          (iteratedFDeriv ℝ (k + 1) Φ (u, x))) ((1 : ℝ), (0 : E)))) u :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × E) ℂ (fun i => (0, v i))).hasFDerivAt.comp_hasDerivAt u hcomp
  simpa [Function.comp_def] using heval

private lemma iteratedFDeriv_dTime_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (k : ℕ) (z : ℝ × E) (w : Fin k → ℝ × E) :
    iteratedFDeriv ℝ k (dTime Φ) z w =
      iteratedFDeriv ℝ (k + 1) Φ z (Fin.snoc w ((1 : ℝ), (0 : E))) := by
  have hd : (dTime Φ : ℝ × E → ℂ) = fun y => fderiv ℝ Φ y ((1 : ℝ), (0 : E)) := by
    ext y
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv ((1 : ℝ), (0 : E)) Φ y
  rw [hd]
  have hcomp : (fun y => fderiv ℝ Φ y ((1 : ℝ), (0 : E))) =
      (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))) ∘ (fderiv ℝ Φ) := rfl
  rw [hcomp]
  have hcd : ContDiff ℝ k (fderiv ℝ Φ) := (Φ.smooth (k + 1)).fderiv_right (by norm_cast)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : E))) hcd.contDiffAt le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  have hsucc := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := (Φ : ℝ × E → ℂ)) (x := z) (n := k)
  rw [hsucc]
  simp

private lemma iteratedFDeriv_snoc_eq_cons {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e₀ : D) : ∀ (k : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (Ψ : D → F), ContDiff ℝ (k + 1) Ψ → ∀ (z : D) (w : Fin k → D),
      iteratedFDeriv ℝ (k + 1) Ψ z (Fin.snoc w e₀) =
        iteratedFDeriv ℝ (k + 1) Ψ z (Fin.cons e₀ w)
  | 0, _, _, _, Ψ, _, z, w => by
    congr 1
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  | k + 1, F, _, _, Ψ, hΨ, z, w => by
    have hsnoc : Fin.snoc (α := fun _ => D) w e₀ =
        Fin.cons (α := fun _ => D) (w 0) (Fin.snoc (α := fun _ => D) (Fin.tail w) e₀) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) j
        · simp [Fin.snoc_last]
        · have hl : l.castSucc.succ = l.succ.castSucc := rfl
          rw [Fin.cons_succ, Fin.snoc_castSucc, hl, Fin.snoc_castSucc]
          rfl
    rw [hsnoc]
    have hswap : ∀ (a b : D) (u : Fin k → D),
        iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons a (Fin.cons b u)) =
          iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons b (Fin.cons a u)) := by
      intro a b u
      have hcd2 : ContDiff ℝ 2 (fun y : D => iteratedFDeriv ℝ k Ψ y u) := by
        have h1 : ContDiff ℝ 2 (iteratedFDeriv ℝ k Ψ) :=
          hΨ.iteratedFDeriv_right (i := k) (by norm_cast; omega)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => D) F u).contDiff.comp h1
      have hsymm := (hcd2.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
      have hval : ∀ (x₁ x₂ : D),
          fderiv ℝ (fderiv ℝ (fun y : D => iteratedFDeriv ℝ k Ψ y u)) z x₁ x₂ =
            iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons x₁ (Fin.cons x₂ u)) := by
        intro x₁ x₂
        have hf1 : fderiv ℝ (fun y : D => iteratedFDeriv ℝ k Ψ y u) =
            fun y => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => D) F u).comp
              (fderiv ℝ (iteratedFDeriv ℝ k Ψ) y) := by
          ext y d
          have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k Ψ) y :=
            (hΨ.differentiable_iteratedFDeriv (m := k) (by norm_cast; omega) y)
          have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => D) F u).hasFDerivAt.comp y
            hd.hasFDerivAt).fderiv
          change fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => D) F u) ∘
            iteratedFDeriv ℝ k Ψ) y d = _
          rw [this]
        have hf1' : ∀ y : D, fderiv ℝ (fun y' : D => iteratedFDeriv ℝ k Ψ y' u) y x₂ =
            iteratedFDeriv ℝ (k + 1) Ψ y (Fin.cons x₂ u) := by
          intro y
          rw [hf1]
          simp [iteratedFDeriv_succ_apply_left]
        have hf2 : HasFDerivAt (fun y : D => fderiv ℝ (fun y' : D => iteratedFDeriv ℝ k Ψ y' u) y x₂)
            (ContinuousLinearMap.apply ℝ F x₂ |>.comp
              (fderiv ℝ (fderiv ℝ (fun y' : D => iteratedFDeriv ℝ k Ψ y' u)) z)) z :=
          (ContinuousLinearMap.apply ℝ F x₂).hasFDerivAt.comp z
            ((hcd2.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero z).hasFDerivAt
        have hf2' : HasFDerivAt (fun y : D => iteratedFDeriv ℝ (k + 1) Ψ y (Fin.cons x₂ u))
            ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => D) F (Fin.cons x₂ u)).comp
              (fderiv ℝ (iteratedFDeriv ℝ (k + 1) Ψ) z)) z :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => D) F (Fin.cons x₂ u)).hasFDerivAt.comp z
            (hΨ.differentiable_iteratedFDeriv (m := k + 1) (by norm_cast; omega) z).hasFDerivAt
        have hfun_eq : (fun y : D => fderiv ℝ (fun y' : D => iteratedFDeriv ℝ k Ψ y' u) y x₂) =
            fun y => iteratedFDeriv ℝ (k + 1) Ψ y (Fin.cons x₂ u) := funext hf1'
        rw [hfun_eq] at hf2
        have huniq := hf2.unique hf2'
        have happ := congr_arg (fun L : D →L[ℝ] F => L x₁) huniq
        simpa [iteratedFDeriv_succ_apply_left] using happ
      rw [← hval a b, ← hval b a]
      exact hsymm.eq a b
    have hfun : (fun y : D => iteratedFDeriv ℝ (k + 1) Ψ y (Fin.snoc (Fin.tail w) e₀)) =
        (fun y : D => iteratedFDeriv ℝ (k + 1) Ψ y (Fin.cons e₀ (Fin.tail w))) :=
      funext (fun y => iteratedFDeriv_snoc_eq_cons e₀ k Ψ (hΨ.of_le (by norm_cast; omega)) y (Fin.tail w))
    have hstep1 : iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons (w 0) (Fin.snoc (Fin.tail w) e₀)) =
        iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons (w 0) (Fin.cons e₀ (Fin.tail w))) := by
      have hf_eq : ∀ v : Fin (k + 1) → D,
          fderiv ℝ (fun y : D => iteratedFDeriv ℝ (k + 1) Ψ y v) z (w 0) =
            iteratedFDeriv ℝ (k + 2) Ψ z (Fin.cons (w 0) v) := fun v => by
        have hd := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => D) F v).hasFDerivAt.comp z
          (hΨ.differentiable_iteratedFDeriv (m := k + 1) (by norm_cast; omega) z).hasFDerivAt
        change fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => D) F v) ∘
          (fun y => iteratedFDeriv ℝ (k + 1) Ψ y)) z (w 0) = _
        rw [hd.fderiv]
        simp [iteratedFDeriv_succ_apply_left]
      rw [← hf_eq, ← hf_eq, hfun]
    rw [hstep1, hswap (w 0) e₀ (Fin.tail w), Fin.cons_self_tail]

private lemma iteratedFDeriv_dslice_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (k : ℕ) (u : ℝ) (x : E) (v : Fin k → E) :
    iteratedFDeriv ℝ k (dsliceMap Φ u) x v =
      iteratedFDeriv ℝ (k + 1) Φ (u, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, v i))) := by
  change iteratedFDeriv ℝ k (fun y => (dTime Φ : ℝ × E → ℂ) (u, y)) x v = _
  rw [iteratedFDeriv_comp_inrAffine (dTime Φ) u k x v, iteratedFDeriv_dTime_apply]
  exact iteratedFDeriv_snoc_eq_cons ((1 : ℝ), (0 : E)) k (Φ : ℝ × E → ℂ) (Φ.smooth (k + 1)) (u, x)
    (fun i => (0, v i))

private lemma norm_iteratedFDeriv_slice_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : SchwartzMap (ℝ × E) ℂ) (u v : ℝ) (m k : ℕ) :
    SchwartzMap.seminorm ℝ m k (sliceMap Ψ u - sliceMap Ψ v) ≤
      |u - v| * SchwartzMap.seminorm ℝ m (k + 1) Ψ := by
  refine SchwartzMap.seminorm_le_bound ℝ m k _ (mul_nonneg (abs_nonneg _) (apply_nonneg _ _)) (fun x => ?_)
  have hsub : iteratedFDeriv ℝ k (sliceMap Ψ u - sliceMap Ψ v) x =
      iteratedFDeriv ℝ k (sliceMap Ψ u) x - iteratedFDeriv ℝ k (sliceMap Ψ v) x := by
    have h1 := iteratedFDeriv_sub (i := k) ((sliceMap Ψ u).smooth k) ((sliceMap Ψ v).smooth k)
    exact congr_fun h1 x
  rw [hsub]
  have hsmul : ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (sliceMap Ψ u) x - iteratedFDeriv ℝ k (sliceMap Ψ v) x‖ =
      ‖(‖x‖ ^ m : ℝ) • (iteratedFDeriv ℝ k (sliceMap Ψ u) x - iteratedFDeriv ℝ k (sliceMap Ψ v) x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  rw [hsmul]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (abs_nonneg _) (apply_nonneg _ _)) (fun w => ?_)
  rw [smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  have hdiff : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ => iteratedFDeriv ℝ k Ψ (r, x) (fun i => (0, w i)))
      (iteratedFDeriv ℝ (k + 1) Ψ (s, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))) s :=
    fun s => hasDerivAt_iteratedFDeriv_slice Ψ k x w s
  have hbd_deriv : ∀ s : ℝ,
      ‖x‖ ^ m * ‖iteratedFDeriv ℝ (k + 1) Ψ (s, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))‖ ≤
        SchwartzMap.seminorm ℝ m (k + 1) Ψ * ∏ i : Fin k, ‖w i‖ := by
    intro s
    have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (k + 1) Ψ (s, x))
      (Fin.cons (α := fun _ => ℝ × E) ((1 : ℝ), (0 : E)) (fun i => (0, w i)))
    have hprod : (∏ i : Fin (k + 1), ‖(Fin.cons (α := fun _ => ℝ × E) ((1 : ℝ), (0 : E)) (fun j : Fin k => ((0 : ℝ), w j))) i‖) =
        ∏ i : Fin k, ‖w i‖ := by
      rw [Fin.prod_univ_succ]
      simp [Prod.norm_def]
    rw [hprod] at h1
    have hx_le : ‖x‖ ≤ ‖(s, x)‖ := by simp [Prod.norm_def]
    calc ‖x‖ ^ m * ‖iteratedFDeriv ℝ (k + 1) Ψ (s, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))‖
        ≤ ‖x‖ ^ m * (‖iteratedFDeriv ℝ (k + 1) Ψ (s, x)‖ * ∏ i : Fin k, ‖w i‖) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg x) m)
      _ = (‖x‖ ^ m * ‖iteratedFDeriv ℝ (k + 1) Ψ (s, x)‖) * ∏ i : Fin k, ‖w i‖ := by ring
      _ ≤ (‖(s, x)‖ ^ m * ‖iteratedFDeriv ℝ (k + 1) Ψ (s, x)‖) * ∏ i : Fin k, ‖w i‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx_le m) (norm_nonneg _))
            (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ ≤ SchwartzMap.seminorm ℝ m (k + 1) Ψ * ∏ i : Fin k, ‖w i‖ :=
          mul_le_mul_of_nonneg_right (SchwartzMap.le_seminorm ℝ m (k + 1) Ψ (s, x))
            (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  -- Apply MVT to `r ↦ (‖x‖^m : ℝ) • iteratedFDeriv ℝ k Ψ (r, x) (0, w)`
  let F : ℝ → ℂ := fun r => (‖x‖ ^ m : ℝ) • iteratedFDeriv ℝ k Ψ (r, x) (fun i => (0, w i))
  have hF_deriv : ∀ s : ℝ, HasDerivAt F
      ((‖x‖ ^ m : ℝ) • iteratedFDeriv ℝ (k + 1) Ψ (s, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))) s :=
    fun s => (hdiff s).const_smul (‖x‖ ^ m : ℝ)
  have hmvt : ‖F u - F v‖ ≤ (SchwartzMap.seminorm ℝ m (k + 1) Ψ * ∏ i : Fin k, ‖w i‖) * ‖u - v‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (s := Set.univ)
      (fun s _ => (hF_deriv s).hasDerivWithinAt) (fun s _ => ?_) convex_univ (Set.mem_univ v) (Set.mem_univ u)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
    exact hbd_deriv s
  have hFeq : ‖x‖ ^ m * ‖(iteratedFDeriv ℝ k (sliceMap Ψ u) x - iteratedFDeriv ℝ k (sliceMap Ψ v) x) w‖ =
      ‖F u - F v‖ := by
    rw [sub_apply]
    change ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (fun y => Ψ (u, y)) x w -
        iteratedFDeriv ℝ k (fun y => Ψ (v, y)) x w‖ = _
    rw [iteratedFDeriv_comp_inrAffine Ψ u k x w,
      iteratedFDeriv_comp_inrAffine Ψ v k x w]
    simp only [F, ← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
  rw [hFeq]
  calc ‖F u - F v‖
      ≤ (SchwartzMap.seminorm ℝ m (k + 1) Ψ * ∏ i : Fin k, ‖w i‖) * ‖u - v‖ := hmvt
    _ = |u - v| * SchwartzMap.seminorm ℝ m (k + 1) Ψ * ∏ i : Fin k, ‖w i‖ := by
        rw [Real.norm_eq_abs]; ring

private lemma continuous_sliceMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : SchwartzMap (ℝ × E) ℂ) : Continuous (sliceMap Ψ) := by
  have hws : WithSeminorms (schwartzSeminormFamily ℝ E ℂ) := schwartz_withSeminorms ℝ E ℂ
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, hws.tendsto_nhds (sliceMap Ψ) (sliceMap Ψ u)]
  intro ⟨m, k⟩ ε hε
  simp only [SchwartzMap.schwartzSeminormFamily_apply]
  let M := SchwartzMap.seminorm ℝ m (k + 1) Ψ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  refine Metric.eventually_nhds_iff.mpr ⟨ε / M, div_pos hε hM, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv
  have h1 := norm_iteratedFDeriv_slice_sub_le Ψ v u m k
  calc SchwartzMap.seminorm ℝ m k (sliceMap Ψ v - sliceMap Ψ u)
      ≤ |v - u| * SchwartzMap.seminorm ℝ m (k + 1) Ψ := h1
    _ ≤ |v - u| * M := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hv hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private noncomputable def riemannSumSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) (N : ℕ) : SchwartzMap E ℂ :=
  (t / ((N + 1 : ℕ) : ℝ)) • ∑ j : Fin (N + 1), dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ))

private lemma tendsto_riemannSumSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => riemannSumSlice Φ t N) atTop (𝓝 (sliceMap Φ t - sliceMap Φ 0)) := by
  have hws : WithSeminorms (schwartzSeminormFamily ℝ E ℂ) := schwartz_withSeminorms ℝ E ℂ
  rw [hws.tendsto_nhds]
  intro ⟨m, k⟩ ε hε
  simp only [SchwartzMap.schwartzSeminormFamily_apply]
  -- Bound `seminorm m k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) ≤ t^2 / (N + 1) * seminorm m (k + 1) (dTime Φ)`
  have hbd : ∀ N : ℕ,
      SchwartzMap.seminorm ℝ m k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) ≤
        t ^ 2 / ((N + 1 : ℕ) : ℝ) * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) := by
    intro N
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    refine SchwartzMap.seminorm_le_bound ℝ m k _ (by positivity) (fun x => ?_)
    rw [show ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) x‖ =
        ‖(‖x‖ ^ m : ℝ) • iteratedFDeriv ℝ k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) x‖ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun w => ?_)
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
    -- Evaluate `iteratedFDeriv` linearly on the finite sum
    let h : ℝ → ℂ := fun u => iteratedFDeriv ℝ k Φ (u, x) (fun i => (0, w i))
    let h' : ℝ → ℂ := fun u => iteratedFDeriv ℝ k (dsliceMap Φ u) x w
    have hh_deriv : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u => by
      have hd := hasDerivAt_iteratedFDeriv_slice Φ k x w u
      rwa [← iteratedFDeriv_dslice_eq_deriv Φ k u x w] at hd
    have hh'_cont : Continuous h' := by
      have h1 : Continuous (fun u : ℝ => iteratedFDeriv ℝ (k + 1) Φ (u, x)
          (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => ℝ × E) ℂ
          (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))).continuous.comp
          (((Φ.smooth (k + 1)).continuous_iteratedFDeriv le_rfl).comp
            (continuous_id.prodMk continuous_const))
      have heq : h' = fun u => iteratedFDeriv ℝ (k + 1) Φ (u, x)
          (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i))) := by
        ext u; exact iteratedFDeriv_dslice_eq_deriv Φ k u x w
      rwa [heq]
    -- Expand `iteratedFDeriv ℝ k (riemannSumSlice - (slice t - slice 0)) x w`
    have hval : iteratedFDeriv ℝ k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) x w =
        ((t / ((N + 1 : ℕ) : ℝ)) • ∑ j : Fin (N + 1), h' ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ))) -
        (h t - h 0) := by
      have hsub1 := iteratedFDeriv_sub (i := k)
        ((riemannSumSlice Φ t N).smooth k) ((sliceMap Φ t - sliceMap Φ 0).smooth k)
      have hsub2 := iteratedFDeriv_sub (i := k)
        ((sliceMap Φ t).smooth k) ((sliceMap Φ 0).smooth k)
      have hsmul1 : iteratedFDeriv ℝ k (riemannSumSlice Φ t N) x =
          (t / ((N + 1 : ℕ) : ℝ)) • ∑ j : Fin (N + 1), iteratedFDeriv ℝ k (dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ))) x := by
        have hfn : (riemannSumSlice Φ t N : E → ℂ) =
            (t / ((N + 1 : ℕ) : ℝ)) • (fun y => ∑ j : Fin (N + 1), (dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ)) : E → ℂ) y) := by
          ext y; simp [riemannSumSlice]
        rw [hfn]
        have hsum_cd : ContDiff ℝ k (fun y => ∑ j : Fin (N + 1), (dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ)) : E → ℂ) y) :=
          ContDiff.sum (fun j _ => (dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ))).smooth k)
        rw [iteratedFDeriv_const_smul_apply hsum_cd.contDiffAt]
        congr 1
        simpa [Finset.sum_apply] using congr_fun (iteratedFDeriv_sum (u := (Finset.univ : Finset (Fin (N + 1))))
          (fun j _ => (dsliceMap Φ ((j : ℝ) * t / ((N + 1 : ℕ) : ℝ))).smooth k)) x
      have hsub1' : iteratedFDeriv ℝ k (riemannSumSlice Φ t N - (sliceMap Φ t - sliceMap Φ 0)) x =
          iteratedFDeriv ℝ k (riemannSumSlice Φ t N) x - iteratedFDeriv ℝ k (sliceMap Φ t - sliceMap Φ 0) x :=
        congr_fun hsub1 x
      have hsub2' : iteratedFDeriv ℝ k (sliceMap Φ t - sliceMap Φ 0) x =
          iteratedFDeriv ℝ k (sliceMap Φ t) x - iteratedFDeriv ℝ k (sliceMap Φ 0) x :=
        congr_fun hsub2 x
      rw [hsub1', sub_apply, hsmul1, smul_apply, sum_apply,
        hsub2', sub_apply]
      congr 1
      change iteratedFDeriv ℝ k (fun y => Φ (t, y)) x w - iteratedFDeriv ℝ k (fun y => Φ (0, y)) x w = _
      rw [iteratedFDeriv_comp_inrAffine Φ t k x w,
        iteratedFDeriv_comp_inrAffine Φ 0 k x w]
    rw [hval]
    -- Write `h t - h 0 = ∫ u in 0..t, h' u` and split into `N + 1` intervals `[j*t/(N+1), (j+1)*t/(N+1)]`
    let step : ℝ := t / ((N + 1 : ℕ) : ℝ)
    let pts : ℕ → ℝ := fun j => (j : ℝ) * step
    have hftc : h t - h 0 = ∫ u in (0 : ℝ)..t, h' u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hh_deriv u)
        (hh'_cont.intervalIntegrable 0 t)).symm
    have hsplit : (∫ u in (0 : ℝ)..t, h' u) =
        ∑ j : Fin (N + 1), ∫ u in pts j..pts (j.1 + 1), h' u := by
      have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pts) (n := N + 1)
        (fun j _ => hh'_cont.intervalIntegrable (pts j) (pts (j + 1)))
      have h0 : pts 0 = 0 := by simp [pts]
      have hlast : pts (N + 1) = t := by
        simp only [pts, step]; field_simp [hNpos.ne']
      rw [h0, hlast] at hsum_int
      rw [← hsum_int, Fin.sum_univ_eq_sum_range (fun j => ∫ u in pts j..pts (j + 1), h' u)]
    have hdiff_int : ((step • ∑ j : Fin (N + 1), h' (pts j)) - (h t - h 0)) =
        ∑ j : Fin (N + 1), ∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u) := by
      rw [hftc, hsplit, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hstep_eq : step = pts (j.1 + 1) - pts j := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; ring
      have hconst : step • h' (pts j) = ∫ _u in pts j..pts (j.1 + 1), h' (pts j) := by
        rw [intervalIntegral.integral_const, hstep_eq]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hh'_cont.intervalIntegrable _ _)]
    have hpts_eq : ∀ j : Fin (N + 1), (j : ℝ) * t / ((N + 1 : ℕ) : ℝ) = pts j := fun j => by
      simp only [pts, step]; ring
    simp_rw [hpts_eq]
    change ‖x‖ ^ m * ‖(step • ∑ j : Fin (N + 1), h' (pts j)) - (h t - h 0)‖ ≤ _
    rw [hdiff_int]
    -- Bound each term `‖x‖ ^ m * ‖∫ u in pts j..pts (j+1), (h' (pts j) - h' u)‖`
    have hterm_bd : ∀ j : Fin (N + 1),
        ‖x‖ ^ m * ‖∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u)‖ ≤
          step ^ 2 * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) * ∏ i : Fin k, ‖w i‖ := by
      intro j
      have hle_pts : pts j ≤ pts (j.1 + 1) := by
        simp only [pts, Nat.cast_add, Nat.cast_one]
        have : 0 ≤ step := div_nonneg ht hNpos.le
        nlinarith
      have hlen : pts (j.1 + 1) - pts j = step := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; ring
      have hint_bd : ‖∫ u in pts j..pts (j.1 + 1), ((‖x‖ ^ m : ℝ) • (h' (pts j) - h' u))‖ ≤
          (step * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) * ∏ i : Fin k, ‖w i‖) *
            |pts (j.1 + 1) - pts j| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => ?_)
        rw [Set.uIoc_of_le hle_pts] at hu
        have hdist : |pts j - u| ≤ step := by
          rw [abs_of_nonpos (by linarith [hu.1])]
          linarith [hu.2, hlen]
        have hsub_sem := norm_iteratedFDeriv_slice_sub_le (dTime Φ) (pts j) u m k
        have h1 : ‖x‖ ^ m * ‖h' (pts j) - h' u‖ ≤
            |pts j - u| * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) * ∏ i : Fin k, ‖w i‖ := by
          have hsub_it : h' (pts j) - h' u =
              iteratedFDeriv ℝ k (dsliceMap Φ (pts j) - dsliceMap Φ u) x w := by
            have h1' := iteratedFDeriv_sub (i := k)
              ((dsliceMap Φ (pts j)).smooth k) ((dsliceMap Φ u).smooth k)
            have h1'' : iteratedFDeriv ℝ k (dsliceMap Φ (pts j) - dsliceMap Φ u) x =
                iteratedFDeriv ℝ k (dsliceMap Φ (pts j)) x - iteratedFDeriv ℝ k (dsliceMap Φ u) x :=
              congr_fun h1' x
            rw [h1'', sub_apply]
          rw [hsub_it]
          calc ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (dsliceMap Φ (pts j) - dsliceMap Φ u) x w‖
              ≤ ‖x‖ ^ m * (‖iteratedFDeriv ℝ k (dsliceMap Φ (pts j) - dsliceMap Φ u) x‖ *
                  ∏ i : Fin k, ‖w i‖) :=
                mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _)
                  (pow_nonneg (norm_nonneg x) m)
            _ = (‖x‖ ^ m * ‖iteratedFDeriv ℝ k (dsliceMap Φ (pts j) - dsliceMap Φ u) x‖) *
                  ∏ i : Fin k, ‖w i‖ := by ring
            _ ≤ SchwartzMap.seminorm ℝ m k (dsliceMap Φ (pts j) - dsliceMap Φ u) *
                  ∏ i : Fin k, ‖w i‖ :=
                mul_le_mul_of_nonneg_right (SchwartzMap.le_seminorm ℝ m k _ x)
                  (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
            _ ≤ (|pts j - u| * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ)) *
                  ∏ i : Fin k, ‖w i‖ :=
                mul_le_mul_of_nonneg_right hsub_sem (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)]
        exact le_trans h1 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdist (apply_nonneg _ _))
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
      rw [intervalIntegral.integral_smul, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) m)] at hint_bd
      rw [hlen, abs_of_nonneg (div_nonneg ht hNpos.le)] at hint_bd
      calc ‖x‖ ^ m * ‖∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u)‖
          ≤ step * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) * (∏ i : Fin k, ‖w i‖) * step :=
            hint_bd
        _ = step ^ 2 * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) * ∏ i : Fin k, ‖w i‖ := by ring
    calc ‖x‖ ^ m * ‖∑ j : Fin (N + 1), ∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u)‖
        ≤ ‖x‖ ^ m * ∑ j : Fin (N + 1), ‖∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg x) m)
      _ = ∑ j : Fin (N + 1), ‖x‖ ^ m * ‖∫ u in pts j..pts (j.1 + 1), (h' (pts j) - h' u)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin (N + 1), step ^ 2 * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) *
            ∏ i : Fin k, ‖w i‖ := Finset.sum_le_sum (fun j _ => hterm_bd j)
      _ = ((N + 1 : ℕ) : ℝ) * (step ^ 2 * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) *
            ∏ i : Fin k, ‖w i‖) := by simp
      _ = t ^ 2 / ((N + 1 : ℕ) : ℝ) * SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ) *
            ∏ i : Fin k, ‖w i‖ := by
          dsimp only [step]; field_simp [hNpos.ne']
  -- Now let `N → ∞`: `t ^ 2 / (N + 1) * M → 0 < ε`
  have hlim0 : Tendsto (fun N : ℕ => t ^ 2 / ((N + 1 : ℕ) : ℝ) *
      SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using this
    have hmul := (tendsto_const_nhds (x := t ^ 2)).mul hinv
    have hmul2 := hmul.mul (tendsto_const_nhds (x := SchwartzMap.seminorm ℝ m (k + 1) (dTime Φ)))
    simpa [div_eq_mul_inv] using hmul2
  filter_upwards [(tendsto_order.mp hlim0).2 ε hε] with N hN
  exact lt_of_le_of_lt (hbd N) hN

private lemma f_slice_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → (SchwartzMap E ℂ →L[ℂ] ℂ))
    (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) (ht : 0 ≤ t) :
    f t (sliceMap Φ t) = f t (sliceMap Φ 0) + ∫ u in (0 : ℝ)..t, f t (dsliceMap Φ u) := by
  have hlim1 : Tendsto (fun N : ℕ => f t (riemannSumSlice Φ t N)) atTop
      (𝓝 (f t (sliceMap Φ t - sliceMap Φ 0))) :=
    ((f t).continuous.tendsto _).comp (tendsto_riemannSumSlice Φ t ht)
  have hcont_g : Continuous (fun u : ℝ => f t (dsliceMap Φ u)) :=
    (f t).continuous.comp (continuous_sliceMap (dTime Φ))
  -- Show Riemann sums of `g u = f t (dsliceMap Φ u)` also converge to `∫ u in 0..t, g u`
  have hlim2 : Tendsto (fun N : ℕ => f t (riemannSumSlice Φ t N)) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, f t (dsliceMap Φ u))) := by
    let g : ℝ → ℂ := fun u => f t (dsliceMap Φ u)
    have huc : UniformContinuousOn g (Set.Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont_g.continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨0, fun N _ => ?_⟩
      simp [riemannSumSlice, hε]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * t)) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / δ)
      refine ⟨N₀, fun N hN => ?_⟩
      have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      let step : ℝ := t / ((N + 1 : ℕ) : ℝ)
      let pts : ℕ → ℝ := fun j => (j : ℝ) * step
      have hstep_lt : step < δ := by
        have h1 : t / δ < ((N + 1 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
          have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
          linarith
        exact (div_lt_iff₀ hNpos).mpr (by
          have := (div_lt_iff₀ hδ).mp h1; linarith)
      have hfn : f t (riemannSumSlice Φ t N) = step • ∑ j : Fin (N + 1), g (pts j) := by
        unfold riemannSumSlice
        rw [(f t).map_smul_of_tower, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have : (j : ℝ) * t / ((N + 1 : ℕ) : ℝ) = pts j := by simp only [pts, step]; ring
        rw [this]
      rw [hfn, dist_eq_norm]
      have hsplit : (∫ u in (0 : ℝ)..t, g u) =
          ∑ j : Fin (N + 1), ∫ u in pts j..pts (j.1 + 1), g u := by
        have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pts) (n := N + 1)
          (fun j _ => hcont_g.intervalIntegrable (pts j) (pts (j + 1)))
        have h0 : pts 0 = 0 := by simp [pts]
        have hlast : pts (N + 1) = t := by simp only [pts, step]; field_simp [hNpos.ne']
        rw [h0, hlast] at hsum_int
        rw [← hsum_int, Fin.sum_univ_eq_sum_range (fun j => ∫ u in pts j..pts (j + 1), g u)]
      rw [hsplit, Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (N + 1),
          ‖step • g (pts j) - ∫ u in pts j..pts (j.1 + 1), g u‖ ≤ (ε / (2 * t)) * step := by
        intro j
        have hstep_eq : step = pts (j.1 + 1) - pts j := by
          simp only [pts, Nat.cast_add, Nat.cast_one]; ring
        have hconst : step • g (pts j) = ∫ _u in pts j..pts (j.1 + 1), g (pts j) := by
          rw [intervalIntegral.integral_const, hstep_eq]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hcont_g.intervalIntegrable _ _)]
        have hle_pts : pts j ≤ pts (j.1 + 1) := by
          have : 0 ≤ step := div_nonneg ht hNpos.le
          linarith
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts j) (b := pts (j.1 + 1))
          (C := ε / (2 * t)) (f := fun u => g (pts j) - g u) (fun u hu => by
            rw [Set.uIoc_of_le hle_pts] at hu
            have hj_mem : pts j ∈ Set.Icc 0 t := by
              refine ⟨by positivity, ?_⟩
              have hjle : ((j : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt j.2)
              calc (j : ℝ) * step ≤ ((N + 1 : ℕ) : ℝ) * step :=
                    mul_le_mul_of_nonneg_right hjle (div_nonneg ht hNpos.le)
                _ = t := by dsimp only [step]; field_simp [hNpos.ne']
            have hu_mem : u ∈ Set.Icc 0 t := by
              refine ⟨le_trans hj_mem.1 hu.1.le, le_trans hu.2 ?_⟩
              have hjle : ((j.1 + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr j.2
              calc ((j.1 + 1 : ℕ) : ℝ) * step ≤ ((N + 1 : ℕ) : ℝ) * step :=
                    mul_le_mul_of_nonneg_right hjle (div_nonneg ht hNpos.le)
                _ = t := by dsimp only [step]; field_simp [hNpos.ne']
            have hdist_lt : dist (pts j) u < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.1])]
              linarith [hu.2, hstep_eq, hstep_lt]
            have := hδ_unif (pts j) hj_mem u hu_mem hdist_lt
            rw [dist_eq_norm] at this
            exact this.le)
        rw [← hstep_eq, abs_of_nonneg (div_nonneg ht hNpos.le)] at hbd
        exact hbd
      calc ‖∑ j : Fin (N + 1), (step • g (pts j) - ∫ u in pts j..pts (j.1 + 1), g u)‖
          ≤ ∑ j : Fin (N + 1), ‖step • g (pts j) - ∫ u in pts j..pts (j.1 + 1), g u‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin (N + 1), (ε / (2 * t)) * step := Finset.sum_le_sum (fun j _ => hterm j)
        _ = ((N + 1 : ℕ) : ℝ) * ((ε / (2 * t)) * step) := by simp
        _ = ε / 2 := by dsimp only [step]; field_simp [hNpos.ne', ht_pos.ne']
        _ < ε := half_lt_self hε
  have heq := tendsto_nhds_unique hlim1 hlim2
  rw [map_sub] at heq
  exact eq_add_of_sub_eq' heq

/-! ### Part 4: Carathéodory joint measurability, Fubini, and `Λ` -/

private lemma aeStronglyMeasurable_caratheodory {T : ℝ}
    (G : ℝ → ℝ → ℂ)
    (hG_meas : ∀ u : ℝ, AEStronglyMeasurable (fun t => G t u) (volume.restrict (Set.Icc 0 T)))
    (hG_cont : ∀ t : ℝ, Continuous (fun u => G t u)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc 0 T))) := by
  let μ := volume.restrict (Set.Icc 0 T)
  let approx : ℕ → ℝ × ℝ → ℂ := fun N p =>
    G p.1 ((⌊p.2 * ((N + 1 : ℕ) : ℝ)⌋ : ℤ) / ((N + 1 : ℕ) : ℝ))
  have happrox_meas : ∀ N : ℕ, AEStronglyMeasurable (approx N) (μ.prod μ) := by
    intro N
    let M : ℕ := (⌈|T|⌉₊ + 1) * (N + 1)
    have hfin_ae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
        approx N p = ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ({u : ℝ | ⌊u * ((N + 1 : ℕ) : ℝ)⌋ = k}).indicator
            (fun _ => G p.1 ((k : ℝ) / ((N + 1 : ℕ) : ℝ))) p.2 := by
      have hmem2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc 0 T := by
        have h : ∀ᵐ u : ℝ ∂μ, u ∈ Set.Icc 0 T := ae_restrict_mem (s := Set.Icc 0 T) measurableSet_Icc
        exact Measure.quasiMeasurePreserving_snd.ae h
      filter_upwards [hmem2] with ⟨t, u⟩ hu
      have hk_mem : ⌊u * ((N + 1 : ℕ) : ℝ)⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        rw [Finset.mem_Icc]
        have hu0 : 0 ≤ u := hu.1
        have huT : u ≤ |T| := le_trans hu.2 (le_abs_self T)
        have hTle : |T| ≤ (⌈|T|⌉₊ : ℝ) := Nat.le_ceil |T|
        have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        have hprod_nonneg : 0 ≤ u * ((N + 1 : ℕ) : ℝ) := mul_nonneg hu0 hNpos.le
        have hprod_le : u * ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          have : (M : ℝ) = ((⌈|T|⌉₊ : ℝ) + 1) * ((N + 1 : ℕ) : ℝ) := by
            dsimp only [M]; push_cast; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) hNpos.le
        constructor
        · have : (0 : ℤ) ≤ ⌊u * ((N + 1 : ℕ) : ℝ)⌋ := Int.floor_nonneg.mpr hprod_nonneg
          linarith
        · exact Int.floor_le_iff.mpr (by push_cast at hprod_le ⊢; linarith)
      rw [Finset.sum_eq_single (⌊u * ((N + 1 : ℕ) : ℝ)⌋)]
      · simp [approx]
      · intro k _ hk
        exact Set.indicator_of_notMem (fun h => hk h.symm) _
      · intro hnot; exact (hnot hk_mem).elim
    refine AEStronglyMeasurable.congr ?_ (hfin_ae.mono (fun p hp => hp.symm))
    refine Finset.aestronglyMeasurable_fun_sum _ (fun k _ => ?_)
    have hset_meas : MeasurableSet {u : ℝ | ⌊u * ((N + 1 : ℕ) : ℝ)⌋ = k} :=
      (Int.measurable_floor.comp (measurable_id.mul_const _)) (measurableSet_singleton k)
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 ((k : ℝ) / ((N + 1 : ℕ) : ℝ))) (μ.prod μ) :=
      (hG_meas _).comp_fst
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => if p.2 ∈ {u : ℝ | ⌊u * ((N + 1 : ℕ) : ℝ)⌋ = k} then (1 : ℂ) else 0)
        (μ.prod μ) :=
      (measurable_const.ite (hset_meas.preimage measurable_snd) measurable_const).aestronglyMeasurable
    refine (h1.mul h2).congr (ae_of_all _ (fun p => ?_))
    dsimp only [Pi.mul_apply]
    by_cases hp : p.2 ∈ {u : ℝ | ⌊u * ((N + 1 : ℕ) : ℝ)⌋ = k}
    · rw [Set.indicator_of_mem hp, if_pos hp, mul_one]
    · rw [Set.indicator_of_notMem hp, if_neg hp, mul_zero]
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas (ae_of_all _ (fun ⟨t, u⟩ => ?_))
  have hlim_u : Tendsto (fun N : ℕ => ((⌊u * ((N + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    rw [Real.dist_eq]
    have hfl1 : (⌊u * ((N + 1 : ℕ) : ℝ)⌋ : ℝ) ≤ u * ((N + 1 : ℕ) : ℝ) := Int.floor_le _
    have hfl2 : u * ((N + 1 : ℕ) : ℝ) - 1 < (⌊u * ((N + 1 : ℕ) : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
    have hdiv1 : (⌊u * ((N + 1 : ℕ) : ℝ)⌋ : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ u :=
      (div_le_iff₀ hNpos).mpr hfl1
    have hdiv2 : u - 1 / ((N + 1 : ℕ) : ℝ) < (⌊u * ((N + 1 : ℕ) : ℝ)⌋ : ℝ) / ((N + 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hNpos]
      have : (u - 1 / ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) = u * ((N + 1 : ℕ) : ℝ) - 1 := by
        field_simp [hNpos.ne']
      linarith
    rw [abs_of_nonpos (by linarith)]
    have h1 : 1 / ((N + 1 : ℕ) : ℝ) < ε := by
      have hNlt : 1 / ε < ((N + 1 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      exact (div_lt_iff₀ hNpos).mpr (by have := (div_lt_iff₀ hε).mp hNlt; linarith)
    linarith
  exact ((hG_cont t).tendsto u).comp hlim_u

private lemma main_proof
    (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (f : ℝ → (SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ))
    (hf : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      IntegrableOn (fun t => f t φ) (Set.Icc 0 T)) :
    ∃ Λ : SchwartzMap (ℝ × EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
      ∀ Φ : SchwartzMap (ℝ × EuclideanSpace ℝ (Fin n)) ℂ,
        ∃ slice : ℝ → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
          (∀ t x, slice t x = Φ (t, x)) ∧
          IntegrableOn (fun t => f t (slice t)) (Set.Icc 0 T) ∧
          Λ Φ = ∫ t in Set.Icc 0 T, f t (slice t) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C, s, hC0, hL1⟩ := uniform_L1_bound T f hf
  -- Bound `s.sup seminorm` of `dsliceMap Φ u` by a finite sup of seminorms of `Φ`
  let s' : Finset (ℕ × ℕ) := s ∪ s.image (fun p => (p.1, p.2 + 1))
  have hsem_slice : ∀ (Φ : SchwartzMap (ℝ × E) ℂ) (u : ℝ),
      (s.sup (schwartzSeminormFamily ℝ E ℂ)) (sliceMap Φ u) ≤
        (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
    intro Φ u
    rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply, NNReal.coe_le_coe]
    refine Finset.sup_le (fun p hp => ?_)
    have h1 : SchwartzMap.seminorm ℝ p.1 p.2 (sliceMap Φ u) ≤ SchwartzMap.seminorm ℝ p.1 p.2 Φ :=
      SchwartzMap.seminorm_le_bound ℝ p.1 p.2 _ (apply_nonneg _ _) (norm_iteratedFDeriv_slice_le Φ u p.1 p.2)
    have h2 : (⟨(schwartzSeminormFamily ℝ E ℂ p) (sliceMap Φ u), apply_nonneg _ _⟩ : ℝ≥0) ≤
        ⟨(schwartzSeminormFamily ℝ (ℝ × E) ℂ p) Φ, apply_nonneg _ _⟩ := h1
    exact le_trans h2 (Finset.le_sup (f := fun q => (⟨(schwartzSeminormFamily ℝ (ℝ × E) ℂ q) Φ, apply_nonneg _ _⟩ : ℝ≥0))
      (Finset.mem_union_left _ hp))
  have hsem_dslice : ∀ (Φ : SchwartzMap (ℝ × E) ℂ) (u : ℝ),
      (s.sup (schwartzSeminormFamily ℝ E ℂ)) (dsliceMap Φ u) ≤
        (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
    intro Φ u
    rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply, NNReal.coe_le_coe]
    refine Finset.sup_le (fun p hp => ?_)
    have h1 : SchwartzMap.seminorm ℝ p.1 p.2 (dsliceMap Φ u) ≤ SchwartzMap.seminorm ℝ p.1 (p.2 + 1) Φ := by
      refine SchwartzMap.seminorm_le_bound ℝ p.1 p.2 _ (apply_nonneg _ _) (fun x => ?_)
      have hnorm : ‖iteratedFDeriv ℝ p.2 (dsliceMap Φ u) x‖ ≤ ‖iteratedFDeriv ℝ (p.2 + 1) Φ (u, x)‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun w => ?_)
        rw [iteratedFDeriv_dslice_eq_deriv Φ p.2 u x w]
        calc ‖iteratedFDeriv ℝ (p.2 + 1) Φ (u, x) (Fin.cons ((1 : ℝ), (0 : E)) (fun i => (0, w i)))‖
            ≤ ‖iteratedFDeriv ℝ (p.2 + 1) Φ (u, x)‖ *
                ∏ i : Fin (p.2 + 1), ‖(Fin.cons (α := fun _ => ℝ × E) ((1 : ℝ), (0 : E)) (fun j : Fin p.2 => ((0 : ℝ), w j))) i‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ (p.2 + 1) Φ (u, x)‖ * ∏ i : Fin p.2, ‖w i‖ := by
              congr 1; rw [Fin.prod_univ_succ]; simp [Prod.norm_def]
      have hx_le : ‖x‖ ≤ ‖(u, x)‖ := by simp [Prod.norm_def]
      calc ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 (dsliceMap Φ u) x‖
          ≤ ‖(u, x)‖ ^ p.1 * ‖iteratedFDeriv ℝ (p.2 + 1) Φ (u, x)‖ :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx_le p.1) hnorm (norm_nonneg _)
              (pow_nonneg (norm_nonneg _) p.1)
        _ ≤ SchwartzMap.seminorm ℝ p.1 (p.2 + 1) Φ := SchwartzMap.le_seminorm ℝ p.1 (p.2 + 1) Φ (u, x)
    have h2 : (⟨(schwartzSeminormFamily ℝ E ℂ p) (dsliceMap Φ u), apply_nonneg _ _⟩ : ℝ≥0) ≤
        ⟨(schwartzSeminormFamily ℝ (ℝ × E) ℂ (p.1, p.2 + 1)) Φ, apply_nonneg _ _⟩ := h1
    exact le_trans h2 (Finset.le_sup (f := fun q => (⟨(schwartzSeminormFamily ℝ (ℝ × E) ℂ q) Φ, apply_nonneg _ _⟩ : ℝ≥0))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
  -- Integrability and norm bound of `t ↦ f t (sliceMap Φ t)` on `Icc 0 T`
  have hint_slice : ∀ Φ : SchwartzMap (ℝ × E) ℂ,
      IntegrableOn (fun t => f t (sliceMap Φ t)) (Set.Icc 0 T) ∧
      ‖∫ t in Set.Icc 0 T, f t (sliceMap Φ t)‖ ≤
        C * (1 + T) * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
    intro Φ
    let μ := volume.restrict (Set.Icc 0 T)
    let G : ℝ → ℝ → ℂ := fun t u => f t (dsliceMap Φ u)
    have hG_aem : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) (μ.prod μ) :=
      aeStronglyMeasurable_caratheodory G (fun u => (hf (dsliceMap Φ u)).aestronglyMeasurable)
        (fun t => (f t).continuous.comp (continuous_sliceMap (dTime Φ)))
    have hG_int : Integrable (fun p : ℝ × ℝ => G p.1 p.2) (μ.prod μ) := by
      rw [integrable_prod_iff' hG_aem]
      refine ⟨ae_of_all _ (fun u => hf (dsliceMap Φ u)), ?_⟩
      have hbd_u : ∀ u : ℝ, ∫ t, ‖G t u‖ ∂μ ≤
          C * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := fun u =>
        le_trans (hL1 (dsliceMap Φ u)) (mul_le_mul_of_nonneg_left (hsem_dslice Φ u) hC0)
      refine Integrable.mono' (integrable_const (C * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ))
        ?_ (ae_of_all _ (fun u => ?_))
      · have hsm : StronglyMeasurable (Function.uncurry (Function.curry (hG_aem.norm.mk _))) :=
          hG_aem.norm.stronglyMeasurable_mk
        have hae := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hG_aem.norm.ae_eq_mk)
        refine (StronglyMeasurable.integral_prod_left (μ := μ) hsm).aestronglyMeasurable.congr ?_
        filter_upwards [hae] with u hu
        exact integral_congr_ae (hu.mono (fun t ht => ht.symm))
      · rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hbd_u u
    -- Restrict G to `{p | p.2 ≤ p.1}`
    let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have htri_meas : MeasurableSet tri := (isClosed_le continuous_snd continuous_fst).measurableSet
    have hG_tri_int : Integrable (tri.indicator (fun p : ℝ × ℝ => G p.1 p.2)) (μ.prod μ) :=
      hG_int.indicator htri_meas
    have hinner_int : Integrable (fun t : ℝ => ∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ) μ :=
      hG_tri_int.integral_prod_left
    -- Show for `t ∈ Icc 0 T`, `∫ u, tri.indicator G (t, u) ∂μ = ∫ u in 0..t, f t (dsliceMap Φ u)`
    have hinner_eq : ∀ t ∈ Set.Icc 0 T,
        (∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ) =
          ∫ u in (0 : ℝ)..t, f t (dsliceMap Φ u) := by
      intro t ht
      have h1 : (fun u : ℝ => tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u)) =
          (Set.Iic t).indicator (fun u => G t u) := by
        ext u
        by_cases hu : u ≤ t <;> simp [tri, hu]
      rw [h1, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic t ∩ Set.Icc 0 T = Set.Icc 0 t := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 ht.2⟩
      rw [hinter, intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hslice_ae : (fun t : ℝ => f t (sliceMap Φ t)) =ᵐ[μ]
        (fun t : ℝ => f t (sliceMap Φ 0) +
          ∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hinner_eq t ht]
      exact f_slice_eq_add_integral f Φ t ht.1
    have hint_f : Integrable (fun t : ℝ => f t (sliceMap Φ t)) μ :=
      ((hf (sliceMap Φ 0)).add hinner_int).congr hslice_ae.symm
    refine ⟨hint_f, ?_⟩
    -- Norm bound
    have hbd1 : ∫ t in Set.Icc 0 T, ‖f t (sliceMap Φ 0)‖ ≤
        C * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ :=
      le_trans (hL1 (sliceMap Φ 0)) (mul_le_mul_of_nonneg_left (hsem_slice Φ 0) hC0)
    have hbd2 : ∫ t, ‖∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ‖ ∂μ ≤
        C * T * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
      calc ∫ t, ‖∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ‖ ∂μ
          ≤ ∫ t, ∫ u, ‖tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u)‖ ∂μ ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
              hG_tri_int.norm.integral_prod_left (ae_of_all _ (fun _ => norm_integral_le_integral_norm _))
        _ = ∫ p, ‖tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) p‖ ∂(μ.prod μ) :=
            (integral_prod _ hG_tri_int.norm).symm
        _ ≤ ∫ p, ‖G p.1 p.2‖ ∂(μ.prod μ) := by
            refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hG_int.norm
              (ae_of_all _ (fun p => ?_))
            by_cases h : p ∈ tri <;> simp [h]
        _ = ∫ u, ∫ t, ‖G t u‖ ∂μ ∂μ := integral_prod_symm _ hG_int.norm
        _ ≤ ∫ _u, C * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ ∂μ := by
            refine integral_mono_of_nonneg
              (ae_of_all _ (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
              (integrable_const _) (ae_of_all _ (fun u =>
                le_trans (hL1 (dsliceMap Φ u)) (mul_le_mul_of_nonneg_left (hsem_dslice Φ u) hC0)))
        _ = C * T * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
            rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
              Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]
            ring
    calc ‖∫ t, f t (sliceMap Φ t) ∂μ‖
        = ‖(∫ t, f t (sliceMap Φ 0) ∂μ) +
            ∫ t, ∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ ∂μ‖ := by
          rw [integral_congr_ae hslice_ae, integral_add (hf (sliceMap Φ 0)) hinner_int]
      _ ≤ ‖∫ t, f t (sliceMap Φ 0) ∂μ‖ +
            ‖∫ t, ∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ ∂μ‖ :=
          norm_add_le _ _
      _ ≤ (∫ t, ‖f t (sliceMap Φ 0)‖ ∂μ) +
            ∫ t, ‖∫ u, tri.indicator (fun p : ℝ × ℝ => G p.1 p.2) (t, u) ∂μ‖ ∂μ :=
          add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ ≤ C * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ +
            C * T * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := add_le_add hbd1 hbd2
      _ = C * (1 + T) * (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by ring
  -- Construct `Λ : SchwartzMap (ℝ × E) ℂ →L[ℂ] ℂ` via `SchwartzMap.mkCLMtoNormedSpace`
  let Λ : SchwartzMap (ℝ × E) ℂ →L[ℂ] ℂ :=
    SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
      (fun Φ => ∫ t in Set.Icc 0 T, f t (sliceMap Φ t))
      (fun Φ₁ Φ₂ => by
        have hadd : ∀ t : ℝ, sliceMap (Φ₁ + Φ₂) t = sliceMap Φ₁ t + sliceMap Φ₂ t := fun t => by
          ext x; rfl
        simp_rw [hadd, map_add]
        exact integral_add (hint_slice Φ₁).1 (hint_slice Φ₂).1)
      (fun c Φ => by
        have hsmul : ∀ t : ℝ, sliceMap (c • Φ) t = c • sliceMap Φ t := fun t => by
          ext x; rfl
        simp_rw [hsmul, map_smul, RingHom.id_apply]
        exact integral_smul c _)
      ⟨s', C * (1 + T), by positivity, fun Φ => by
        have h := (hint_slice Φ).2
        have hfam : (s'.sup (schwartzSeminormFamily ℂ (ℝ × E) ℂ)) Φ =
            (s'.sup (schwartzSeminormFamily ℝ (ℝ × E) ℂ)) Φ := by
          rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
          rfl
        rwa [hfam]⟩
  refine ⟨Λ, fun Φ => ⟨sliceMap Φ, fun _ _ => rfl, (hint_slice Φ).1, rfl⟩⟩

end OMA_mo_395060

theorem OMA.solution : type_of% @OMA.S_mo_395060.main :=
  OMA_mo_395060.main_proof


