import OMAStatements.S_mo_363116

-- Problem: subspaces of L_p[0,1] whose unit ball is compact in measure (MathOverflow 363116)
-- Upstream: formal-conjectures statements/mo-363116.lean (declaration OMA.S_mo_363116.main)
-- Credit: @yhay81
-- Proof: V = functions a.e. constant on each dyadic block (2^-(k+1), 2^-k]. V is closed (an Lp
-- limit has an a.e. convergent subsequence) and infinite dimensional (block indicators).
-- In the unit ball the block constants are bounded, so a diagonal (Tychonoff) subsequence has
-- convergent constants; the limit G converges a.e., has norm <= 1 by Fatou, and a.e.
-- convergence on a finite measure space gives convergence in measure.

namespace OMA.P363116

open MeasureTheory Filter Topology Set

noncomputable abbrev μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)

/-- The dyadic blocks `(2^{-(k+1)}, 2^{-k}]`. -/
def I (k : ℕ) : Set ℝ := Ioc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)

theorem I_sub (k : ℕ) : I k ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  refine ⟨le_trans (by positivity) h1.le, h2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem I_meas (k : ℕ) : MeasurableSet (I k) := measurableSet_Ioc

theorem μ_I (k : ℕ) : μ (I k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  rw [Measure.restrict_apply (I_meas k), inter_eq_left.2 (I_sub k), I, Real.volume_Ioc]
  congr 1; ring

theorem μ_I_pos (k : ℕ) : μ (I k) ≠ 0 := by
  rw [μ_I]; simp

variable (p : ENNReal) [Fact (1 ≤ p)]

/-- Functions a.e. constant on every block. -/
noncomputable def V : Submodule ℝ (Lp ℝ p μ) where
  carrier := {f | ∀ k, ∃ c : ℝ, ∀ᵐ x ∂μ, x ∈ I k → f x = c}
  zero_mem' := by
    intro k
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx _
    rw [hx]; rfl
  add_mem' := by
    intro f g hf hg k
    obtain ⟨a, ha⟩ := hf k
    obtain ⟨b, hb⟩ := hg k
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb, Lp.coeFn_add f g] with x h1 h2 h3 hx
    rw [h3, Pi.add_apply, h1 hx, h2 hx]
  smul_mem' := by
    intro c f hf k
    obtain ⟨a, ha⟩ := hf k
    refine ⟨c * a, ?_⟩
    filter_upwards [ha, Lp.coeFn_smul c f] with x h1 h2 hx
    rw [h2, Pi.smul_apply, h1 hx, smul_eq_mul]

theorem V_closed : IsClosed (V p : Set (Lp ℝ p μ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg k
  have hm := tendstoInMeasure_of_tendsto_Lp hfg
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  choose c hc using fun n => hf n k
  have hall : ∀ᵐ x ∂μ, (∀ n, x ∈ I k → f n x = c n) ∧
      Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
    exact (ae_all_iff.2 hc).and hns
  have hall' : ∀ᵐ x ∂μ.restrict (I k), (∀ n, x ∈ I k → f n x = c n) ∧
      Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := ae_restrict_of_ae hall
  obtain ⟨x0, hx0, h0, ht0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ_I_pos k) hall'
  have hcx : Tendsto (fun i => c (ns i)) atTop (𝓝 (g x0)) := by
    refine ht0.congr (fun i => ?_)
    exact h0 (ns i) hx0
  refine ⟨g x0, ?_⟩
  filter_upwards [hall] with x ⟨h1, h2⟩ hx
  have : Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x0)) :=
    hcx.congr (fun i => (h1 (ns i) hx).symm)
  exact tendsto_nhds_unique h2 this

theorem I_disj {j k : ℕ} (h : j ≠ k) : Disjoint (I j) (I k) := by
  wlog hjk : j < k generalizing j k
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hjk) h.symm)).symm
  rw [Set.disjoint_left]
  rintro x ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  have : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem μ_I_ne_top (k : ℕ) : μ (I k) ≠ ⊤ := by rw [μ_I]; simp

/-- The normalized-free indicator of the `k`-th block. -/
noncomputable def e (k : ℕ) : Lp ℝ p μ := indicatorConstLp p (I_meas k) (μ_I_ne_top k) (1 : ℝ)

theorem e_mem (k : ℕ) : e p k ∈ V p := by
  intro j
  refine ⟨if j = k then 1 else 0, ?_⟩
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := I_meas k) (hμs := μ_I_ne_top k)
    (c := (1 : ℝ))] with x hx hxj
  rw [e, hx]
  split_ifs with h
  · subst h; simp [hxj]
  · have : x ∉ I k := fun hk => Set.disjoint_left.1 (I_disj h) hxj hk
    simp [this]

theorem e_indep : LinearIndependent ℝ (fun k => (⟨e p k, e_mem p k⟩ : V p)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : (∑ j ∈ s, g j • e p j) = 0 := by
    have := congrArg Subtype.val hg
    simpa using this
  have hae : ∀ᵐ x ∂μ, (∑ j ∈ s, g j • (e p j : ℝ → ℝ) x) = 0 := by
    have h1 := Lp.coeFn_finsetSum s (fun j => g j • e p j)
    have h2 : ∀ j, ⇑(g j • e p j) =ᵐ[μ] g j • ⇑(e p j) := fun j => Lp.coeFn_smul _ _
    have h3 := ae_all_iff.2 h2
    rw [h0] at h1
    filter_upwards [h1, h3, Lp.coeFn_zero ℝ p μ] with x hx1 hx3 hx0
    have : (0 : ℝ) = (∑ i ∈ s, ⇑(g i • e p i)) x := by rw [← hx1, hx0]; rfl
    rw [this, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hx3 j]; rfl
  have hval : ∀ j, ∀ᵐ x ∂μ, x ∈ I i → (e p j : ℝ → ℝ) x = if j = i then 1 else 0 := by
    intro j
    obtain ⟨c, hc⟩ := (⟨1, rfl⟩ : ∃ c : ℕ, c = 1)
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := I_meas j) (hμs := μ_I_ne_top j)
      (c := (1 : ℝ))] with x hx hxi
    rw [e, hx]
    split_ifs with h
    · subst h; simp [hxi]
    · have : x ∉ I j := fun hj => Set.disjoint_left.1 (I_disj h) hj hxi
      simp [this]
  have hall : ∀ᵐ x ∂μ.restrict (I i), (∑ j ∈ s, g j • (e p j : ℝ → ℝ) x) = 0 ∧
      ∀ j, x ∈ I i → (e p j : ℝ → ℝ) x = if j = i then 1 else 0 :=
    ae_restrict_of_ae (hae.and (ae_all_iff.2 hval))
  obtain ⟨x, hx, hs0, hv⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ_I_pos i) hall
  rw [Finset.sum_eq_single i] at hs0
  · rw [hv i hx] at hs0; simpa using hs0
  · intro j _ hji; rw [hv j hx, if_neg hji]; simp
  · intro h; exact absurd hi h

theorem V_infinite : ¬ FiniteDimensional ℝ (V p) := by
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite _ (e_indep p)

theorem cover (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (h0 : x ≠ 0) : ∃ k, x ∈ I k := by
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < x := exists_pow_lt_of_lt_one hxpos (by norm_num)
  classical
  let n := Nat.find hex
  have hn : (1 / 2 : ℝ) ^ n < x := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h
    have : (1 / 2 : ℝ) ^ n = 1 := by rw [h]; simp
    linarith [hx.2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, ?_, ?_⟩
  · have : n = k + 1 := hk
    rw [← this]; exact hn
  · have := Nat.find_min hex (show k < n by omega)
    exact not_lt.1 this

noncomputable def B (k : ℕ) : ℝ := ((μ (I k)) ^ (1 / p.toReal))⁻¹.toReal

theorem eLp_le_one (f : Lp ℝ p μ) (hf : ‖f‖ ≤ 1) : eLpNorm f p μ ≤ 1 := by
  rw [Lp.norm_def] at hf
  have hne := Lp.eLpNorm_ne_top f
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_one.2 hf

theorem bound (hp1 : 1 < p) (hpt : p ≠ ⊤) (f : Lp ℝ p μ) (hn : ‖f‖ ≤ 1) (k : ℕ) (c : ℝ)
    (hc : ∀ᵐ x ∂μ, x ∈ I k → f x = c) : |c| ≤ B p k := by
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; exact absurd hp1 (not_lt.2 zero_le)
  have h1 := eLpNorm_indicator_le (s := I k) (p := p) (μ := μ) (⇑f)
  have h2 : (I k).indicator (⇑f) =ᵐ[μ] (I k).indicator (fun _ => c) := by
    filter_upwards [hc] with x hx
    by_cases hxk : x ∈ I k
    · rw [Set.indicator_of_mem hxk, Set.indicator_of_mem hxk, hx hxk]
    · rw [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxk]
  rw [eLpNorm_congr_ae h2, eLpNorm_indicator_const (I_meas k) hp0 hpt] at h1
  have h3 := h1.trans (eLp_le_one p f hn)
  have hptr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hm0 : (μ (I k)) ^ (1 / p.toReal) ≠ 0 := by
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact μ_I_pos k h
    · exact μ_I_ne_top k h
  have hmt : (μ (I k)) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (μ_I_ne_top k)
  have h4 : ‖c‖ₑ ≤ ((μ (I k)) ^ (1 / p.toReal))⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le]
    exact h3
  have h5 := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hm0) h4
  rw [B]
  simpa using h5

end OMA.P363116

open OMA.S_mo_363116 OMA.P363116 MeasureTheory Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_363116.main := by
  intro p _ hp1 hpt
  refine ⟨V p, V_closed p, V_infinite p, ?_⟩
  intro f hf
  choose c hc using fun n k => (hf n).1 k
  have hb : ∀ n, (fun k => c n k) ∈ Set.pi Set.univ (fun k => Icc (-B p k) (B p k)) := by
    intro n k _
    exact abs_le.1 (bound p hp1 hpt (f n) (hf n).2 k (c n k) (hc n k))
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi (fun k => isCompact_Icc)).tendsto_subseq hb
  have hcoord : ∀ k, Tendsto (fun j => c (φ j) k) atTop (𝓝 (a k)) :=
    fun k => ((continuous_apply k).tendsto a).comp hlim
  let G : ℝ → ℝ := fun x => ∑' k, (I k).indicator (fun _ => a k) x
  have hG : ∀ k x, x ∈ I k → G x = a k := by
    intro k x hx
    show (∑' j, (I j).indicator (fun _ => a j) x) = a k
    rw [tsum_eq_single k]
    · rw [Set.indicator_of_mem hx]
    · intro j hj
      have : x ∉ I j := fun h' => Set.disjoint_left.1 (I_disj hj) h' hx
      rw [Set.indicator_of_notMem this]
  have h0 : μ {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun j => f (φ j) x) atTop (𝓝 (G x)) := by
    have h1 : ∀ᵐ x ∂μ, ∀ n k, x ∈ I k → f n x = c n k :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => hc n k
    have h2 : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h3 : ∀ᵐ x ∂μ, x ≠ 0 := by
      rw [ae_iff]; simpa using h0
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    obtain ⟨k, hk⟩ := cover x hx2 hx3
    rw [hG k x hk]
    exact (hcoord k).congr (fun j => (hx1 (φ j) k hk).symm)
  have hmeasf : ∀ j, AEStronglyMeasurable (f (φ j)) μ := fun j => Lp.aestronglyMeasurable _
  have hGm : AEStronglyMeasurable G μ := aestronglyMeasurable_of_tendsto_ae _ hmeasf hae
  have hGn : eLpNorm G p μ ≤ 1 := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeasf G hae).trans ?_
    exact Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun j => eLp_le_one p _ (hf (φ j)).2)
  have hmem : MemLp G p μ := ⟨hGm, lt_of_le_of_lt hGn ENNReal.one_lt_top⟩
  refine ⟨hmem.toLp G, ?_, ?_, φ, hφ, ?_⟩
  · intro k
    refine ⟨a k, ?_⟩
    filter_upwards [hmem.coeFn_toLp] with x hx hxk
    rw [hx, hG k x hxk]
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hGn)
  · have : IsFiniteMeasure μ := by
      rw [isFiniteMeasure_restrict]; exact measure_Icc_lt_top.ne
    apply tendstoInMeasure_of_tendsto_ae hmeasf
    filter_upwards [hae, hmem.coeFn_toLp] with x h1 h2
    rw [h2]; exact h1
