import FormalConjectures.Paper.RiemannHypothesisEquivalents

/-! Constant approximation, cutoff dilations and totality of interval indicators in real L². -/

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R1

open MeasureTheory Set Filter RiemannHypothesis
open scoped ENNReal Topology

/-- The constant one can be approximated by admissible fractional-part sums. -/
def H1 : Prop :=
  Lp.const 2 (volume.restrict (Ioc (0 : ℝ) 1)) (1 : ℝ) ∈ closure
    { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) }

/-- The half-open interval indicators generate the whole real Hilbert space. -/
def H2 : Prop :=
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  ∀ K : Submodule ℝ (Lp ℝ 2 μ), IsClosed (K : Set (Lp ℝ 2 μ)) →
    (∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ico 0 a,
      indicatorConstLp 2 (measurableSet_Ioc (a := b) (b := a))
        (measure_ne_top μ _) (1 : ℝ) ∈ K) → K = ⊤

lemma constant_approximation_iff : H1 ↔
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c θ : Fin n → ℝ),
      (∀ i, θ i ∈ Ioc 0 1) ∧ (∑ i, c i * θ i = 0) ∧
      ‖Lp.const 2 (volume.restrict (Ioc (0 : ℝ) 1)) (1 : ℝ) - fractScalarInvSumL2 n c θ‖ < ε := by
  unfold H1
  rw [Metric.mem_closure_iff]
  simp only [dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨n, c, θ, hθ, hc, rfl⟩, he⟩ := h ε hε
    exact ⟨n, c, θ, hθ, hc, he⟩
  · intro h ε hε
    obtain ⟨n, c, θ, hθ, hc, he⟩ := h ε hε
    exact ⟨_, ⟨n, c, θ, hθ, hc, rfl⟩, he⟩

lemma admissible_submodule :
    ∃ M : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))),
      (M : Set _) = { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) } := by
  classical
  refine ⟨{ carrier := _
            zero_mem' := ?_
            add_mem' := ?_
            smul_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨n, c, θ, hθ, hc, rfl⟩ ⟨m, d, η, hη, hd, rfl⟩
    refine ⟨n + m, Fin.append c d, Fin.append θ η, ?_, ?_, ?_⟩
    · exact Fin.addCases (by simpa using hθ) (by simpa using hη)
    · simp [Fin.sum_univ_add, hc, hd]
    · simp [fractScalarInvSumL2, Fin.sum_univ_add]
  · exact ⟨0, Fin.elim0, Fin.elim0, (fun i ↦ i.elim0), by simp, by simp [fractScalarInvSumL2]⟩
  · rintro r _ ⟨n, c, θ, hθ, hc, rfl⟩
    exact ⟨n, fun i ↦ r * c i, θ, hθ,
      by simp [mul_assoc, ← Finset.mul_sum, hc],
      by simp [fractScalarInvSumL2, Finset.smul_sum, mul_smul]⟩

lemma sum_representative (n : ℕ) (c θ : Fin n → ℝ) :
    ⇑(fractScalarInvSumL2 n c θ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ ∑ i, c i * fractScalarInv (θ i) x := by
  have term (i : Fin n) :
      ⇑(c i • (fractScalarInv_memLp2 (θ i)).toLp _) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun x ↦ c i * fractScalarInv (θ i) x := by
    filter_upwards [Lp.coeFn_smul (c i) ((fractScalarInv_memLp2 (θ i)).toLp _),
      (fractScalarInv_memLp2 (θ i)).coeFn_toLp] with x hs ht
    exact hs.trans (congrArg (c i * ·) ht)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i ↦ c i • (fractScalarInv_memLp2 (θ i)).toLp _), ae_all_iff.2 term] with x hs ht
  exact hs.trans (Finset.sum_congr rfl fun i _ ↦ ht i)

/-- Beyond the cutoff, every fractional part is linear and the weighted sum vanishes. -/
lemma scaled_sum_indicator (n : ℕ) (c θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Ioc 0 1)
    (hc : ∑ i, c i * θ i = 0) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    (∑ i, c i * fractScalarInv (a * θ i) x) =
      (Ioc 0 a).indicator (fun y ↦ ∑ i, c i * fractScalarInv (θ i) (y / a)) x := by
  by_cases hxa : x ≤ a
  · rw [indicator_of_mem (show x ∈ Ioc 0 a from ⟨hx, hxa⟩)]
    apply Finset.sum_congr rfl
    intro i _
    simp [fractScalarInv, div_div_eq_mul_div, mul_comm]
  · rw [indicator_of_notMem (fun h ↦ hxa h.2)]
    have hf (i : Fin n) : fractScalarInv (a * θ i) x = a * θ i / x := by
      apply Int.fract_eq_self.mpr
      exact ⟨(div_pos (mul_pos ha (hθ i).1) hx).le,
        (div_lt_one hx).2 ((mul_le_of_le_one_right ha.le (hθ i).2).trans_lt (lt_of_not_ge hxa))⟩
    calc
      _ = ∑ i, (a / x) * (c i * θ i) := Finset.sum_congr rfl fun i _ ↦ by rw [hf]; ring
      _ = 0 := by rw [← Finset.mul_sum, hc, mul_zero]

/-- Dividing the argument by a sends the restricted interval measure to a times
the unit interval measure. This also transports null sets for representatives. -/
lemma dilation_measure {a : ℝ} (ha : a ∈ Ioc 0 1) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    MeasurePreserving (fun x : ℝ ↦ x / a) (μ.restrict (Ioc 0 a)) (ENNReal.ofReal a • μ) := by
  dsimp only
  have hpre : (fun x : ℝ ↦ x / a) ⁻¹' Ioc 0 1 = Ioc 0 a := by
    ext x
    simp [mem_Ioc, div_pos_iff_of_pos_right ha.1, div_le_iff₀ ha.1]
  have hmap : Measure.map (fun x : ℝ ↦ x / a) volume = ENNReal.ofReal a • volume := by
    simpa only [div_eq_mul_inv, inv_inv, abs_of_pos ha.1] using
      Real.map_volume_mul_right (inv_ne_zero ha.1.ne')
  have hm : Measurable (fun x : ℝ ↦ x / a) := measurable_id.div_const a
  refine ⟨hm, ?_⟩
  rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ha.2),
    ← hpre, ← Measure.restrict_map hm (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)),
    hmap, Measure.restrict_smul]

/-- The cutoff dilation acts on equivalence classes and scales every distance exactly. -/
lemma cutoff_dilation {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hm : MeasurePreserving (fun x : ℝ ↦ x / a) (μ.restrict (Ioc 0 a)) (ENNReal.ofReal a • μ)) :
    ∃ D : Lp ℝ 2 μ → Lp ℝ 2 μ,
      (∀ f g, dist (D f) (D g) = Real.sqrt a * dist f g) ∧
      ∀ (f : Lp ℝ 2 μ) (F : ℝ → ℝ), ⇑f =ᵐ[μ] F →
        ⇑(D f) =ᵐ[μ] (Ioc 0 a).indicator (fun x ↦ F (x / a)) := by
  let T (F : ℝ → ℝ) := (Ioc 0 a).indicator (fun x ↦ F (x / a))
  have hmT (f : Lp ℝ 2 μ) : MemLp (T f) 2 μ :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).2
      (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hm)
  let D (f : Lp ℝ 2 μ) := (hmT f).toLp (T f)
  have hrep (f : Lp ℝ 2 μ) : ⇑(D f) =ᵐ[μ] T f := (hmT f).coeFn_toLp
  refine ⟨D, ?_, ?_⟩
  · intro f g
    have hsub : ⇑(D f) - ⇑(D g) =ᵐ[μ] T (⇑f - ⇑g) := by
      apply ((hrep f).sub (hrep g)).trans
      filter_upwards with x
      by_cases hx : x ∈ Ioc 0 a <;> simp [T, hx]
    have hfg := ((Lp.memLp f).sub (Lp.memLp g)).smul_measure (c := ENNReal.ofReal a)
      ENNReal.ofReal_ne_top
    rw [Lp.dist_def, Lp.dist_def, eLpNorm_congr_ae hsub,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc]
    change (eLpNorm ((⇑f - ⇑g) ∘ fun x ↦ x / a) 2 _).toReal = _
    rw [eLpNorm_comp_measurePreserving hfg.1 hm, eLpNorm_smul_measure_of_ne_top (by norm_num)]
    simp [smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal ha.le, Real.sqrt_eq_rpow, one_div]
  · intro f F hf
    apply (hrep f).trans
    apply (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).1
    apply hm.quasiMeasurePreserving.ae_eq_comp
    exact Measure.ae_smul_measure hf _

/-- Cutoff dilation preserves both the admissible sums and their closure. -/
lemma admissible_dilation {a : ℝ} (ha : a ∈ Ioc 0 1) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    let S := { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) }
    ∃ D : Lp ℝ 2 μ → Lp ℝ 2 μ,
      (∀ f g, dist (D f) (D g) = Real.sqrt a * dist f g) ∧
      D (Lp.const 2 μ 1) = indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := a))
        (measure_ne_top μ _) (1 : ℝ) ∧
      (∀ (n : ℕ) (c θ : Fin n → ℝ), (∀ i, θ i ∈ Ioc 0 1) → (∑ i, c i * θ i = 0) →
        D (fractScalarInvSumL2 n c θ) = fractScalarInvSumL2 n c (fun i ↦ a * θ i)) ∧
      MapsTo D S S ∧ MapsTo D (closure S) (closure S) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let S := { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) }
  obtain ⟨D, hdist, hrep⟩ := cutoff_dilation ha.1 (dilation_measure ha)
  have hsum (n : ℕ) (c θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Ioc 0 1) (hc : ∑ i, c i * θ i = 0) :
      D (fractScalarInvSumL2 n c θ) = fractScalarInvSumL2 n c (fun i ↦ a * θ i) := by
    apply Lp.ext
    refine (hrep _ _ (sum_representative n c θ)).trans (EventuallyEq.trans ?_
      (sum_representative n c _).symm)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with x hx
    exact (scaled_sum_indicator n c θ hθ hc ha.1 hx.1).symm
  have hmaps : MapsTo D S S := by
    rintro _ ⟨n, c, θ, hθ, hc, rfl⟩
    refine ⟨n, c, fun i ↦ a * θ i, fun i ↦ ⟨mul_pos ha.1 (hθ i).1,
      (mul_le_of_le_one_right ha.1.le (hθ i).2).trans ha.2⟩, ?_, (hsum n c θ hθ hc).symm⟩
    simpa [mul_left_comm, ← Finset.mul_sum] using congrArg (a * ·) hc
  have hcont : Continuous D :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt a, Real.sqrt_nonneg a⟩)
      fun f g ↦ (hdist f g).le).continuous
  refine ⟨D, hdist, ?_, hsum, hmaps, hmaps.closure hcont⟩
  apply Lp.ext
  exact (hrep _ _ (Lp.coeFn_const 2 μ (1 : ℝ))).trans indicatorConstLp_coeFn.symm

/-- The scaled sum approximates the interval with exactly the rescaled error. -/
lemma interval_approximation_error {a : ℝ} (ha : a ∈ Ioc 0 1)
    (n : ℕ) (c θ : Fin n → ℝ) (hθ : ∀ i, θ i ∈ Ioc 0 1) (hc : ∑ i, c i * θ i = 0) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    ‖indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := a))
        (measure_ne_top μ _) (1 : ℝ) - fractScalarInvSumL2 n c (fun i ↦ a * θ i)‖ =
      Real.sqrt a * ‖Lp.const 2 μ 1 - fractScalarInvSumL2 n c θ‖ := by
  obtain ⟨D, hdist, hone, hsum, _, _⟩ := admissible_dilation ha
  simpa only [hone, hsum n c θ hθ hc, dist_eq_norm] using
    hdist (Lp.const 2 _ 1) (fractScalarInvSumL2 n c θ)

lemma initial_interval_in_closure (h : H1) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := a))
      (measure_ne_top μ _) (1 : ℝ) ∈ closure
      { fractScalarInvSumL2 n c θ | (n) (c) (θ)
        (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) } := by
  obtain ⟨D, _, hone, _, _, hclosure⟩ := admissible_dilation ha
  have hm := hclosure (x := Lp.const 2 _ 1) h
  rwa [hone] at hm

/-- A vector orthogonal to the initial intervals integrates to zero on every
Borel set, since the lower rays form a generating intersection system. -/
lemma interval_indicators_total : H2 := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  intro K hK hI
  let : CompleteSpace K := hK.isComplete.completeSpace_coe
  have hzero (f : Lp ℝ 2 μ) (hf : f ∈ Kᗮ) (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ x in s, f x ∂μ = 0 := by
    have hint : Integrable (⇑f) μ := (Lp.memLp f).integrable (by norm_num)
    have hseg (a : ℝ) (ha : a ∈ Ioc 0 1) : ∫ x in Ioc 0 a, f x ∂μ = 0 := by
      rw [← L2.inner_indicatorConstLp_one measurableSet_Ioc (measure_ne_top μ _) f]
      exact (K.mem_orthogonal f).1 hf _ (hI a ha 0 ⟨le_rfl, ha.1⟩)
    have hsupp : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hone : ∫ x, f x ∂μ = 0 := by
      simpa [μ, Measure.restrict_restrict_of_subset (Subset.rfl : Ioc (0 : ℝ) 1 ⊆ Ioc 0 1)] using
        hseg 1 ⟨zero_lt_one, le_rfl⟩
    have hray (a : ℝ) : ∫ x in Iic a, f x ∂μ = 0 := by
      by_cases ha : 0 < a
      · have heq : Iic a =ᵐ[μ] Ioc 0 (min a 1) := by
          filter_upwards [hsupp] with x hx
          apply propext
          change x ≤ a ↔ 0 < x ∧ x ≤ min a 1
          simp [hx.1, hx.2]
        rw [setIntegral_congr_set heq]
        exact hseg _ ⟨lt_min ha zero_lt_one, min_le_right _ _⟩
      · have heq : Iic a =ᵐ[μ] (∅ : Set ℝ) := by
          filter_upwards [hsupp] with x hx
          apply propext
          change x ≤ a ↔ False
          exact iff_false_intro (not_le.mpr ((le_of_not_gt ha).trans_lt hx.1))
        rw [setIntegral_congr_set heq, setIntegral_empty]
    refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ ∫ x in s, f x ∂μ = 0)
      (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨a, rfl⟩
      exact hray a
    · intro t ht ih
      rw [setIntegral_compl ht hint, hone, ih, sub_zero]
    · intro t hd ht ih
      rw [integral_iUnion ht hd hint.integrableOn]
      simp [ih]
  -- The double orthogonal therefore contains every measurable indicator. Simple functions
  -- are dense, so these indicators and closure under addition suffice for all of L².
  apply top_unique
  intro g _
  refine Lp.induction (by norm_num) (fun v ↦ v ∈ K) ?_
    (fun _ _ _ _ _ hu hv ↦ K.add_mem hu hv) hK g
  intro c s hs hμs
  change indicatorConstLp 2 hs hμs.ne c ∈ K
  rw [← K.orthogonal_orthogonal]
  apply (Kᗮ.mem_orthogonal' _).2
  intro f hf
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, hzero f hf s hs, inner_zero_right]

lemma density_from_intervals (h : H1) (hsteps : H2) :
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) } := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let χ (b a : ℝ) := indicatorConstLp 2 (measurableSet_Ioc (a := b) (b := a))
    (measure_ne_top μ _) (1 : ℝ)
  obtain ⟨M, hM⟩ := admissible_submodule
  have hinit (a : ℝ) (ha : a ∈ Ioc 0 1) : χ 0 a ∈ M.topologicalClosure := by
    change χ 0 a ∈ closure (M : Set _)
    rw [hM]
    exact initial_interval_in_closure h ha
  have htop := hsteps M.topologicalClosure M.isClosed_topologicalClosure (by
    intro a ha b hb
    rcases hb.1.eq_or_lt with hzero | hpos
    · subst b
      exact hinit a ha
    have hu := indicatorConstLp_disjoint_union (p := 2)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := b)) (measurableSet_Ioc (a := b) (b := a))
      (measure_ne_top μ _) (measure_ne_top μ _) (Ioc_disjoint_Ioc_of_le le_rfl) (1 : ℝ)
    have hsplit : χ 0 a = χ 0 b + χ b a := by
      simpa only [Ioc_union_Ioc_eq_Ioc hb.1 hb.2.le] using hu
    have hdiff : χ b a = χ 0 a - χ 0 b := by rw [hsplit, add_sub_cancel_left]
    change χ b a ∈ M.topologicalClosure
    rw [hdiff]
    exact M.topologicalClosure.sub_mem (hinit a ha) (hinit b ⟨hpos, hb.2.le.trans ha.2⟩))
  rw [← hM, dense_iff_closure_eq, ← M.topologicalClosure_coe, htop, Submodule.top_coe]

/-- Density is equivalent to approximating just one vector. -/
lemma density_iff_constant :
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (_hθ : ∀ i, θ i ∈ Ioc 0 1) (_h : ∑ i, c i * θ i = 0) } ↔ H1 :=
  ⟨fun h ↦ h _, fun h ↦ density_from_intervals h interval_indicators_total⟩

theorem main : H1 → H2 → type_of% @RiemannHypothesis.beurling_nyman_criterion_rhs := by
  exact density_from_intervals

end OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R1
