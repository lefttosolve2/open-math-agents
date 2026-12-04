import OMAStatements.S_mo_93897

namespace OMA.P_mo_93897

open OMA.S_mo_93897
open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology

private noncomputable def avg {G : Type*} [MeasurableSpace G] (μ : Measure G) (S : ℕ → Set G)
    (f : G → ℝ) (n : ℕ) : ℝ :=
  (μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ

private lemma avg_bounded {G : Type*} [MeasurableSpace G] (μ : Measure G) (S : ℕ → Set G)
    (hS : ∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤)
    {f : G → ℝ} (hf : boundedMeasurable f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |avg μ S f n| ≤ C := by
  rcases hf with ⟨hfm, C, hC⟩
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have hmeas := (hS n).1
  have hpos : 0 < μ.real (S n) := ENNReal.toReal_pos (ne_of_gt (hS n).2.1) (ne_of_lt (hS n).2.2)
  have hbound : ∀ x, ‖f x‖ ≤ max C 0 := fun x => le_trans (hC x) (le_max_left _ _)
  unfold avg
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hint_le : ‖∫ x in S n, f x ∂μ‖ ≤ max C 0 * μ.real (S n) := by
    have h1 := norm_setIntegral_le_of_norm_le_const (hS n).2.2 (fun x _ => hbound x)
    simpa [Measure.real, mul_comm] using h1
  rw [Real.norm_eq_abs] at hint_le
  calc (μ.real (S n))⁻¹ * |∫ x in S n, f x ∂μ|
      ≤ (μ.real (S n))⁻¹ * (max C 0 * μ.real (S n)) :=
        mul_le_mul_of_nonneg_left hint_le (le_of_lt (inv_pos.mpr hpos))
    _ = max C 0 := by field_simp [ne_of_gt hpos]

private lemma integrableOn_of_bm {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {A : Set G} (hAfin : μ A < ⊤) {f : G → ℝ} (hf : boundedMeasurable f) :
    IntegrableOn f A μ := by
  rcases hf with ⟨hfm, C, hC⟩
  have : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin⟩
  exact Integrable.of_bound hfm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma tendsto_hyperfilter_of_bdd {a : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |a n| ≤ C) :
    ∃ L : ℝ, Tendsto a (hyperfilter ℕ : Filter ℕ) (𝓝 L) := by
  have hcomp : IsCompact (Set.Icc (-C) C) := isCompact_Icc
  have hmem : Set.Icc (-C) C ∈ ((hyperfilter ℕ).map a : Filter ℝ) := by
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.Eventually.of_forall fun n => abs_le.mp (hC n)
  rcases hcomp.ultrafilter_le_nhds ((hyperfilter ℕ).map a) (Filter.le_principal_iff.mpr hmem) with ⟨L, _, hL⟩
  exact ⟨L, hL⟩

theorem solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hfolner
  let U : Ultrafilter ℕ := hyperfilter ℕ
  let mean : (G → ℝ) → ℝ := fun f => limUnder (U : Filter ℕ) (avg μ S f)
  have hconv : ∀ f : G → ℝ, boundedMeasurable f →
      Tendsto (avg μ S f) (U : Filter ℕ) (𝓝 (mean f)) := by
    intro f hf
    rcases avg_bounded μ S hS hf with ⟨C, _, hC⟩
    rcases tendsto_hyperfilter_of_bdd hC with ⟨L, hL⟩
    have hEq : mean f = L := hL.limUnder_eq
    rwa [hEq]
  refine ⟨mean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mean 1 = 1
    have hconst : avg μ S 1 = fun _ => (1 : ℝ) := by
      ext n
      unfold avg
      have hpos : 0 < μ.real (S n) := ENNReal.toReal_pos (ne_of_gt (hS n).2.1) (ne_of_lt (hS n).2.2)
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (ne_of_gt hpos)
    show limUnder (U : Filter ℕ) (avg μ S 1) = 1
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  · -- additivity
    intro f g hf hg
    have hadd : avg μ S (f + g) = fun n => avg μ S f n + avg μ S g n := by
      ext n
      unfold avg
      have h1 := integrableOn_of_bm μ (hS n).2.2 hf
      have h2 := integrableOn_of_bm μ (hS n).2.2 hg
      rw [Pi.add_def, integral_add h1 h2, mul_add]
    have hlim : Tendsto (avg μ S (f + g)) (U : Filter ℕ) (𝓝 (mean f + mean g)) := by
      rw [hadd]
      exact (hconv f hf).add (hconv g hg)
    exact hlim.limUnder_eq
  · -- scalar multiplication
    intro c f hf
    have hsmul : avg μ S (c • f) = fun n => c * avg μ S f n := by
      ext n
      unfold avg
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    have hlim : Tendsto (avg μ S (c • f)) (U : Filter ℕ) (𝓝 (c * mean f)) := by
      rw [hsmul]
      exact (hconv f hf).const_mul c
    exact hlim.limUnder_eq
  · -- positivity
    intro f hf hpos
    have hnonneg : ∀ n, 0 ≤ avg μ S f n := fun n => by
      unfold avg
      have hp : 0 < μ.real (S n) := ENNReal.toReal_pos (ne_of_gt (hS n).2.1) (ne_of_lt (hS n).2.2)
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp)) (setIntegral_nonneg (hS n).1 fun x _ => hpos x)
    exact ge_of_tendsto (hconv f hf) (Filter.Eventually.of_forall hnonneg)
  · -- left invariance
    intro g f hf
    rcases hf with ⟨hfm, C, hC⟩
    have hf_bm : boundedMeasurable f := ⟨hfm, C, hC⟩
    have hfg_bm : boundedMeasurable (fun x => f (g * x)) :=
      ⟨hfm.comp (measurable_const_mul g), C, fun x => hC (g * x)⟩
    have hdiff_zero : Tendsto (fun n => avg μ S (fun x => f (g * x)) n - avg μ S f n) atTop (𝓝 0) := by
      have hle : ∀ n, |avg μ S (fun x => f (g * x)) n - avg μ S f n| ≤
          max C 0 * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by
        intro n
        have hpos : 0 < μ.real (S n) := ENNReal.toReal_pos (ne_of_gt (hS n).2.1) (ne_of_lt (hS n).2.2)
        have hgS_meas : MeasurableSet (g • S n) := (hS n).1.const_smul g
        have hgS_fin : μ (g • S n) < ⊤ := by
          have : μ (g • S n) = μ (S n) := by
            have := measure_preimage_mul μ g⁻¹ (S n)
            have heq : (fun x => g⁻¹ * x) ⁻¹' S n = g • S n := by
              ext x
              simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
              constructor
              · intro hx; exact ⟨g⁻¹ * x, hx, by simp⟩
              · rintro ⟨y, hy, rfl⟩; simpa using hy
            rwa [heq] at this
          rw [this]
          exact (hS n).2.2
        -- Change of variables: ∫_{S n} f(g * x) = ∫_{g • S n} f(x)
        have hchg : ∫ x in S n, f (g * x) ∂μ = ∫ x in g • S n, f x ∂μ := by
          have hmp : MeasurePreserving (fun x => g * x) μ μ :=
            measurePreserving_mul_left μ g
          have hpre : (fun x => g * x) ⁻¹' (g • S n) = S n := by
            ext x
            simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
            constructor
            · rintro ⟨y, hy, hgy⟩
              have : y = x := mul_left_cancel hgy
              rwa [← this]
            · intro hx; exact ⟨x, hx, rfl⟩
          rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_mulLeft g) f (g • S n), hpre]
        unfold avg
        rw [hchg, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        -- Split ∫_{g • S n} f - ∫_{S n} f over (g • S n \ S n) and (S n \ g • S n)
        have hA : g • S n = (g • S n \ S n) ∪ (g • S n ∩ S n) := (Set.sdiff_union_inter _ _).symm
        have hB : S n = (S n \ g • S n) ∪ (g • S n ∩ S n) := by
          rw [Set.inter_comm]; exact (Set.sdiff_union_inter _ _).symm
        have hdiff_eq : (∫ x in g • S n, f x ∂μ) - (∫ x in S n, f x ∂μ) =
            (∫ x in g • S n \ S n, f x ∂μ) - (∫ x in S n \ g • S n, f x ∂μ) := by
          have h1 : ∫ x in g • S n, f x ∂μ =
              (∫ x in g • S n \ S n, f x ∂μ) + ∫ x in g • S n ∩ S n, f x ∂μ := by
            conv_lhs => rw [hA]
            exact setIntegral_union Set.disjoint_sdiff_inter (hgS_meas.inter (hS n).1)
              (integrableOn_of_bm μ (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hgS_fin) hf_bm)
              (integrableOn_of_bm μ (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hS n).2.2) hf_bm)
          have h2 : ∫ x in S n, f x ∂μ =
              (∫ x in S n \ g • S n, f x ∂μ) + ∫ x in g • S n ∩ S n, f x ∂μ := by
            conv_lhs => rw [hB]
            exact setIntegral_union (by rw [Set.inter_comm]; exact Set.disjoint_sdiff_inter)
              (hgS_meas.inter (hS n).1)
              (integrableOn_of_bm μ (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hS n).2.2) hf_bm)
              (integrableOn_of_bm μ (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hS n).2.2) hf_bm)
          linarith
        rw [hdiff_eq]
        have hfin1 : μ (g • S n \ S n) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hgS_fin
        have hfin2 : μ (S n \ g • S n) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hS n).2.2
        have hbound : ∀ x, ‖f x‖ ≤ max C 0 := fun x => le_trans (hC x) (le_max_left _ _)
        have hb1 : |∫ x in g • S n \ S n, f x ∂μ| ≤ max C 0 * μ.real (g • S n \ S n) := by
          have := norm_setIntegral_le_of_norm_le_const hfin1 (fun x _ => hbound x)
          simpa [Real.norm_eq_abs, Measure.real, mul_comm] using this
        have hb2 : |∫ x in S n \ g • S n, f x ∂μ| ≤ max C 0 * μ.real (S n \ g • S n) := by
          have := norm_setIntegral_le_of_norm_le_const hfin2 (fun x _ => hbound x)
          simpa [Real.norm_eq_abs, Measure.real, mul_comm] using this
        have hsymm : μ.real (g • S n \ S n) + μ.real (S n \ g • S n) = μ.real ((g • S n) ∆ S n) := by
          have hsymm_set : (g • S n) ∆ S n = (g • S n \ S n) ∪ (S n \ g • S n) := rfl
          rw [hsymm_set, Measure.real, Measure.real, Measure.real,
            measure_union disjoint_sdiff_sdiff ((hS n).1.diff hgS_meas),
            ENNReal.toReal_add (ne_of_lt hfin1) (ne_of_lt hfin2)]
        have htri : |(∫ x in g • S n \ S n, f x ∂μ) - (∫ x in S n \ g • S n, f x ∂μ)| ≤
            max C 0 * μ.real ((g • S n) ∆ S n) := by
          calc |(∫ x in g • S n \ S n, f x ∂μ) - (∫ x in S n \ g • S n, f x ∂μ)|
              ≤ |∫ x in g • S n \ S n, f x ∂μ| + |∫ x in S n \ g • S n, f x ∂μ| := abs_sub _ _
            _ ≤ max C 0 * μ.real (g • S n \ S n) + max C 0 * μ.real (S n \ g • S n) := add_le_add hb1 hb2
            _ = max C 0 * μ.real ((g • S n) ∆ S n) := by rw [← mul_add, hsymm]
        calc (μ.real (S n))⁻¹ * |(∫ x in g • S n \ S n, f x ∂μ) - (∫ x in S n \ g • S n, f x ∂μ)|
            ≤ (μ.real (S n))⁻¹ * (max C 0 * μ.real ((g • S n) ∆ S n)) :=
              mul_le_mul_of_nonneg_left htri (le_of_lt (inv_pos.mpr hpos))
          _ = max C 0 * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by ring
      have hrhs : Tendsto (fun n => max C 0 * (μ.real ((g • S n) ∆ S n) / μ.real (S n))) atTop (𝓝 0) := by
        simpa [mul_zero] using (hfolner g).const_mul (max C 0)
      exact squeeze_zero_norm hle hrhs
    have hdiff_U : Tendsto (fun n => avg μ S (fun x => f (g * x)) n - avg μ S f n)
        (U : Filter ℕ) (𝓝 0) :=
      hdiff_zero.mono_left (le_trans hyperfilter_le_cofinite Nat.cofinite_eq_atTop.le)
    have hsub_lim : Tendsto (fun n => avg μ S (fun x => f (g * x)) n - avg μ S f n)
        (U : Filter ℕ) (𝓝 (mean (fun x => f (g * x)) - mean f)) :=
      (hconv _ hfg_bm).sub (hconv _ hf_bm)
    have h0 : mean (fun x => f (g * x)) - mean f = 0 := tendsto_nhds_unique hsub_lim hdiff_U
    linarith
  · -- a.e. invariance
    intro f g _ _ hae
    have havg : avg μ S f = avg μ S g := by
      ext n
      unfold avg
      congr 1
      exact setIntegral_congr_ae (hS n).1 (hae.mono fun x hx _ => hx)
    show limUnder (U : Filter ℕ) (avg μ S f) = limUnder (U : Filter ℕ) (avg μ S g)
    rw [havg]

end OMA.P_mo_93897

theorem OMA.solution : type_of% @OMA.S_mo_93897.main :=
  OMA.P_mo_93897.solution
