import OMAStatements.S_mo_93897
import Mathlib

namespace OMA.X_mo_93897
open OMA.S_mo_93897
open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology


variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)

noncomputable def avg (S : Set G) (f : G → ℝ) : ℝ := (∫ x in S, f x ∂μ) / μ.real S

theorem intOn {S : Set G} (hS : μ S < ⊤) {f : G → ℝ} (hf : boundedMeasurable f) :
    IntegrableOn f S μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact IntegrableOn.of_bound hS hm.aestronglyMeasurable C (Eventually.of_forall hC)

theorem avg_bound {S : Set G} (hS : μ S < ⊤) {f : G → ℝ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    |avg μ S f| ≤ C := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 1)
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S) (f := f) hS (fun x _ => hC x)
  rw [avg, abs_div, abs_of_nonneg (measureReal_nonneg)]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := S)) with h | h
  · rw [← h, div_zero]; exact hC0
  · rw [div_le_iff₀ h]; rw [Real.norm_eq_abs] at h1; exact h1

noncomputable def mean (S : ℕ → Set G) (f : G → ℝ) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (fun n => avg μ (S n) f)

theorem tendsto_mean {S : ℕ → Set G} (hS : ∀ n, μ (S n) < ⊤) {f : G → ℝ} (hf : boundedMeasurable f) :
    Tendsto (fun n => avg μ (S n) f) (hyperfilter ℕ : Filter ℕ) (𝓝 (mean μ S f)) := by
  obtain ⟨_, C, hC⟩ := hf
  have hK : IsCompact (Icc (-C) C) := isCompact_Icc
  obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map (fun n => avg μ (S n) f)) (by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.Eventually.of_forall (fun n => abs_le.1 (avg_bound μ (hS n) hC))))
  have ht : Tendsto (fun n => avg μ (S n) f) (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
    rw [Ultrafilter.coe_map] at hx; exact hx
  rw [mean, ht.limUnder_eq]; exact ht

theorem lim_eq {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 a)) :
    limUnder (hyperfilter ℕ : Filter ℕ) u = a := h.limUnder_eq

theorem smul_set_eq (g : G) (S : Set G) : g • S = (fun x => g⁻¹ * x) ⁻¹' S := by
  ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]

theorem diff_bound [μ.IsMulLeftInvariant] {S : Set G} (hSm : MeasurableSet S) (hS : μ S < ⊤)
    {f : G → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (g : G) :
    |(∫ x in S, f (g * x) ∂μ) - ∫ x in S, f x ∂μ| ≤ C * μ.real ((g • S) ∆ S) := by
  have hgm : MeasurableSet (g • S) := by
    rw [smul_set_eq]; exact (measurable_const_mul g⁻¹) hSm
  have hgS : μ (g • S) = μ S := by
    rw [smul_set_eq]; exact (measurePreserving_mul_left μ g⁻¹).measure_preimage hSm.nullMeasurableSet
  have e1 : ∫ x in S, f (g * x) ∂μ = ∫ x, (g • S).indicator f x ∂μ := by
    rw [← integral_indicator hSm]
    have : S.indicator (fun x => f (g * x)) = fun x => (g • S).indicator f (g * x) := by
      ext x
      have hmem : (g * x ∈ g • S) ↔ x ∈ S := Set.smul_mem_smul_set_iff
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.1 h))]
    rw [this]
    exact (measurePreserving_mul_left μ g).integral_comp
      (MeasurableEquiv.mulLeft g).measurableEmbedding _
  rw [e1, ← integral_indicator hSm]
  have i1 : Integrable ((g • S).indicator f) μ :=
    (integrable_indicator_iff hgm).2 (intOn μ (hgS ▸ hS) ⟨hf, C, hC⟩)
  have i2 : Integrable (S.indicator f) μ :=
    (integrable_indicator_iff hSm).2 (intOn μ hS ⟨hf, C, hC⟩)
  rw [← integral_sub i1 i2]
  have hsd : MeasurableSet ((g • S) ∆ S) := hgm.symmDiff hSm
  have hfin : μ ((g • S) ∆ S) < ⊤ := by
    calc μ ((g • S) ∆ S) ≤ μ (g • S ∪ S) := measure_mono symmDiff_subset_union
      _ ≤ μ (g • S) + μ S := measure_union_le _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hgS ▸ hS, hS⟩
  have i3 : Integrable (((g • S) ∆ S).indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hsd).2 (integrableOn_const hfin.ne)
  have hC' : ∀ x, |f x| ≤ C := fun x => by simpa using hC x
  have h := norm_integral_le_of_norm_le i3 (Eventually.of_forall (fun x => by
    show ‖(g • S).indicator f x - S.indicator f x‖ ≤ ((g • S) ∆ S).indicator (fun _ => C) x
    by_cases h1 : x ∈ g • S <;> by_cases h2 : x ∈ S <;>
      simp [Set.indicator_apply, h1, h2, Set.mem_symmDiff, hC' x]))
  rw [integral_indicator_const _ hsd, smul_eq_mul, Real.norm_eq_abs] at h
  linarith

end OMA.X_mo_93897

open Filter Set MeasureTheory OMA.S_mo_93897 in
open scoped Pointwise symmDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hF
  have hfin : ∀ n, μ (S n) < ⊤ := fun n => (hS n).2.2
  have hpos : ∀ n, 0 < μ.real (S n) := fun n =>
    ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  refine ⟨OMA.X_mo_93897.mean μ S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun n => OMA.X_mo_93897.avg μ (S n) 1) = fun _ => 1 := by
      funext n
      rw [OMA.X_mo_93897.avg]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact div_self (hpos n).ne'
    rw [OMA.X_mo_93897.mean, this]; exact OMA.X_mo_93897.lim_eq tendsto_const_nhds
  · intro f g hf hg
    have : (fun n => OMA.X_mo_93897.avg μ (S n) (f + g)) = fun n => OMA.X_mo_93897.avg μ (S n) f + OMA.X_mo_93897.avg μ (S n) g := by
      funext n
      simp only [OMA.X_mo_93897.avg, Pi.add_apply]
      rw [integral_add (OMA.X_mo_93897.intOn μ (hfin n) hf) (OMA.X_mo_93897.intOn μ (hfin n) hg), add_div]
    rw [OMA.X_mo_93897.mean, this]
    exact OMA.X_mo_93897.lim_eq ((OMA.X_mo_93897.tendsto_mean μ hfin hf).add (OMA.X_mo_93897.tendsto_mean μ hfin hg))
  · intro c f hf
    have : (fun n => OMA.X_mo_93897.avg μ (S n) (c • f)) = fun n => c * OMA.X_mo_93897.avg μ (S n) f := by
      funext n
      simp only [OMA.X_mo_93897.avg, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, mul_div_assoc]
    rw [OMA.X_mo_93897.mean, this]
    exact OMA.X_mo_93897.lim_eq ((OMA.X_mo_93897.tendsto_mean μ hfin hf).const_mul c)
  · intro f hf h0
    exact ge_of_tendsto (OMA.X_mo_93897.tendsto_mean μ hfin hf) (Eventually.of_forall fun n =>
      div_nonneg (setIntegral_nonneg (hS n).1 (fun x _ => h0 x)) measureReal_nonneg)
  · intro g f hf
    obtain ⟨hm, C, hC⟩ := hf
    have hd : Tendsto (fun n => OMA.X_mo_93897.avg μ (S n) (fun x => f (g * x)) - OMA.X_mo_93897.avg μ (S n) f)
        (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
      apply Tendsto.mono_left _ (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
      have hr := (hF g).const_mul C
      rw [mul_zero] at hr
      refine squeeze_zero_norm (fun n => ?_) hr
      rw [Real.norm_eq_abs, OMA.X_mo_93897.avg, OMA.X_mo_93897.avg, ← sub_div, abs_div, abs_of_pos (hpos n), mul_div_assoc']
      exact div_le_div_of_nonneg_right (OMA.X_mo_93897.diff_bound μ (hS n).1 (hfin n) hm hC g) (hpos n).le
    have := (OMA.X_mo_93897.tendsto_mean μ hfin ⟨hm, C, hC⟩).add hd
    simp only [add_sub_cancel, add_zero] at this
    exact OMA.X_mo_93897.lim_eq this
  · intro f g _ _ hfg
    have : (fun n => OMA.X_mo_93897.avg μ (S n) f) = fun n => OMA.X_mo_93897.avg μ (S n) g := by
      funext n
      simp only [OMA.X_mo_93897.avg]
      rw [integral_congr_ae (ae_restrict_of_ae hfg)]
    rw [OMA.X_mo_93897.mean, OMA.X_mo_93897.mean, this]
