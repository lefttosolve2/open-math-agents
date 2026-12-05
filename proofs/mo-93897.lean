import OMAStatements.S_mo_93897
import Mathlib

open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology

namespace OMA.Aux93897

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- Average of `f` over the `n`-th Folner set. -/
noncomputable def avg (μ : Measure G) (S : ℕ → Set G) (f : G → ℝ) (n : ℕ) : ℝ :=
  (∫ x in S n, f x ∂μ) / μ.real (S n)

/-- Ultrafilter limit of the averages. -/
noncomputable def mean (μ : Measure G) (S : ℕ → Set G) (f : G → ℝ) : ℝ :=
  limUnder (hyperfilter ℕ : Filter ℕ) (avg μ S f)

theorem bdd_tendsto (u : ℕ → ℝ) (C : ℝ) (h : ∀ n, |u n| ≤ C) :
    Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 (limUnder (hyperfilter ℕ : Filter ℕ) u)) := by
  apply tendsto_nhds_limUnder
  have hmem : u ⁻¹' Icc (-C) C ∈ (hyperfilter ℕ : Filter ℕ) :=
    Filter.univ_mem' (fun n => abs_le.mp (h n))
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds'
    ((hyperfilter ℕ).map u) hmem
  exact ⟨x, hx⟩

omit [Group G] [MeasurableMul G] in
theorem intOn (μ : Measure G) (A : Set G) (hA : μ A < ⊤) (f : G → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : IntegrableOn f A μ :=
  Measure.integrableOn_of_bounded hA.ne hf.aestronglyMeasurable (Eventually.of_forall hC)

omit [Group G] [MeasurableMul G] in
theorem avg_bdd (μ : Measure G) (S : ℕ → Set G)
    (hS : ∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤) (f : G → ℝ) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) : |avg μ S f n| ≤ C := by
  have hpos : 0 < μ.real (S n) := ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  have h1 : ‖∫ x in S n, f x ∂μ‖ ≤ C * μ.real (S n) :=
    norm_setIntegral_le_of_norm_le_const (hS n).2.2 (fun x _ => hC x)
  rw [Real.norm_eq_abs] at h1
  unfold avg
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact h1

theorem diff_bound (μ : Measure G) (A B : Set G) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAf : μ A < ⊤) (hBf : μ B < ⊤) (f : G → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) :
    |(∫ x in A, f x ∂μ) - ∫ x in B, f x ∂μ| ≤ C * μ.real (A ∆ B) := by
  have iA := intOn μ A hAf f hf C hC
  have iB := intOn μ B hBf f hf C hC
  have e1 := integral_inter_add_sdiff hB iA
  have e2 := integral_inter_add_sdiff hA iB
  rw [inter_comm] at e2
  have hABf : μ (A \ B) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hAf
  have hBAf : μ (B \ A) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hBf
  have b1 : ‖∫ x in A \ B, f x ∂μ‖ ≤ C * μ.real (A \ B) :=
    norm_setIntegral_le_of_norm_le_const hABf (fun x _ => hC x)
  have b2 : ‖∫ x in B \ A, f x ∂μ‖ ≤ C * μ.real (B \ A) :=
    norm_setIntegral_le_of_norm_le_const hBAf (fun x _ => hC x)
  have hu : μ.real (A ∆ B) = μ.real (A \ B) + μ.real (B \ A) := by
    rw [Set.symmDiff_def]
    exact measureReal_union disjoint_sdiff_sdiff (hB.diff hA) hABf.ne hBAf.ne
  rw [Real.norm_eq_abs] at b1 b2
  have h3 := abs_sub (∫ x in A \ B, f x ∂μ) (∫ x in B \ A, f x ∂μ)
  have h4 : (∫ x in A, f x ∂μ) - ∫ x in B, f x ∂μ
      = (∫ x in A \ B, f x ∂μ) - ∫ x in B \ A, f x ∂μ := by
    rw [← e1, ← e2]; ring
  rw [h4, hu, mul_add]
  linarith

theorem avg_shift (μ : Measure G) [μ.IsMulLeftInvariant] (A : Set G) (g : G) (f : G → ℝ) :
    ∫ x in A, f (g * x) ∂μ = ∫ y in g • A, f y ∂μ := by
  have h := (measurePreserving_mul_left μ g).setIntegral_preimage_emb
    (MeasurableEquiv.mulLeft g).measurableEmbedding f (g • A)
  have hp : (fun x => g * x) ⁻¹' (g • A) = A := by
    ext x
    simp only [mem_preimage]
    rw [← smul_eq_mul, smul_mem_smul_set_iff]
  rw [hp] at h
  exact h

end OMA.Aux93897

theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hF
  have hpos : ∀ n, 0 < μ.real (S n) :=
    fun n => ENNReal.toReal_pos (hS n).2.1.ne' (hS n).2.2.ne
  have key : ∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f →
      Filter.Tendsto (OMA.Aux93897.avg μ S f) (Filter.hyperfilter ℕ : Filter ℕ)
        (nhds (OMA.Aux93897.mean μ S f)) := by
    rintro f ⟨hfm, C, hC⟩
    exact OMA.Aux93897.bdd_tendsto _ C (OMA.Aux93897.avg_bdd μ S hS f C hC)
  have hint : ∀ f : G → ℝ, OMA.S_mo_93897.boundedMeasurable f →
      ∀ n, MeasureTheory.IntegrableOn f (S n) μ := by
    rintro f ⟨hfm, C, hC⟩ n
    exact OMA.Aux93897.intOn μ (S n) (hS n).2.2 f hfm C hC
  refine ⟨OMA.Aux93897.mean μ S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : OMA.Aux93897.avg μ S 1 = fun _ => (1 : ℝ) := by
      funext n
      simp only [OMA.Aux93897.avg, Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_one]
      exact div_self (hpos n).ne'
    show limUnder _ _ = 1
    rw [h1]
    exact Filter.Tendsto.limUnder_eq tendsto_const_nhds
  · intro f g hf hg
    have h1 : OMA.Aux93897.avg μ S (f + g)
        = fun n => OMA.Aux93897.avg μ S f n + OMA.Aux93897.avg μ S g n := by
      funext n
      simp only [OMA.Aux93897.avg, Pi.add_apply]
      rw [MeasureTheory.integral_add (hint f hf n) (hint g hg n), add_div]
    show limUnder _ _ = _
    rw [h1]
    exact Filter.Tendsto.limUnder_eq ((key f hf).add (key g hg))
  · intro c f hf
    have h1 : OMA.Aux93897.avg μ S (c • f) = fun n => c * OMA.Aux93897.avg μ S f n := by
      funext n
      simp only [OMA.Aux93897.avg, Pi.smul_apply, smul_eq_mul]
      rw [MeasureTheory.integral_const_mul, mul_div_assoc]
    show limUnder _ _ = _
    rw [h1]
    exact Filter.Tendsto.limUnder_eq ((key f hf).const_mul c)
  · intro f hf hnn
    exact ge_of_tendsto' (key f hf)
      (fun n => div_nonneg (MeasureTheory.integral_nonneg hnn) (hpos n).le)
  · intro g f hf
    have hf' : OMA.S_mo_93897.boundedMeasurable (fun x => f (g * x)) :=
      ⟨hf.1.comp (measurable_const_mul g), hf.2.imp (fun C hC x => hC _)⟩
    have h1 := (key _ hf').sub (key f hf)
    obtain ⟨hfm, C, hC⟩ := hf
    have h2 : Filter.Tendsto (fun n => OMA.Aux93897.avg μ S (fun x => f (g * x)) n
        - OMA.Aux93897.avg μ S f n) Filter.atTop (nhds 0) := by
      have hb : ∀ n, |OMA.Aux93897.avg μ S (fun x => f (g * x)) n - OMA.Aux93897.avg μ S f n|
          ≤ C * (μ.real (symmDiff (g • S n) (S n)) / μ.real (S n)) := by
        intro n
        simp only [OMA.Aux93897.avg]
        rw [OMA.Aux93897.avg_shift, ← sub_div, abs_div, abs_of_pos (hpos n), ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (hpos n).le
        exact OMA.Aux93897.diff_bound μ _ _ ((hS n).1.const_smul g) (hS n).1
          (by rw [MeasureTheory.measure_smul]; exact (hS n).2.2) (hS n).2.2 f hfm C hC
      have h0 : Filter.Tendsto
          (fun n => C * (μ.real (symmDiff (g • S n) (S n)) / μ.real (S n)))
          Filter.atTop (nhds 0) := by
        simpa using (hF g).const_mul C
      exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) h0
    have h3 := h2.mono_left Nat.hyperfilter_le_atTop
    have h4 := tendsto_nhds_unique h1 h3
    linarith
  · intro f g hf hg hfg
    have h1 : OMA.Aux93897.avg μ S f = OMA.Aux93897.avg μ S g := by
      funext n
      simp only [OMA.Aux93897.avg]
      rw [MeasureTheory.setIntegral_congr_ae (hS n).1 (hfg.mono fun x hx _ => hx)]
    show limUnder _ _ = limUnder _ _
    rw [h1]
