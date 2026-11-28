import OMAStatements.S_mo_136541

namespace OMA.S_mo_136541_proof

open MeasureTheory OMA.S_mo_136541
open scoped ENNReal NNReal

private lemma locallyHarmonic_comp_iff {S T : Type} (p : PMF S) (φ : S → T) (s : S) (f : T → ℝ) :
    locallyHarmonic p s (f ∘ φ) ↔ locallyHarmonic (p.map φ) (φ s) f := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace T := ⊤
  have hφ : Measurable φ := fun _ _ => trivial
  have hf : Measurable f := fun _ _ => trivial
  have hmap : (p.map φ).toMeasure = p.toMeasure.map φ := (p.toMeasure_map φ hφ).symm
  unfold locallyHarmonic
  rw [hmap]
  constructor
  · rintro ⟨hint, heq⟩
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mpr hint, ?_⟩
    rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable]
    exact heq
  · rintro ⟨hint, heq⟩
    refine ⟨(integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mp hint, ?_⟩
    dsimp only [Function.comp_apply]
    rw [← integral_map hφ.aemeasurable hf.aestronglyMeasurable]
    exact heq

private lemma locallyHarmonic_of_proportionalAway {T : Type} {p q : PMF T} {t : T}
    (hprop : proportionalAway p q t) (f : T → ℝ) (hf : locallyHarmonic q t f) :
    locallyHarmonic p t f := by
  let _ : MeasurableSpace T := ⊤
  rcases hprop with ⟨c, hc⟩
  rcases hf with ⟨hq_int, hq_eq⟩
  have hmeas_t : MeasurableSet ({t} : Set T) := trivial
  have hp_int_t : IntegrableOn f ({t} : Set T) p.toMeasure := by
    have hconst : IntegrableOn (fun _ : T => f t) ({t} : Set T) p.toMeasure :=
      integrableOn_const (hs := measure_ne_top p.toMeasure {t})
    exact hconst.congr_fun (fun x hx => by simp [Set.mem_singleton_iff.mp hx]) hmeas_t
  have hp_int_compl : IntegrableOn f ({t}ᶜ : Set T) p.toMeasure := by
    change Integrable f (p.toMeasure.restrict ({t}ᶜ : Set T))
    rw [hc]
    exact hq_int.integrableOn.smul_measure ENNReal.coe_ne_top
  have hp_int : Integrable f p.toMeasure := by
    rw [← integrableOn_univ, ← Set.union_compl_self ({t} : Set T)]
    exact hp_int_t.union hp_int_compl
  refine ⟨hp_int, ?_⟩
  let g : T → ℝ := fun u => f u - f t
  have hq_g : Integrable g q.toMeasure := hq_int.sub (integrable_const (f t))
  have hp_g : Integrable g p.toMeasure := hp_int.sub (integrable_const (f t))
  have hq_g_int : (∫ u, g u ∂q.toMeasure) = 0 := by
    change (∫ u, (f u - f t) ∂q.toMeasure) = 0
    rw [integral_sub hq_int (integrable_const (f t)), integral_const]
    simp [hq_eq]
  have hq_g_compl : (∫ u in ({t}ᶜ : Set T), g u ∂q.toMeasure) = 0 := by
    have hsplit := integral_add_compl hmeas_t hq_g
    have hsing : (∫ u in ({t} : Set T), g u ∂q.toMeasure) = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]
      intro x hx
      simp [g, Set.mem_singleton_iff.mp hx]
    linarith
  have hp_g_compl : (∫ u in ({t}ᶜ : Set T), g u ∂p.toMeasure) = 0 := by
    rw [hc, integral_smul_measure]
    change (c : ℝ≥0∞).toReal • (∫ u in ({t}ᶜ : Set T), g u ∂q.toMeasure) = 0
    rw [hq_g_compl, smul_zero]
  have hp_g_int : (∫ u, g u ∂p.toMeasure) = 0 := by
    have hsplit := integral_add_compl hmeas_t hp_g
    have hsing : (∫ u in ({t} : Set T), g u ∂p.toMeasure) = 0 := by
      rw [setIntegral_eq_zero_of_forall_eq_zero]
      intro x hx
      simp [g, Set.mem_singleton_iff.mp hx]
    linarith
  have hsub : (∫ u, g u ∂p.toMeasure) = (∫ u, f u ∂p.toMeasure) - f t := by
    change (∫ u, (f u - f t) ∂p.toMeasure) = _
    rw [integral_sub hp_int (integrable_const (f t)), integral_const]
    simp
  linarith

private lemma integral_singleton_indicator {T : Type} (p : PMF T) (u : T) (r : ℝ) :
    letI : MeasurableSpace T := ⊤
    (∫ x, ({u} : Set T).indicator (fun _ => r) x ∂p.toMeasure) = (p u).toReal * r := by
  let _ : MeasurableSpace T := ⊤
  rw [integral_indicator_const r (by trivial : MeasurableSet ({u} : Set T))]
  rw [smul_eq_mul, measureReal_def,
    p.toMeasure_apply_singleton u (by trivial : MeasurableSet ({u} : Set T))]

private lemma integrable_singleton_indicator {T : Type} (p : PMF T) (u : T) (r : ℝ) :
    letI : MeasurableSpace T := ⊤
    Integrable (({u} : Set T).indicator (fun _ => r)) p.toMeasure := by
  let _ : MeasurableSpace T := ⊤
  rw [integrable_indicator_iff (by trivial : MeasurableSet ({u} : Set T))]
  exact integrableOn_const (hs := measure_ne_top p.toMeasure {u})

private lemma proportionalAway_of_forall_locallyHarmonic {T : Type} {p q : PMF T} {t : T}
    (h : ∀ f : T → ℝ, locallyHarmonic q t f → locallyHarmonic p t f) :
    proportionalAway p q t := by
  let _ : MeasurableSpace T := ⊤
  have hmeasure_eq : ∀ c : ℝ≥0,
      (∀ u : T, u ≠ t → p u = (c : ℝ≥0∞) * q u) →
      p.toMeasure.restrict ({t}ᶜ : Set T) = (c : ℝ≥0∞) • q.toMeasure.restrict ({t}ᶜ : Set T) := by
    intro c hpt
    ext A _
    rw [Measure.restrict_apply (by trivial), Measure.smul_apply,
      Measure.restrict_apply (by trivial), smul_eq_mul,
      p.toMeasure_apply (by trivial), q.toMeasure_apply (by trivial),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun u => ?_)
    by_cases hu : u ∈ A ∩ ({t}ᶜ : Set T)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      exact hpt u hu.2
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
  by_cases hq0 : ∀ u : T, u ≠ t → q u = 0
  · refine ⟨0, hmeasure_eq 0 ?_⟩
    intro u hu
    rw [ENNReal.coe_zero, zero_mul]
    let f : T → ℝ := ({u} : Set T).indicator (fun _ => (1 : ℝ))
    have hft : f t = 0 := Set.indicator_of_notMem (by simp [hu.symm]) _
    have hfq : locallyHarmonic q t f := by
      refine ⟨integrable_singleton_indicator q u 1, ?_⟩
      rw [integral_singleton_indicator, hq0 u hu, hft]
      simp
    have hfp := (h f hfq).2
    rw [integral_singleton_indicator, hft, mul_one] at hfp
    exact (ENNReal.toReal_eq_zero_iff _).mp hfp |>.resolve_right (p.apply_ne_top u)
  · push Not at hq0
    rcases hq0 with ⟨u₀, hu₀t, hq₀_ne⟩
    let c : ℝ≥0 := (p u₀).toNNReal / (q u₀).toNNReal
    refine ⟨c, hmeasure_eq c ?_⟩
    intro u hut
    by_cases huu₀ : u = u₀
    · subst huu₀
      have hq₀_nn : (q u).toNNReal ≠ 0 := by
        intro hzero
        exact hq₀_ne ((ENNReal.toNNReal_eq_zero_iff _).mp hzero |>.resolve_right (q.apply_ne_top u))
      have hmul : c * (q u).toNNReal = (p u).toNNReal := div_mul_cancel₀ _ hq₀_nn
      calc p u = ((p u).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (p.apply_ne_top u)).symm
        _ = ((c * (q u).toNNReal : ℝ≥0) : ℝ≥0∞) := by rw [hmul]
        _ = (c : ℝ≥0∞) * ((q u).toNNReal : ℝ≥0∞) := ENNReal.coe_mul _ _
        _ = (c : ℝ≥0∞) * q u := by rw [ENNReal.coe_toNNReal (q.apply_ne_top u)]
    · let f : T → ℝ := fun x =>
        ({u} : Set T).indicator (fun _ => (q u₀).toReal) x +
        ({u₀} : Set T).indicator (fun _ => -(q u).toReal) x
      have hft : f t = 0 := by
        simp [f, Set.indicator_of_notMem, hut.symm, hu₀t.symm]
      have hfq : locallyHarmonic q t f := by
        refine ⟨(integrable_singleton_indicator q u _).add
          (integrable_singleton_indicator q u₀ _), ?_⟩
        rw [integral_add (integrable_singleton_indicator q u _)
          (integrable_singleton_indicator q u₀ _),
          integral_singleton_indicator, integral_singleton_indicator, hft]
        ring
      have hfp := (h f hfq).2
      rw [integral_add (integrable_singleton_indicator p u _)
        (integrable_singleton_indicator p u₀ _),
        integral_singleton_indicator, integral_singleton_indicator, hft] at hfp
      have hq₀_pos : (0 : ℝ) < (q u₀).toReal :=
        ENNReal.toReal_pos hq₀_ne (q.apply_ne_top u₀)
      have hreal : (p u).toReal = (c : ℝ) * (q u).toReal := by
        have hc_real : (c : ℝ) = (p u₀).toReal / (q u₀).toReal := by
          simp [c, ENNReal.toReal]
        rw [hc_real]
        field_simp [hq₀_pos.ne']
        linarith
      calc p u = ENNReal.ofReal (p u).toReal := (ENNReal.ofReal_toReal (p.apply_ne_top u)).symm
        _ = ENNReal.ofReal ((c : ℝ) * (q u).toReal) := by rw [hreal]
        _ = ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (q u).toReal :=
            ENNReal.ofReal_mul (NNReal.coe_nonneg c)
        _ = (c : ℝ≥0∞) * q u := by
            rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal (q.apply_ne_top u)]

end OMA.S_mo_136541_proof

theorem OMA.solution : type_of% @OMA.S_mo_136541.main := by
  intro S T P Q φ
  constructor
  · intro h s
    apply OMA.S_mo_136541_proof.proportionalAway_of_forall_locallyHarmonic
    intro f hf
    exact (OMA.S_mo_136541_proof.locallyHarmonic_comp_iff (P s) φ s f).mp (h s f hf)
  · intro h s f hf
    exact (OMA.S_mo_136541_proof.locallyHarmonic_comp_iff (P s) φ s f).mpr
      (OMA.S_mo_136541_proof.locallyHarmonic_of_proportionalAway (h s) f hf)
