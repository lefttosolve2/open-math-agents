import OMAStatements.S_mo_453833
import Mathlib

open MeasureTheory Set OMA.S_mo_453833

lemma h453_obs_le (loc : ℝ → ℝ) (hloc : Measurable loc) :
    observations loc ≤ (inferInstance : MeasurableSpace ℝ) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hm : Measurable (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) := by
    unfold fieldAt
    exact (measurable_id.add hloc).prodMk (measurable_id.add measurable_const)
  exact hm ht

lemma h453_ind_meas (loc : ℝ → ℝ) :
    Measurable[observations loc] eventIndicator := by
  have hg : Measurable[observations loc]
      (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) := comap_measurable _
  have he : eventIndicator =
      (fun q : ℝ × ℝ => eventIndicator q.2) ∘
        (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) := by
    funext ω
    simp [fieldAt]
  rw [he]
  have hi : Measurable eventIndicator :=
    measurable_const.indicator measurableSet_Ioo
  exact (hi.comp measurable_snd).comp hg

lemma h453_condexp (loc : ℝ → ℝ) (hloc : Measurable loc) :
    (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations loc] = eventIndicator := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hle := h453_obs_le loc hloc
  have : SigmaFinite ((volume.restrict (Icc (0 : ℝ) 1)).trim hle) := inferInstance
  apply condExp_of_stronglyMeasurable hle
  · exact (h453_ind_meas loc).stronglyMeasurable
  · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioo

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  intro μ X
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · unfold fieldAt
    exact continuous_const.add continuous_id
  · unfold X fieldAt
    exact measurable_id.add measurable_const
  refine ⟨fun y ω => if ω = y then 0 else eventIndicator ω, ?_, ?_, ?_⟩
  · have hi : Measurable eventIndicator :=
      measurable_const.indicator measurableSet_Ioo
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
      measurable_const (hi.comp measurable_snd)
  · intro y
    rw [h453_condexp (fun _ => y) measurable_const]
    have hne : ∀ᵐ ω ∂μ, ω ≠ y := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
      exact measure_singleton y
    filter_upwards [hne] with ω hω
    simp [hω]
  · have hX : Measurable X := by
      unfold X fieldAt
      exact measurable_id.add measurable_const
    rw [h453_condexp X hX]
    intro h
    have h0 : ∀ ω, (fun ω => (fun y ω => if ω = y then (0 : ℝ) else eventIndicator ω) (X ω) ω) ω
        = 0 := by
      intro ω
      simp [X, fieldAt]
    simp only [h0] at h
    rw [Filter.EventuallyEq, ae_iff] at h
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ {a | ¬ (0 : ℝ) = eventIndicator a} := by
      intro a ha
      show ¬ (0 : ℝ) = (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => 1) a
      rw [indicator_of_mem ha]
      norm_num
    have hpos : 0 < μ (Ioo (0 : ℝ) (1 / 2)) := by
      unfold μ
      rw [Measure.restrict_apply measurableSet_Ioo]
      have : Ioo (0 : ℝ) (1 / 2) ∩ Icc 0 1 = Ioo 0 (1 / 2) := by
        ext a
        simp only [mem_inter_iff, mem_Ioo, mem_Icc]
        constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, h.1.le, by linarith [h.2]⟩
      rw [this, Real.volume_Ioo]
      simp
    exact (ne_of_gt (lt_of_lt_of_le hpos (measure_mono hsub))) h
