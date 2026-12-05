import OMAStatements.S_mo_453833
import Mathlib

namespace OMA.S_mo_453833

open MeasureTheory Set

lemma ind_meas : Measurable eventIndicator :=
  measurable_const.indicator measurableSet_Ioo

lemma obs_ge (loc : ℝ → ℝ) : (inferInstance : MeasurableSpace ℝ) ≤ observations loc := by
  have h : Measurable[observations loc] (fun ω : ℝ => ω) := by
    have h1 : Measurable[observations loc] (fun ω => (fieldAt (loc ω) ω, fieldAt 0 ω)) :=
      comap_measurable _
    have h2 := measurable_snd.comp h1
    simpa [fieldAt, Function.comp_def] using h2
  have := measurable_iff_comap_le.mp h
  rwa [show (fun ω : ℝ => ω) = id from rfl, MeasurableSpace.comap_id] at this

lemma obs_le (loc : ℝ → ℝ) (hloc : Measurable loc) :
    observations loc ≤ (inferInstance : MeasurableSpace ℝ) := by
  apply Measurable.comap_le
  unfold fieldAt
  fun_prop

lemma condExp_obs (loc : ℝ → ℝ) (hloc : Measurable loc) :
    (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations loc] = eventIndicator := by
  have hm := obs_le loc hloc
  have : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).trim hm) := isFiniteMeasure_trim hm
  apply condExp_of_stronglyMeasurable hm
  · exact (ind_meas.mono (obs_ge loc) le_rfl).stronglyMeasurable
  · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioo

theorem sol : type_of% @main := by
  intro μ X
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · unfold fieldAt; fun_prop
  · show Measurable (fieldAt 0); unfold fieldAt; fun_prop
  refine ⟨fun y ω => if y = ω then 1 - eventIndicator ω else eventIndicator ω, ?_, ?_, ?_⟩
  · have hd : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
    exact Measurable.ite hd (measurable_const.sub (ind_meas.comp measurable_snd))
      (ind_meas.comp measurable_snd)
  · intro y
    rw [condExp_obs (fun _ => y) measurable_const]
    have h0 : μ {y} = 0 := measure_singleton y
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
    have : y ≠ ω := fun h => hω (by simp [h])
    simp [this]
  · intro h
    rw [condExp_obs X (by show Measurable (fieldAt 0); unfold fieldAt; fun_prop)] at h
    have hne : μ ≠ 0 := by
      intro h0
      have : μ (Icc (0 : ℝ) 1) = 0 := by rw [h0]; rfl
      simp [μ] at this
    have := ae_neBot.mpr hne
    obtain ⟨ω, hω⟩ := h.exists
    simp only [X, fieldAt, add_zero, if_true] at hω
    unfold eventIndicator at hω
    rw [Set.indicator_apply] at hω
    split_ifs at hω <;> norm_num at hω

end OMA.S_mo_453833

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := OMA.S_mo_453833.sol
