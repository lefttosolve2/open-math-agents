import OMAStatements.S_mo_453833
import Mathlib

namespace OMA.Aux453833

open MeasureTheory Set OMA.S_mo_453833

theorem hobs (loc : ℝ → ℝ) (hloc : Measurable loc) :
    observations loc = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · apply Measurable.comap_le
    unfold fieldAt
    exact (measurable_id.add hloc).prodMk (measurable_id.add_const 0)
  · intro s hs
    refine ⟨Prod.snd ⁻¹' s, measurable_snd hs, ?_⟩
    ext ω
    simp [fieldAt]

theorem hmeas : Measurable eventIndicator :=
  measurable_const.indicator measurableSet_Ioo

theorem hcond (loc : ℝ → ℝ) (hloc : Measurable loc) :
    (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations loc] = eventIndicator := by
  rw [hobs loc hloc]
  exact condExp_of_stronglyMeasurable le_rfl
    (stronglyMeasurable_const.indicator measurableSet_Ioo)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo)

noncomputable def p (y ω : ℝ) : ℝ := if ω = y then 1 - eventIndicator ω else eventIndicator ω

theorem hp_meas : Measurable (Function.uncurry p) := by
  have h : MeasurableSet {q : ℝ × ℝ | q.2 = q.1} := measurableSet_eq_fun measurable_snd measurable_fst
  exact Measurable.ite h (measurable_const.sub (hmeas.comp measurable_snd))
    (hmeas.comp measurable_snd)

theorem ind_ne (ω : ℝ) : 1 - eventIndicator ω ≠ eventIndicator ω := by
  unfold eventIndicator
  by_cases hmem : ω ∈ Ioo (0 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hmem]; norm_num
  · rw [Set.indicator_of_notMem hmem]; norm_num

end OMA.Aux453833

open MeasureTheory Set OMA.S_mo_453833 OMA.Aux453833 in
theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  intro μ X
  refine ⟨?_, ?_, p, hp_meas, ?_, ?_⟩
  · intro ω
    unfold fieldAt
    exact continuous_const.add continuous_id
  · show Measurable (fun ω : ℝ => ω + 0)
    exact measurable_id.add_const 0
  · intro y
    show p y =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations (fun _ => y)]
    rw [hcond _ measurable_const]
    have h0 : (volume.restrict (Icc (0 : ℝ) 1)) {y} = 0 := measure_singleton y
    filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
    show (if ω = y then 1 - eventIndicator ω else eventIndicator ω) = eventIndicator ω
    rw [if_neg (show ¬ ω = y from hω)]
  · show ¬ (fun ω => p (X ω) ω) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      (volume.restrict (Icc (0 : ℝ) 1))[eventIndicator | observations X]
    rw [hcond X (show Measurable (fun ω : ℝ => ω + 0) from measurable_id.add_const 0)]
    intro h
    have hF : ∀ᵐ ω ∂(volume.restrict (Icc (0 : ℝ) 1)), False := by
      filter_upwards [h] with ω hω
      have h1 : p (ω + 0) ω = eventIndicator ω := hω
      have h2 : p (ω + 0) ω = 1 - eventIndicator ω := by
        unfold p
        rw [if_pos (by ring)]
      rw [h2] at h1
      exact ind_ne ω h1
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
    have h3 := congrArg (fun m : Measure ℝ => m Set.univ) hF
    simp at h3
