import OMAStatements.S_mo_103199
import Mathlib

namespace OMA.B103199

open MeasureTheory Set

theorem integral_step (a c : ℝ) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), (Iio a).indicator (fun _ => c) x) = a * c := by
  rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem step_props (a : ℝ) (ha : 0 < a) :
    IntegrableOn ((Iio a).indicator (fun _ => 1 / a)) (Ioi (0 : ℝ)) ∧
    (∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ (Iio a).indicator (fun _ => 1 / a) x) ∧
    (∫ x in Ioi (0 : ℝ), (Iio a).indicator (fun _ => 1 / a) x) = 1 := by
  have h1 : (∫ x in Ioi (0 : ℝ), (Iio a).indicator (fun _ => 1 / a) x) = 1 := by
    rw [integral_step a _ ha]
    field_simp
  refine ⟨Integrable.of_integral_ne_zero (by rw [h1]; norm_num), ?_, h1⟩
  exact Filter.Eventually.of_forall fun x =>
    Set.indicator_nonneg (fun _ _ => by positivity) x

end OMA.B103199

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_103199.main := by
  intro τ hτ
  refine ⟨⟨fun f => (f.2.1.mono_set (Ioi_subset_Ioi hτ.le)).toL1 f.val, ?_, ?_⟩, ?_⟩
  · intro f
    exact Integrable.coeFn_toL1 _
  · intro f g
    rw [L1.dist_eq_integral_dist]
    unfold OMA.S_mo_103199.partialVariation
    apply integral_congr_ae
    filter_upwards [Integrable.coeFn_toL1 (f.2.1.mono_set (Ioi_subset_Ioi hτ.le)),
      Integrable.coeFn_toL1 (g.2.1.mono_set (Ioi_subset_Ioi hτ.le))] with x h1 h2
    rw [h1, h2, Real.dist_eq]
  · have hf := OMA.B103199.step_props τ hτ
    have hg := OMA.B103199.step_props (τ / 2) (by linarith)
    refine ⟨Subtype.mk ((Iio τ).indicator (fun _ => 1 / τ)) hf,
      Subtype.mk ((Iio (τ / 2)).indicator (fun _ => 1 / (τ / 2))) hg, ?_, ?_⟩
    · intro hae
      change ((Iio τ).indicator (fun _ => 1 / τ)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        ((Iio (τ / 2)).indicator (fun _ => 1 / (τ / 2))) at hae
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioi] at hae
      have hsub : Ioo 0 (τ / 2) ⊆ {x | ¬ (Iio τ).indicator (fun _ => 1 / τ) x =
          (Iio (τ / 2)).indicator (fun _ => 1 / (τ / 2)) x} ∩ Ioi 0 := by
        intro x hx
        refine ⟨?_, hx.1⟩
        simp only [mem_setOf_eq]
        rw [Set.indicator_of_mem (show x ∈ Iio τ from by simp; linarith [hx.2]),
          Set.indicator_of_mem (show x ∈ Iio (τ / 2) from hx.2)]
        intro h
        field_simp at h
        linarith
      have := measure_mono_null hsub hae
      rw [Real.volume_Ioo] at this
      simp at this
      linarith
    · unfold OMA.S_mo_103199.partialVariation
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      change |(Iio τ).indicator (fun _ => 1 / τ) x -
        (Iio (τ / 2)).indicator (fun _ => 1 / (τ / 2)) x| = 0
      rw [Set.indicator_of_notMem (show x ∉ Iio τ by simp; exact le_of_lt hx),
        Set.indicator_of_notMem (show x ∉ Iio (τ / 2) by simp; linarith [mem_Ioi.1 hx])]
      simp
