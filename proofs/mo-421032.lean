import OMAStatements.S_mo_421032
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421032.main) := by
  rintro ⟨s, f, _, hf, h1, hk⟩
  have h0 := hk 0
  have hz : OMA.S_mo_421032.zipfMass s 0 = 0 := by simp [OMA.S_mo_421032.zipfMass]
  rw [hz] at h0
  have hm : AEMeasurable (fun l : ℝ => ENNReal.ofReal (Real.exp (-l) * l ^ 0 / (Nat.factorial 0)) * f l)
      (volume.restrict (Set.Ici 0)) := by
    refine AEMeasurable.mul ?_ hf
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  rw [lintegral_eq_zero_iff' hm] at h0
  have hf0 : f =ᵐ[volume.restrict (Set.Ici 0)] 0 := by
    filter_upwards [h0] with l hl
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Pi.zero_apply,
      mul_eq_zero, ENNReal.ofReal_eq_zero] at hl ⊢
    rcases hl with hl | hl
    · exact absurd hl (not_le.2 (Real.exp_pos _))
    · exact hl
  rw [lintegral_congr_ae hf0] at h1
  simp at h1
