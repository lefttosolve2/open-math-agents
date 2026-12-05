import OMAStatements.S_mo_498811
import Mathlib

namespace OMAHelper
open MeasureTheory Set OMA.S_mo_498811

lemma wave_cont (N : ℕ) : Continuous (wave N) := by
  unfold wave
  fun_prop

lemma wave_mem (N : ℕ) (t : ℝ) : wave N t ∈ Ico (0 : ℝ) 1 := by
  unfold wave
  have h1 := Real.neg_one_le_cos ((2 * Real.pi * N) * t)
  have h2 := Real.cos_le_one ((2 * Real.pi * N) * t)
  constructor <;> linarith

lemma occ_eq (N : ℕ) : occupation N (Ico 0 1) = 1 := by
  unfold occupation
  rw [Measure.map_apply (wave_cont N).measurable measurableSet_Ico]
  have hpre : wave N ⁻¹' Ico 0 1 = univ := Set.eq_univ_of_forall (wave_mem N)
  rw [hpre, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

lemma int_wave (N : ℕ) (hN : 0 < N) : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (2 * Real.pi * N : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t / 2 + Real.sin ((2 * Real.pi * N) * t) / (4 * (2 * Real.pi * N)))
        (wave N t) t := by
    intro t _
    unfold wave
    have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * N) * t) (2 * Real.pi * N) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (N : ℝ))
    have h2 := h1.sin
    have h3 := h2.div_const (4 * (2 * Real.pi * N))
    have h4 := (hasDerivAt_id t).div_const 2
    have h5 : HasDerivAt
        (fun t : ℝ => t / 2 + Real.sin ((2 * Real.pi * N) * t) / (4 * (2 * Real.pi * N)))
        (1 / 2 + Real.cos (2 * Real.pi * N * t) * (2 * Real.pi * N) / (4 * (2 * Real.pi * N))) t :=
      h4.add h3
    have e : (1 / 2 + Real.cos (2 * Real.pi * N * t) / 4 : ℝ) =
        1 / 2 + Real.cos (2 * Real.pi * N * t) * (2 * Real.pi * N) / (4 * (2 * Real.pi * N)) := by
      field_simp
    rw [e]
    exact h5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((wave_cont N).intervalIntegrable 0 1)]
  have hs : Real.sin (2 * Real.pi * N) = 0 := by
    have h := Real.sin_nat_mul_pi (2 * N)
    have e : (2 * Real.pi * N : ℝ) = ((2 * N : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [e]; exact h
  simp [hs]

lemma int_occ (N : ℕ) (hN : 0 < N) : (∫ x, x ∂occupation N) = 1 / 2 := by
  unfold occupation
  have h := integral_map (wave_cont N).aemeasurable (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [h]
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact int_wave N hN

lemma time_eq (N : ℕ) (hN : 0 < N) : timeRule N = 3 / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  unfold timeRule
  have hterm : ∀ k ∈ Finset.range N, wave N ((k : ℝ) / N) = 3 / 4 := by
    intro k _
    unfold wave
    have harg : (2 * Real.pi * N) * ((k : ℝ) / N) = k * (2 * Real.pi) := by
      field_simp
    rw [harg, Real.cos_nat_mul_two_pi]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have h4 := OMAHelper.int_wave N hN
  have h3 := OMAHelper.occ_eq N
  have h6 : OMA.S_mo_498811.valueRule N = 1 / 2 := by
    unfold OMA.S_mo_498811.valueRule
    rw [h3]
    simp
  have h7 := OMAHelper.time_eq N hN
  refine ⟨OMAHelper.wave_cont N, OMAHelper.wave_mem N, h3, h4, OMAHelper.int_occ N hN,
    h6, h7, ?_, ?_⟩
  · rw [h6, h4]
    simp
  · rw [h7, h4]
    norm_num [abs_of_pos]
