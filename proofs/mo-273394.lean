import OMAStatements.S_mo_273394
import Mathlib

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hi
  let μ := gaussianReal 0 1
  let f (x : ℝ) := x * φ (β * x)
  let g (x : ℝ) := f x + f (-x)
  have hpres : MeasurePreserving (fun x : ℝ => -x) μ μ :=
    ⟨continuous_neg.measurable, by simp [μ, gaussianReal_map_neg]⟩
  have hfi : Integrable f μ := hi
  have hmap : Integrable f (Measure.map (fun x : ℝ => -x) μ) := by
    rw [hpres.map_eq]
    exact hfi
  have hi' : Integrable (fun x => f (-x)) μ := hmap.comp_aemeasurable hpres.measurable.aemeasurable
  have hgi : Integrable g μ := hi.add hi'
  have hpos (x : ℝ) (hx : 0 < x) : 0 < g x := by
    have h := hφ (β * x) (mul_pos hβ hx)
    have ht : g x = x * (φ (β*x) - φ (-(β*x))) := by
      dsimp [g,f]
      rw [mul_neg]
      ring
    rw [ht]
    exact mul_pos hx (sub_pos.mpr h)
  have hnonneg : 0 ≤ g := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h := hpos (-x) (neg_pos.mpr hx)
      simpa [g, add_comm] using h.le
    · simp [g, f]
    · exact (hpos x hx).le
  have hgμ : 0 < μ (Function.support g) := by
    have hvol : 0 < (volume : Measure ℝ) (Ioo 0 1) := by
      rw [Real.volume_Ioo]
      norm_num
    have hμ : 0 < μ (Ioo 0 1) := by
      by_contra! h
      have hz := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num)
        (le_antisymm h bot_le)
      exact hvol.ne' hz
    exact hμ.trans_le (measure_mono (fun x hx => (hpos x hx.1).ne'))
  have hposInt := (integral_pos_iff_support_of_nonneg hnonneg hgi).mpr hgμ
  have hflip : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ := by
    have hsm : AEStronglyMeasurable f (Measure.map (fun x : ℝ => -x) μ) := by
      rw [hpres.map_eq]
      exact hfi.aestronglyMeasurable
    have h := integral_map hpres.measurable.aemeasurable hsm
    rw [hpres.map_eq] at h
    exact h.symm
  change 0 < ∫ x, f x + f (-x) ∂μ at hposInt
  rw [integral_add hi hi', hflip] at hposInt
  exact (show 0 < ∫ x, f x ∂μ by linarith)
