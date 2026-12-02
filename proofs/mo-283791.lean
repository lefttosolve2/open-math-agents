import OMAStatements.S_mo_283791
import Mathlib

open MeasureTheory Set
open OMA.S_mo_283791

namespace OMA.X_mo_283791

private def half : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 (1/2) ∧ p.2 ∈ Ioo (1/2) (p.1+1/2)}

private theorem half_meas : MeasurableSet half := by
  change MeasurableSet (Prod.fst ⁻¹' Ioo 0 (1/2) ∩
    ({p : ℝ × ℝ | 1/2 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1 + 1/2}))
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const)))

private theorem ordered_iff (x y : ℝ) (hxy : x ≤ y) :
    (x, y) ∈ triangleCuts ↔ (x, y) ∈ half := by
  simp only [triangleCuts, half, mem_ofPred_eq,
    min_eq_left hxy, max_eq_right hxy, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ha, hb, hc⟩
    refine ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
    linarith
  · rintro ⟨⟨hx0, hx1⟩, hy0, hy1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      by linarith, by linarith, by linarith⟩

private theorem cuts_symm (x y : ℝ) : (x,y) ∈ triangleCuts ↔ (y,x) ∈ triangleCuts := by
  simp only [triangleCuts, mem_ofPred_eq, min_comm x y, max_comm x y]
  tauto

private theorem cuts_eq : triangleCuts = half ∪ Prod.swap ⁻¹' half := by
  ext ⟨x, y⟩
  change (x,y) ∈ triangleCuts ↔ (x,y) ∈ half ∨ (y,x) ∈ half
  rcases le_total x y with hxy | hyx
  · rw [ordered_iff x y hxy]
    have hn : (y,x) ∉ half := by
      rintro ⟨hy, hx⟩
      linarith [hy.2, hx.1]
    simp [hn]
  · rw [cuts_symm x y, ordered_iff y x hyx]
    have hn : (x,y) ∉ half := by
      rintro ⟨hx, hy⟩
      linarith [hx.2, hy.1]
    simp [hn]

private theorem half_volume : volume half = ENNReal.ofReal (1/8) := by
  change ((volume : Measure ℝ).prod volume) half = _
  rw [Measure.prod_apply half_meas]
  have hfiber (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' half) =
      (Ioo 0 (1/2 : ℝ)).indicator ENNReal.ofReal x := by
    by_cases hx : x ∈ Ioo 0 (1/2 : ℝ)
    · have heq : Prod.mk x ⁻¹' half = Ioo (1/2) (x + 1/2) := by
        ext y
        change (x ∈ Ioo 0 (1/2 : ℝ) ∧ y ∈ Ioo (1/2) (x + 1/2)) ↔ _
        simp only [hx, true_and]
      rw [heq, indicator_of_mem hx, Real.volume_Ioo]
      congr 1
      ring
    · have heq : Prod.mk x ⁻¹' half = ∅ := by
        ext y
        change (x ∈ Ioo 0 (1/2 : ℝ) ∧ y ∈ Ioo (1/2) (x + 1/2)) ↔ y ∈ (∅ : Set ℝ)
        simp only [hx, false_and, mem_empty_iff_false]
      rw [heq, indicator_of_notMem hx, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Ioo]
  have hi : IntegrableOn (fun x : ℝ => x) (Ioc 0 (1/2)) volume :=
    (continuous_id.intervalIntegrable (μ := (volume : Measure ℝ)) 0 (1/2)).1
  have hne : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioc 0 (1/2))), 0 ≤ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hx.1.le
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi hne,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1/2), integral_id]
  norm_num

end OMA.X_mo_283791

open OMA.X_mo_283791 in
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  have hdisj : Disjoint half (Prod.swap ⁻¹' half) := Set.disjoint_left.mpr (by
    rintro ⟨x,y⟩ ⟨hx, hy⟩ ⟨hy', hx'⟩
    have h₁ : x < (1/2 : ℝ) := hx.2
    have h₂ : (1/2 : ℝ) < x := hx'.1
    exact (not_lt_of_ge h₁.le) h₂)
  have hs : volume (Prod.swap ⁻¹' half) = volume half :=
    MeasurePreserving.measure_preimage
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
      half_meas.nullMeasurableSet
  rw [cuts_eq, measure_union hdisj (measurable_swap half_meas), hs, half_volume,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]
