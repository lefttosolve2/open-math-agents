import OMAStatements.S_mo_251511
import Mathlib

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  have hnull := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  set μ := gaussianReal 0 1 with hμ
  set t := Real.exp (x / 2) with ht
  have htpos : 0 < t := Real.exp_pos _
  have hexp : Real.exp x = t ^ 2 := by
    rw [ht, sq, ← Real.exp_add]; ring_nf
  have hiff : ∀ z : ℝ, z ≠ 0 → (Real.log (z ^ 2) ≤ x ↔ -t ≤ z ∧ z ≤ t) := by
    intro z hz
    have hz2 : 0 < z ^ 2 := by positivity
    rw [Real.log_le_iff_le_exp hz2, hexp, sq_le_sq, abs_of_pos htpos, abs_le]
  have hset : {z : ℝ | Real.log (z ^ 2) ≤ x} \ {0} = Icc (-t) t \ {0} := by
    ext z
    simp only [mem_sdiff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨h, hz⟩
      exact ⟨(hiff z hz).mp h, hz⟩
    · rintro ⟨h, hz⟩
      exact ⟨(hiff z hz).mpr h, hz⟩
  have h0 : μ {0} = 0 := measure_singleton 0
  have hA : μ.real {z : ℝ | Real.log (z ^ 2) ≤ x} = μ.real (Icc (-t) t) := by
    rw [measureReal_def, measureReal_def, ← measure_diff_null h0, hset, measure_diff_null h0]
  have hIcc : μ.real (Icc (-t) t) = μ.real (Iic t) - μ.real (Iio (-t)) := by
    have hI : Icc (-t) t = Iic t \ Iio (-t) := by
      ext z; simp [and_comm]
    rw [hI, measureReal_diff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (by linarith)))
      measurableSet_Iio]
  have hIio : ∀ a : ℝ, μ.real (Iio a) = μ.real (Iic a) := by
    intro a
    rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]
  have hsymm : μ.real (Iic (-t)) = μ.real (Ici t) := by
    have hmap : μ.map (fun x => -x) = μ := by
      rw [hμ, gaussianReal_map_neg, neg_zero]
    have hm : μ (Iic (-t)) = μ (Ici t) := by
      conv_lhs => rw [← hmap]
      rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
      congr 1
      ext z
      simp [neg_le]
    rw [measureReal_def, measureReal_def, hm]
  have hIci : μ.real (Ici t) = 1 - μ.real (Iio t) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  rw [hA, hIcc, hIio, hsymm, hIci, hIio, cdf_eq_real]
  ring