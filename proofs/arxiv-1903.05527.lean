import OMAStatements.S_arxiv_1903_05527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hdom : MeasureTheory.IntegrableOn
      (fun x : ℝ => x ^ u * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := u) (by linarith)
  have hmeas : Measurable (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) := by
    fun_prop
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t ^ u * Real.exp (-((t + v) ^ 2) / 2) := by
    intro t ht
    exact mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _)
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Set.Ioi 0) := by
    refine MeasureTheory.Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (hpos t ht).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le u)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos ht0 hv, sq_nonneg v]
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Set.Ioi 0 := by
      intro t ht
      exact ⟨(hpos t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
    intro t ht
    exact (hpos t ht).le
