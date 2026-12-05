import OMAStatements.S_arxiv_1903_05527
import Mathlib

/-!
The integrand is dominated on the positive half-line by t ^ u * exp (-(1/2) * t ^ 2), since
(t + v) ^ 2 is at least t ^ 2; that Gaussian moment is integrable by Mathlib. The integrand is
strictly positive on Ioi 0, a set of infinite measure, so the integral is positive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_05527.main := by
  intro u v hu hv
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) (Set.Ioi 0) := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := u) (by linarith)
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · exact (Continuous.mul (Real.continuous_rpow_const hu.le)
        (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro t ht
      have ht' : (0 : ℝ) < t := ht
      have h1 : 0 ≤ t ^ u := Real.rpow_nonneg ht'.le u
      rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
      apply mul_le_mul_of_nonneg_left _ h1
      apply Real.exp_le_exp.mpr
      nlinarith
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun t : ℝ => t ^ u * Real.exp (-((t + v) ^ 2) / 2)) ∩ Set.Ioi 0 :=
      fun t ht => ⟨(mul_pos (Real.rpow_pos_of_pos ht u) (Real.exp_pos _)).ne', ht⟩
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) u) (Real.exp_pos _).le
