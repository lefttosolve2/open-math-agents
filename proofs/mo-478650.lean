import OMAStatements.S_mo_478650
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, hμ⟩
  have h0 := hμ 0 le_rfl
  have h1 := hμ 1 zero_le_one
  have hint : ∀ x : ℝ, 0 ≤ x → IntegrableOn
      (fun y => Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) (Ioi 0) := by
    intro x hx
    have hg : Integrable (fun y : ℝ => Real.exp (-(1/2) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine (hg.integrableOn).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ =>
        Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
      intro y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
          ≤ 1 * Real.exp (-y ^ 2 / 2) := by
            gcongr
            exact Real.exp_le_one_iff.2 (by nlinarith)
        _ = Real.exp (-(1/2) * y ^ 2) := by ring_nf
  set f := fun y : ℝ => Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) with hf
  set g := fun y : ℝ => Real.exp (-1 / 2) * (Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2))
    with hg
  have hfi : IntegrableOn f (Ioi 0) := hint 1 zero_le_one
  have hgi : IntegrableOn g (Ioi 0) := (hint 0 le_rfl).const_mul _
  have heq : ∫ y in Ioi (0:ℝ), g y = ∫ y in Ioi (0:ℝ), f y := by
    rw [hg, integral_const_mul, h0, h1]
    norm_num; ring
  have hpos : 0 < ∫ y in Ioi (0:ℝ), (g y - f y) := by
    have hlt : ∀ y : ℝ, 0 < y → f y < g y := by
      intro y hy
      simp only [hf, hg]
      simp only [← Real.exp_add]
      apply Real.exp_lt_exp.2
      nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0:ℝ) ⊆ Function.support (fun y => g y - f y) ∩ Ioi 0 := by
        intro y hy
        exact ⟨by simp only [Function.mem_support]; linarith [hlt y hy], hy⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall ?_)
      intro y hy
      simp only [Pi.zero_apply]
      linarith [hlt y hy]
    · exact hgi.sub hfi
  rw [integral_sub hgi hfi, heq, sub_self] at hpos
  exact lt_irrefl _ hpos

