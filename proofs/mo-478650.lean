import OMAStatements.S_mo_478650
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Disproof of OMA.S_mo_478650.main
-/

namespace OMA.Proof_mo_478650

open MeasureTheory Set

private lemma kernel_factor (x y : ℝ) :
    Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) =
      Real.exp (-x ^ 2 / 2) * Real.exp (-x * y - y ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private lemma integrableOn_exp_neg_sq_Ioi :
    IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi 0) := by
  have h : Integrable (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq zero_lt_one
  simpa using h.integrableOn

private lemma integrableOn_exp_neg_y_sub_sq_Ioi :
    IntegrableOn (fun y : ℝ => Real.exp (-y - y ^ 2)) (Ioi 0) := by
  refine integrableOn_exp_neg_sq_Ioi.mono' ?_ ?_
  · exact (Real.continuous_exp.comp (by continuity : Continuous fun y : ℝ => -y - y ^ 2)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by linarith [mem_Ioi.1 hy])

lemma main_disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, hμ⟩
  have h0 : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) = μ := by
    have h0' := hμ 0 le_rfl
    have heq : (fun y : ℝ => Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
        (fun y : ℝ => Real.exp (-y ^ 2)) := by
      ext y
      simpa using kernel_factor 0 y
    rw [heq] at h0'
    simpa using h0'
  have h1 : ∫ y in Ioi (0 : ℝ), Real.exp (-y - y ^ 2) = μ := by
    have h1' := hμ 1 zero_le_one
    have heq : (fun y : ℝ => Real.exp (-(1 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) =
        (fun y : ℝ => Real.exp (-(1 : ℝ) ^ 2 / 2) * Real.exp (-y - y ^ 2)) := by
      ext y
      simpa [one_mul] using kernel_factor 1 y
    rw [heq, integral_const_mul] at h1'
    have hne : Real.exp (-(1 : ℝ) ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
    rw [mul_comm μ _] at h1'
    exact mul_left_cancel₀ hne h1'
  let diff : ℝ → ℝ := fun y => Real.exp (-y ^ 2) - Real.exp (-y - y ^ 2)
  have hdiff_int : IntegrableOn diff (Ioi 0) :=
    integrableOn_exp_neg_sq_Ioi.sub integrableOn_exp_neg_y_sub_sq_Ioi
  have hdiff_zero : ∫ y in Ioi (0 : ℝ), diff y = 0 := by
    change ∫ y in Ioi (0 : ℝ), (Real.exp (-y ^ 2) - Real.exp (-y - y ^ 2)) = 0
    rw [integral_sub integrableOn_exp_neg_sq_Ioi integrableOn_exp_neg_y_sub_sq_Ioi, h0, h1, sub_self]
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun y hy => lt_trans zero_lt_one hy.1
  have hnonneg : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ diff y := by
    intro y hy
    have hle : Real.exp (-y - y ^ 2) ≤ Real.exp (-y ^ 2) :=
      Real.exp_le_exp.2 (by linarith [mem_Ioi.1 hy])
    linarith [show diff y = Real.exp (-y ^ 2) - Real.exp (-y - y ^ 2) from rfl]
  have hmono_set : ∫ y in Ioc (1 : ℝ) 2, diff y ≤ ∫ y in Ioi (0 : ℝ), diff y :=
    setIntegral_mono_set hdiff_int
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnonneg)) hsub.eventuallyLE
  let c : ℝ := Real.exp (-4) * (1 - Real.exp (-1))
  have hc_pos : 0 < c := by
    have h1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    exact mul_pos (Real.exp_pos _) (sub_pos.2 h1_lt)
  have hc_le : ∀ y ∈ Ioc (1 : ℝ) 2, c ≤ diff y := by
    intro y hy
    have hy1 : 1 < y := hy.1
    have hy2 : y ≤ 2 := hy.2
    have hysq : y ^ 2 ≤ 4 := by nlinarith
    have hexp1 : Real.exp (-4) ≤ Real.exp (-y ^ 2) := Real.exp_le_exp.2 (by linarith)
    have hexp2 : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have hfac : diff y = Real.exp (-y ^ 2) * (1 - Real.exp (-y)) := by
      dsimp [diff]
      have hmul : Real.exp (-y - y ^ 2) = Real.exp (-y ^ 2) * Real.exp (-y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    rw [hfac]
    have h1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    exact mul_le_mul hexp1 (by linarith) (by linarith) (Real.exp_pos _).le
  have hconst_int : IntegrableOn (fun _ : ℝ => c) (Ioc 1 2) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hdiff_int_Ioc : IntegrableOn diff (Ioc 1 2) := hdiff_int.mono_set hsub
  have hc_int_le : ∫ _y in Ioc (1 : ℝ) 2, c ≤ ∫ y in Ioc (1 : ℝ) 2, diff y :=
    setIntegral_mono_on hconst_int hdiff_int_Ioc measurableSet_Ioc hc_le
  have hc_val : ∫ _y in Ioc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc]
    norm_num
  linarith

end OMA.Proof_mo_478650

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) :=
  OMA.Proof_mo_478650.main_disproof
