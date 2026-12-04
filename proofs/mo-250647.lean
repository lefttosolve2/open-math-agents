import OMAStatements.S_mo_250647
import Mathlib

lemma OMA.inner_aux (x : ℝ) : ∫ y in (0:ℝ)..1, (x - y)^2 = x^2 - x + 1/3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => u^2) x]
  rw [integral_pow]
  ring

lemma OMA.outer_aux : ∫ x in (0:ℝ)..1, (x^2 - x + 1/3) = 1/6 := by
  have h1 : IntervalIntegrable (fun x : ℝ => x^2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => x)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun _ : ℝ => (1/3 : ℝ)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun _ : ℝ => (1/3 : ℝ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  simp_rw [OMA.inner_aux]
  rw [OMA.outer_aux]
  norm_num
