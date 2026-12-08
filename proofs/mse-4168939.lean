import OMAStatements.S_mse_4168939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4168939.main := by
  intro f hf
  have h1 : ∀ x, f (1 - x) = 1 - f x := by
    intro x
    rw [hf, hf]
    ring
  have hsym : ∀ x, f (f (1 - x)) = 1 - f (f x) := by
    intro x
    rw [h1, h1]
  have hc : Continuous f := by
    have hfe : f = fun x => x ^ 3 / 3 - x ^ 2 / 2 + x + 1 / 12 := funext hf
    rw [hfe]
    fun_prop
  have hcc : Continuous (fun x => f (f x)) := by fun_prop
  have hcc' : Continuous (fun x => f (f (1 - x))) := by fun_prop
  have hI : IntervalIntegrable (fun x => f (f x)) MeasureTheory.volume (1 / 7 : ℝ) (6 / 7) :=
    hcc.intervalIntegrable _ _
  have hI' : IntervalIntegrable (fun x => f (f (1 - x))) MeasureTheory.volume (1 / 7 : ℝ) (6 / 7) :=
    hcc'.intervalIntegrable _ _
  have hrefl : ∫ x in (1 / 7 : ℝ)..(6 / 7), f (f (1 - x)) = ∫ x in (1 / 7 : ℝ)..(6 / 7), f (f x) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => f (f x)) (1 : ℝ)]
    norm_num
  have hsum : ∫ x in (1 / 7 : ℝ)..(6 / 7), (f (f x) + f (f (1 - x))) = 5 / 7 := by
    have hfun : (fun x => f (f x) + f (f (1 - x))) = fun _ => (1 : ℝ) := by
      funext x
      rw [hsym]
      ring
    rw [hfun, intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_add hI hI', hrefl] at hsum
  linarith
