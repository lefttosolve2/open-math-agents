import OMAStatements.S_mo_334520
import Mathlib
open MeasureTheory
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334520.main) := by
  intro h
  obtain ⟨C, δ, hC, hd, -, hb⟩ := h 1 (by norm_num) (fun _ => 1) contDiff_const ⟨1/2, by norm_num, by norm_num, by simp⟩
  let e := min (δ/2) (Real.pi/(2*C))
  have he : 0 < e := lt_min (by linarith) (div_pos Real.pi_pos (by positivity))
  have heδ : e < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have heC := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (show e ≤ Real.pi/(2*C) from min_le_right ..)
  have b := hb e ⟨he, heδ⟩
  simp only [mul_one, deriv_const, mul_zero, add_zero] at b
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable 0 _) (continuous_id.intervalIntegrable 0 _)] at b
  simp [integral_id] at b
  nlinarith [(abs_le.mp b).1, mul_pos (pow_pos he 2) (show 0 < Real.pi - C * e by linarith [Real.pi_pos])]
