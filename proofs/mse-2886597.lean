import OMAStatements.S_mse_2886597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2886597.main := by
  intro n u s t hu hs h
  have first : t / u = (2 * n ^ 2 - t) / (s - u) := by
    rw [div_eq_div_iff hu hs]
    linear_combination h
  refine ⟨first, fun hs1 a ha => ?_⟩
  have e : s - u = 1 := by rw [hs1]; ring
  rw [e, div_one] at first
  rw [← first, ha]
