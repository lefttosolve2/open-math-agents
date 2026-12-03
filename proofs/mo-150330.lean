import OMAStatements.S_mo_150330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have h1 : 0 < t ^ 2 + 1 := by positivity
  have h2 : 0 < 2 * t ^ 2 + 3 := by positivity
  have hpos : 0 < (t^2+1)/(2*t^2+3) := div_pos h1 h2
  have hlt : (t^2+1)/(2*t^2+3) < 1 := by
    rw [div_lt_one h2]; nlinarith [sq_nonneg t]
  refine ⟨hpos, hlt, ?_⟩
  intro z hz
  rw [hz] at hpos hlt
  have a : (0:ℤ) < z := by exact_mod_cast hpos
  have b : z < 1 := by exact_mod_cast hlt
  omega
