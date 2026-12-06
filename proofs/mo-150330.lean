import OMAStatements.S_mo_150330
import Mathlib

/-!
Numerator and denominator are positive and the numerator is smaller, so the
quotient lies strictly between 0 and 1; an integer cannot lie there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hp : 0 < t ^ 2 + 1 := by positivity
  have hq : 0 < 2 * t ^ 2 + 3 := by positivity
  have h0 : 0 < (t ^ 2 + 1) / (2 * t ^ 2 + 3) := div_pos hp hq
  have h1 : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 := by
    rw [div_lt_one hq]
    linarith [sq_nonneg t]
  refine ⟨h0, h1, fun z hz => ?_⟩
  rw [hz] at h0 h1
  have a : (0 : ℤ) < z := by exact_mod_cast h0
  have b : z < 1 := by exact_mod_cast h1
  omega
