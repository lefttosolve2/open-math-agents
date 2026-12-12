import OMAStatements.S_mo_142818
import Mathlib

/-!
On the interval `(5, 7)` the cubic `x ^ 3 - 112 * x + 400` is negative: from `(x - 5) * (7 - x) > 0` one
gets `x ^ 2 < 12 * x - 35`, hence `x ^ 3 < 109 * x - 420` and the cubic is below `-3 * x - 20 < 0`.
A square cannot be negative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 7, by norm_num, by norm_num, ?_⟩
  rintro x ⟨h5, h7⟩ ⟨s, -, hs⟩
  have h1 : 0 < (x - 5) * (7 - x) := mul_pos (sub_pos.mpr h5) (sub_pos.mpr h7)
  have h2 : 0 < x * ((x - 5) * (7 - x)) := mul_pos (by linarith) h1
  nlinarith [h1, h2, sq_nonneg s]
