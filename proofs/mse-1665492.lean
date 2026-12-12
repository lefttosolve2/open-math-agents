import OMAStatements.S_mse_1665492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1665492.main := by
  intro x y z h1 h2 h3 hs
  have ex : x * (x + 1) = x + y + z := by linear_combination h1
  have ey : y * (y + 1) = x + y + z := by linear_combination h2
  have ez : z * (z + 1) = x + y + z := by linear_combination h3
  have hx : x + 1 ≠ 0 := fun h => hs (by rw [← ex, h, mul_zero])
  have hy : y + 1 ≠ 0 := fun h => hs (by rw [← ey, h, mul_zero])
  have hz : z + 1 ≠ 0 := fun h => hs (by rw [← ez, h, mul_zero])
  have fx : 1 / (x + 1) = x / (x + y + z) := by
    rw [div_eq_div_iff hx hs]
    linear_combination (-1 : ℝ) * ex
  have fy : 1 / (y + 1) = y / (x + y + z) := by
    rw [div_eq_div_iff hy hs]
    linear_combination (-1 : ℝ) * ey
  have fz : 1 / (z + 1) = z / (x + y + z) := by
    rw [div_eq_div_iff hz hs]
    linear_combination (-1 : ℝ) * ez
  rw [fx, fy, fz, ← add_div, ← add_div, div_self hs]
