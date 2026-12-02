import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hroot n
  have key : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have h : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n =
        α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [h, hroot, mul_zero]
  have a3 := Int.floor_le (α ^ (n + 3))
  have b3 := Int.lt_floor_add_one (α ^ (n + 3))
  have a2 := Int.floor_le (α ^ (n + 2))
  have b2 := Int.lt_floor_add_one (α ^ (n + 2))
  have a1 := Int.floor_le (α ^ (n + 1))
  have b1 := Int.lt_floor_add_one (α ^ (n + 1))
  have a0 := Int.floor_le (α ^ n)
  have b0 := Int.lt_floor_add_one (α ^ n)
  have hlo : (-2 : ℝ) < ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hhi : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) < 3 := by
    push_cast
    linarith
  have hlo' : -2 < ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
    exact_mod_cast hlo
  have hhi' : ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ < 3 := by
    exact_mod_cast hhi
  apply Finset.prod_eq_zero (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp
