import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ h n
  apply Finset.prod_eq_zero (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋)
  · rw [Finset.mem_Icc]
    have e : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
      have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n =
          α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
      rw [this, h, mul_zero]
    have h3 := Int.floor_le (α ^ (n + 3))
    have h3' := Int.lt_floor_add_one (α ^ (n + 3))
    have h2 := Int.floor_le (α ^ (n + 2))
    have h2' := Int.lt_floor_add_one (α ^ (n + 2))
    have h1 := Int.floor_le (α ^ (n + 1))
    have h1' := Int.lt_floor_add_one (α ^ (n + 1))
    have h0 := Int.floor_le (α ^ n)
    have h0' := Int.lt_floor_add_one (α ^ n)
    have lo : (-2 : ℝ) < ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    have hi : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) < 3 := by
      push_cast
      linarith
    have lo' : (-2 : ℤ) < ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
      exact_mod_cast lo
    have hi' : ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ < 3 := by
      exact_mod_cast hi
    omega
  · exact sub_self _
