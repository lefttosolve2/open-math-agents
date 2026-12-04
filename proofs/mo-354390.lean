import OMAStatements.S_mo_354390
import Mathlib

open OMA.S_mo_354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  let b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have hrec : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    calc α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
      _ = 0 := by rw [hα, mul_zero]
  have hb_real : (b : ℝ) =
      (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) + (⌊α ^ (n + 1)⌋ : ℝ) - (⌊α ^ n⌋ : ℝ) := by
    push_cast [b]
    ring
  have hgt : (-2 : ℝ) < (b : ℝ) := by
    linarith [Int.sub_one_lt_floor (α ^ (n + 3)), Int.floor_le (α ^ (n + 2)),
      Int.sub_one_lt_floor (α ^ (n + 1)), Int.floor_le (α ^ n)]
  have hlt : (b : ℝ) < 3 := by
    linarith [Int.floor_le (α ^ (n + 3)), Int.sub_one_lt_floor (α ^ (n + 2)),
      Int.floor_le (α ^ (n + 1)), Int.sub_one_lt_floor (α ^ n)]
  have hb_lo : (-2 : ℤ) ≤ b := by
    have : (-2 : ℤ) < b := by exact_mod_cast hgt
    omega
  have hb_hi : b ≤ 3 := by
    have : b < 3 := by exact_mod_cast hlt
    omega
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hb_lo, hb_hi⟩) (sub_self b)
