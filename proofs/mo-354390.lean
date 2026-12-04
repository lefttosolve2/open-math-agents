import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hroot n
  have hpow : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have e : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [e, hroot, mul_zero]
  have f3 := Int.floor_le (α ^ (n + 3))
  have f3' := Int.lt_floor_add_one (α ^ (n + 3))
  have f2 := Int.floor_le (α ^ (n + 2))
  have f2' := Int.lt_floor_add_one (α ^ (n + 2))
  have f1 := Int.floor_le (α ^ (n + 1))
  have f1' := Int.lt_floor_add_one (α ^ (n + 1))
  have f0 := Int.floor_le (α ^ n)
  have f0' := Int.lt_floor_add_one (α ^ n)
  have hlo : ((-2 : ℤ) : ℝ) < ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hhi : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hlo' := Int.cast_lt.1 hlo
  have hhi' := Int.cast_lt.1 hhi
  refine Finset.prod_eq_zero (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (sub_self _)
