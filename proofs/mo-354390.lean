import OMAStatements.S_mo_354390
import Mathlib
open OMA.S_mo_354390
namespace OMAAux_S_mo_354390

theorem main_aux :
    ∀ α : ℝ, 0 < α → α ^ 3 - 2 * α ^ 2 + α - 1 = 0 → ∀ n : ℕ,
      ∏ i ∈ Finset.Icc (-2 : ℤ) 3,
        ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋) - i) = 0  := by
  intro α _ h n
  have rec3 : α ^ (n+3) - 2 * α ^ (n+2) + α ^ (n+1) - α ^ n = 0 := by
    have e : α ^ (n+3) - 2 * α ^ (n+2) + α ^ (n+1) - α ^ n = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [e, h, mul_zero]
  have key : ∀ a b c d : ℝ, a - 2 * b + c - d = 0 →
      -2 ≤ ⌊a⌋ - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ ∧ ⌊a⌋ - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ ≤ 3 := by
    intro a b c d e
    have a1 := Int.floor_le a
    have a2 := Int.lt_floor_add_one a
    have b1 := Int.floor_le b
    have b2 := Int.lt_floor_add_one b
    have c1 := Int.floor_le c
    have c2 := Int.lt_floor_add_one c
    have d1 := Int.floor_le d
    have d2 := Int.lt_floor_add_one d
    have lo : (-3:ℝ) < (⌊a⌋:ℝ) - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ := by linarith
    have hi : (⌊a⌋:ℝ) - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ < 4 := by linarith
    have lo' : (-3:ℤ) < ⌊a⌋ - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ := by exact_mod_cast lo
    have hi' : ⌊a⌋ - 2 * ⌊b⌋ + ⌊c⌋ - ⌊d⌋ < (4:ℤ) := by exact_mod_cast hi
    omega
  have k := key _ _ _ _ rec3
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr k) (sub_self _)
end OMAAux_S_mo_354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by exact @OMAAux_S_mo_354390.main_aux
